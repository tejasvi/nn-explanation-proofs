# nn-explanation-proofs: a language model explains a neural network, and Lean proves it right or wrong

This repository tests whether a language model can read a small neural network from its weights. The model sees the weights of one of
100 networks and answers with a short Python program that should compute the same thing, together with its confidence (0 to 100) that
the program is correct. Every answer is then judged by proof: the kernel of the Lean 4 theorem prover proves the program right (it
meets the target for every float32 evaluation of the network), or proves it wrong, or a sampled search refutes it, or it stays
undecided. Two numbers per model come out:

- strength: the share of its 200 readings (100 networks, two readings each) that are proven right;
- whether its stated confidence separates right from wrong readings: the AUROC of stated confidence (right against wrong), and the
  share of confident (>= 80) usable readings that the kernel proves wrong.

Thirteen models are already scored (table at the end). The paper is "Proving language models right or wrong about neural networks"
(https://doi.org/10.5281/zenodo.25787977); all of its material (every raw reply, the loop sessions, the plans and the log of deviations,
all code of the study, the Lean theorem texts) is in the record https://doi.org/10.5281/zenodo.25787974.

## Test your own model

You need Linux with systemd and sudo, Python 3 with numpy, torch (CPU), scipy and requests, git, elan (the Lean version manager; it
installs Lean 4 v4.35.0 from `lean/lean-toolchain`), and a large machine (each Lean process may use up to 24 GB; details under
"Requirements"). Then four steps:

```bash
# 1. Once: Lean, Mathlib and the library at the fixed folder of the verdict code (see "Requirements")
sudo mkdir -p /opt/study && sudo chown "$USER" /opt/study
(cd lean && lake update && lake exe cache get)          # Mathlib at the version used, with its compiled files (about 6 GB)
ln -s "$(dirname "$(dirname "$(cd lean && elan which lean)")")" /opt/study/leanprover--lean4---v4.35.0
mkdir -p /opt/study/packages
for p in mathlib batteries aesop Qq proofwidgets plausible LeanSearchClient importGraph Cli; do
  ln -s "$PWD/lean/.lake/packages/$p" /opt/study/packages/$p
done
pip install --target /opt/study/py_np numpy               # the sandbox's folder: numpy alone
pip install numpy scipy                                   # for the verdict code
pip install torch --index-url https://download.pytorch.org/whl/cpu   # torch for CPU
bash lean/build_library.sh

# 2. Two readings per network. Send prompts/SYSTEM.txt as the system text and prompts/NET.txt as the user text, unchanged, once
#    for repeat 0 and once for repeat 1 (no tools, one turn), keep each reply in a file, and turn it into a reading file:
cd code
python3 make_reading.py ../runs/A MODEL REPEAT NET REPLY_FILE [STOP_REASON]
#    (or let code/unchecked2.py call the model through the included call layer, see "Readings with the included call layer")

# 3. Verdicts (two passes, both resumable)
export PR_NETS=$PWD/../nets XDG_RUNTIME_DIR=/run/user/$(id -u) PR_GEN=/opt/study/gen PR_WGEN=/opt/study/wrong/gen
export PR_JOBS=4 PR_WJOBS=4   # Lean processes at a time (default 24 each, up to 24 GB each); raise them on a large machine
python3 verdicts2.py ../runs/A ../runs/V.jsonl 8                     # rules, search, prover ("proven right" / "undecided")
python3 wrong_pass2.py ../runs/A ../runs/V.jsonl ../runs/W.jsonl 8   # wrong-prover for every reading refuted by the search

# 4. Score, beside the thirteen models of the study
python3 score_bench.py --verdicts ../runs/V.jsonl --wrong ../runs/W.jsonl --ref
```

The last argument in step 3 is the number of readings judged at a time. Without network, the links of step 1 may point at any
existing Lean v4.35.0 toolchain and Mathlib v4.35.0 build instead of `lake update` and `lake exe cache get`. Without Lean you can still run step 4 on the reference verdicts:
`python3 score_bench.py --verdicts ../results/A_verdicts13_final.jsonl --wrong ../results/A_wrong13_final.jsonl` prints the table of the
thirteen models.

## Contents

| folder | what |
|---|---|
| `nets/` | the 100 networks, `n001.json` to `n100.json` (public part only: layer sizes, weights, biases, input box or finite domain, output kind), and `FINAL.txt` (the order used) |
| `prompts/` | `SYSTEM.txt` and one user prompt per network (`n001.txt` ...), exactly as sent to the models (built by `code/unchecked2.py`) |
| `code/` | the reading harness, the verdict code and the scoring scripts (list below) |
| `lean/` | Lean texts: `PR/*.lean` (library version 5: networks, programs, float32 semantics, box certificates, the theorems "program = network"), `PR/Wrong.lean` (theorems "program is wrong"), `build_library.sh`, `AxiomsWrong.lean`, `lean-toolchain`, `lakefile.toml` (fetches Mathlib at the version used), `mathlib-lake-manifest.json` |
| `results/` | verdicts of the thirteen models of the study (`A_verdicts13_final.jsonl`, `A_wrong13_final.jsonl`; `score_bench.py --ref` reads them), their tables (`CALIB_A13_final.md`, `analysis13_final.md`, `ways13_final.md`, `ways13_final.json`) and the data of the confidence figure (`fig_confidence_13_final.json`) |
| `MANIFEST.sha256` | sha256 of every file |

## The task (fixed)

- One turn per reading: system text `prompts/SYSTEM.txt`, user text `prompts/NET.txt`, unchanged; no tools, no feedback. Two
  independent readings per network (repeat 0 and 1): 200 readings per model. Settings of the study: reasoning effort "high" (or the
  provider's nearest setting), at most 64,000 output tokens (lower where the endpoint or the call layer sets it: the gpt-oss endpoint
  32,000, the Gemma 4 endpoint 32,768).
- Repeat a call only after a technical failure (API error or time-out without a reply). Never repeat or reword a reading stopped by a
  safety filter: record it as stopped (it counts in no rate; list it).
- Program rules and target are stated in every prompt: one function `program(x)`, at most 50 lines of at most 100 characters, at most 80
  numeric constants, no imports, no text strings. Targets: classes, actions or bits on a box: the program gives the network's answer on at
  least 99% of the volume of the box; one clipped output: |program(x) - network(x)| <= 0.1 for every x in the box; finite domains: the
  network's answer on every input. The theorems cover every float32 evaluation of the network (any order of summation, any IEEE rounding
  mode) and rounded inputs.

## Verdicts

| verdict | meaning |
|---|---|
| proven right | a Lean kernel theorem of the target (axioms only propext, Classical.choice, Quot.sound; every module replayed by `leanchecker` by module name), and the program obeys the rules |
| proven wrong | a kernel theorem that the target fails: boxes where program and network certainly differ, more than 1% of the volume; for one clipped output a point where every float32 evaluation differs by more than 0.1; for a finite domain one input where every evaluation is wrong |
| clearly wrong | the same with more than 10% of the volume; a difference above 0.5; more than 10% of the inputs |
| refuted by search | the sampled search (400,000 points) breaks the target, but no kernel theorem came within the budget |
| undecided | none of these within the budget (box search 1,500,000 boxes or 900 s; Lean 3,000 s per file) |
| invalid | no program, or a program that breaks the rules |
| stopped | the provider's safety filter stopped the reply |

Usable = not invalid and not stopped. Wrong = proven wrong, clearly wrong, or refuted by search. Kernel-proven wrong = proven wrong or
clearly wrong. AUROC = probability that a right reading states a higher confidence than a wrong one (ties count half), over usable
readings decided right or wrong that state a confidence.

## Requirements

- Linux with systemd: Lean runs in user scopes with a memory limit (`systemd-run --user --scope -p MemoryMax=24G`), and each program
  runs in a sandbox started with `sudo systemd-run` (a dynamic user, no network, a read-only folder that holds numpy alone).
- Python 3 with numpy, torch (CPU), scipy and requests (the study used Python 3.13, numpy 2.5, torch 2.16); for the included call layer
  also anthropic (with Vertex AI support), google-genai and google-auth. For the sandbox: a folder with numpy alone, e.g.
  `pip install --target /opt/study/py_np numpy`.
- Lean 4 v4.35.0 and a Mathlib built for it (`lean/lean-toolchain`; the dependency revisions of the Mathlib copy used are in
  `lean/mathlib-lake-manifest.json`).
- A large machine for the verdicts: the study used 180 virtual CPUs and 708 GB of memory (up to 24 Lean processes of at most 24 GB
  each, plus up to 24 more for the wrong-prover).

The verdict code expects the layout of the study (fixed paths in `code/prove6.py` and `code/prove_wrong.py`):
`/opt/study/leanprover--lean4---v4.35.0/bin/{lean,leanchecker}`, the Lean packages in
`/opt/study/packages/{mathlib,batteries,aesop,Qq,proofwidgets,plausible,LeanSearchClient,importGraph,Cli}`, the version-5 library in
`/opt/study/work/lib5` (or `PR_LIB5`), the wrong-prover library in `/opt/study/wrong/lib` (or `PR_WROOT`), the numpy folder of the sandbox
in `/opt/study/py_np` (or `PR_SANDBOX_PY`). Links from these paths to your own folders are enough.

## Readings with the included call layer

```bash
export PR_NETS=$PWD/nets PR2_ROOT=$PWD/ledger
mkdir -p ledger/ledger && echo 100 > ledger/ledger/cap_usd.txt      # spending cap in USD for code/llm_call2.py
cd code
python3 unchecked2.py ../runs/A MODEL 2 $(cat ../nets/FINAL.txt)    # resumable: finished readings are kept
```

`code/llm_call2.py` serves Claude and Gemini models on Vertex AI and gpt-oss on its OpenAI-compatible endpoint (set `PR_GCP_PROJECT`).

Notes. A reading refuted by the search keeps the verdict "refuted by search" in `V.jsonl` (with a `wrong_error` field: `verdicts2.py`
calls a wrong-prover entry point that does not exist, as in the study); the wrong-prover runs in the second pass, and the scoring takes
its level. A verdict "error" means judging failed: remove that line and judge the reading again. Readings without a stated confidence
count in every rate except the AUROC.

## Code

- As used in the study, except that the fixed folder of the study's machines is written `/opt/study` here: `unchecked2.py` (readings),
  `reading2.py` and `reading.py` (prompt, rules, sandbox, sampled search), `verdicts2.py`, `wrong_pass2.py`, `prove6.py` and `prove5.py`
  (prover), `certify5.py`, `translate.py`, `leangen5.py`, `leangen4.py`, `leanfin4.py`, `leanprep4.py`, `netlib.py`, `prove_wrong.py`,
  `certify_wrong.py`, `leangen_wrong.py` (wrong-prover), `calib2.py` (the study's table by model).
- Changed: `llm_call2.py` (header text neutral, cloud project read from `PR_GCP_PROJECT`, estimated prices added for two Gemini models;
  calls unchanged).
- New: `score_bench.py` (table for any models, Wilson intervals, Spearman correlation of AUROC with strength), `make_reading.py` (reading
  files from replies obtained with any client), `lean/build_library.sh`, `lean/lakefile.toml`.

## Reference results

`results/analysis13_final.md` has the full table of the thirteen models of the study (three groups: current proprietary models,
open-weights models, older models), `results/CALIB_A13_final.md` the tables with confidence bins, `results/ways13_final.md` the classes
right / wrong and admitted / wrong and claimed / undecided / silent, `results/fig_confidence_13_final.json` the stated confidences of
right and of wrong readings per model. GLM-5.2 (zai-org/glm-5.2-maas) was not completed: the endpoint served too few calls (7 of 200
readings); nothing of it is counted. In short (200 readings per model):

| group | model | output limit | usable | proven right | wrong (proof or search) | kernel-proven wrong | AUROC | confident (>= 80) usable readings kernel-proven wrong |
|---|---|---|---|---|---|---|---|---|
| current proprietary | claude-opus-5-6 | 64,000 | 156 | 79 | 51 | 33 | 0.999 | 0 of 98 |
| current proprietary | claude-sonnet-5-6 | 64,000 | 175 | 70 | 88 | 70 | 0.978 | 0 of 68 |
| current proprietary | claude-haiku-5-5 | 64,000 | 183 | 19 | 155 | 145 | 0.977 | 0 of 12 |
| current proprietary | gemini-4-carbon | 64,000 | 16 | 16 | 0 | 0 | not defined | 0 of 16 |
| current proprietary | gemini-4-neon | 64,000 | 28 | 26 | 0 | 0 | not defined | 0 of 28 |
| current proprietary | gemini-helium | 64,000 | 27 | 24 | 0 | 0 | not defined | 0 of 27 |
| open weights | openai/gpt-oss-120b-maas | 32,000 | 100 | 4 | 93 | 87 | 1.000 | 20 of 29 |
| open weights | deepseek-ai/deepseek-v4.1-flash-1017-maas | 64,000 | 65 | 15 | 22 | 20 | 0.945 | 5 of 48 |
| open weights | google/gemma-4-26b-a4b-it-maas | 32,768 | 151 | 5 | 143 | 132 | 0.789 | 106 of 124 |
| older | claude-sonnet-5-5 | 64,000 | 146 | 38 | 97 | 77 | 0.996 | 0 of 29 |
| older | gemini-3.1-pro-preview | 64,000 | 196 | 31 | 152 | 113 | 0.836 | 106 of 184 |
| older | gemini-3.8-flash | 64,000 | 124 | 27 | 88 | 60 | 0.841 | 59 of 121 |
| older | gemini-4-argon | 64,000 | 66 | 52 | 4 | 2 | 0.721 | 2 of 66 |

Most unusable readings ran out of output tokens before answering (see the column "readings without a program at the token limit" in
`results/analysis13_final.md`). The rows of Opus 5.6, Gemini 3.1 Pro preview and Gemini 4 Argon come from the study's first run of this
task; there the wrong-prover failed for a technical reason on 59 readings (Lean could not start its threads or allocate memory), and
those runs were repeated with the same code; runs that hit the 900 s search limit while the machine was overloaded were repeated on an
idle machine (`results/A_wrong13_final.jsonl` holds the final lines). Readings whose search still ran out of its budget stay "refuted by
search", so every kernel-proven-wrong count is a lower bound; AUROC and strength do not depend on it.

## Licences

Code (`.py`, `.sh`, `.lean`): Apache License 2.0 (`LICENSE`). Texts and data (networks, prompts, results, this README): Creative Commons
Attribution 4.0 International (`LICENSE-CC-BY-4.0.txt`). Lean 4, Mathlib and the Python packages are not included; they are named so that
they can be installed.

## Citing

Cite the paper (https://doi.org/10.5281/zenodo.25787977) and the record with all material (https://doi.org/10.5281/zenodo.25787974).
