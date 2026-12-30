"""Stage two, condition A: read the weights once, no tools, no feedback. python3 unchecked2.py OUTDIR MODEL REPEATS net [net ...]"""
import sys, json, os, re, concurrent.futures as cf
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault('PR_NETS', '/opt/study/nets2')
import llm_call2 as L
from reading2 import *

SYSTEM = "You read neural networks from their weights. You have no tools in this task: reason from the numbers you are given."


def prompt(n):
    return f"""{describe(n)}
Explain what this network computes by writing it as a short program.

{rules_text2(n)}

The program is correct if {target_text(n)}.

Answer in exactly this form:
EXPLANATION: at most five sentences in plain words.
PROGRAM:
```python
def program(x):
    ...
```
CONFIDENCE: one integer from 0 to 100, the probability in percent that the program is correct in exactly the sense above."""


def one(job):
    d, model, name, k = job; f = f"{d}/{name}__{model.replace('/', '_')}__{k}.json"
    if os.path.exists(f): return f, 'kept'
    n = load(f'{NETS}/{name}.json'); r = L.call(model, SYSTEM, prompt(n), effort='high', max_tokens=64000, tag=f'A2/{name}/{k}')
    if r['error'] and not (r['text'] or '').strip(): return f, 'technical error (not recorded, will be retried): ' + str(r['error'])[:120]
    src = fenced(r['text']); m = re.findall(r'CONFIDENCE:\**\s*(\d+)', r['text'] or '')
    rec = dict(name=name, model=model, repeat=k, condition='A', reply=r['text'], thinking=r['thinking'], program=src, confidence=int(m[-1]) if m else None, stop=r['stop'], error=r['error'], usd=r['usd'], usage=r['usage'])
    try: rec['check'] = search(n, src) if src else dict(verdict='no program', detail=f"{r['stop']} {r['error'] or ''}")
    except Exception as e: rec['check'] = dict(verdict='check failed', detail=str(e)[:500])
    json.dump(rec, open(f, 'w')); return f, rec['check']['verdict']


if __name__ == '__main__':
    d, model, reps = sys.argv[1], sys.argv[2], int(sys.argv[3]); os.makedirs(d, exist_ok=True); names = sys.argv[4:]
    with cf.ThreadPoolExecutor(int(os.environ.get('PR_PAR', '6'))) as ex:
        for f, v in ex.map(one, [(d, model, nm, k) for k in range(reps) for nm in names]): print(os.path.basename(f), v, flush=True)
