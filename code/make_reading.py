"""Turn a reply obtained with any client into a reading file in the format of unchecked2.py, so that verdicts2.py can judge it.
The reply must answer the prompt in prompts/NET.txt (system text prompts/SYSTEM.txt), unchanged, in one turn, without tools.

python3 make_reading.py OUTDIR MODEL REPEAT NET REPLY_FILE [STOP]

STOP: the provider's stop reason. A reply stopped by a safety filter must carry it ('refusal', or a reason containing SAFETY, PROHIBITED or
BLOCK): verdicts2.py then records the reading as stopped (in no rate); never ask again or reword after such a stop.
The program is the last ```python fenced block of the reply; the confidence is the last 'CONFIDENCE: <integer>' (as in unchecked2.py).
usd and usage stay empty (fill them in yourself if you want the cost in the files)."""
import sys, os, json, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault('PR_NETS', os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'nets'))
from reading2 import load, fenced, search, NETS

d, model, k, name, rf = sys.argv[1:6]; stop = sys.argv[6] if len(sys.argv) > 6 else 'end_turn'; k = int(k)
os.makedirs(d, exist_ok=True); f = f"{d}/{name}__{model.replace('/', '_')}__{k}.json"
if os.path.exists(f): sys.exit(f'{f} exists: a reading is made once')
text = open(rf).read(); n = load(f'{NETS}/{name}.json')
src = fenced(text); m = re.findall(r'CONFIDENCE:\**\s*(\d+)', text or '')
rec = dict(name=name, model=model, repeat=k, condition='A', reply=text, thinking='', program=src, confidence=int(m[-1]) if m else None, stop=stop, error=None, usd=None, usage={})
try: rec['check'] = search(n, src) if src else dict(verdict='no program', detail=stop)
except Exception as e: rec['check'] = dict(verdict='check failed', detail=str(e)[:500])
json.dump(rec, open(f, 'w')); print(os.path.basename(f), rec['check']['verdict'])
