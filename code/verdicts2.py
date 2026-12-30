"""Verdicts for stage-two readings (PREREG2 section 5 and addition 1). python3 verdicts2.py READING_DIR OUT_JSONL [workers]
For each reading: rules -> sampled search (already in the reading) -> prover (proven right) or wrong-prover (proven wrong at 1%, clearly
wrong at 10%). Results are appended line by line; a reading already in OUT_JSONL is skipped (the run can be resumed)."""
import sys, os, json, glob, time, traceback, concurrent.futures as cf
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault('PR_NETS', '/opt/study/nets2')
from reading2 import *
import prove6
try: import prove_wrong
except Exception: prove_wrong = None


def verdict(path):
    r = json.load(open(path)); name = r['name']; n = load(f'{NETS}/{name}.json'); src = r.get('program'); tag = os.path.basename(path)[:-5].replace('-', '_').replace('.', '_')
    v = dict(file=os.path.basename(path), name=name, model=r['model'], repeat=r.get('repeat'), condition=r.get('condition'), confidence=r.get('confidence'), stop=r.get('stop'), usd=r.get('usd'), d_net=digits_net(n), t0=time.time())
    st = str(r.get('stop') or '')
    if st == 'refusal' or 'SAFETY' in st or 'PROHIBITED' in st or 'BLOCK' in st: return {**v, 'verdict': 'stopped', 'why': f'safety filter ({st}); not retried, counts in no rate'}
    if not src: return {**v, 'verdict': 'invalid', 'why': 'no program', 'search': r.get('check')}
    try: v['rules'] = check_rules2(n, src)
    except Bad as e: return {**v, 'verdict': 'invalid', 'why': f'rules: {e}'}
    s = r.get('check') or search(n, src); v['search'] = {k: s.get(k) for k in ('verdict', 'detail', 'disagree', 'lower', 'max_error', 'wrong', 'of', 'share_above')}
    if s.get('verdict') == 'invalid': return {**v, 'verdict': 'invalid', 'why': s.get('detail')}
    if s.get('verdict') == 'not refuted':
        p = prove6.prove(name, src, tag=tag); v['proof'] = {k: p.get(k) for k in ('ok', 'why', 'leaves', 'share', 'lean_module', 'kernel_cpu_sec', 'total_sec', 'axioms', 'replayed')}
        v['verdict'] = 'proven right' if p.get('ok') else 'undecided'
    else:
        v['verdict'] = 'refuted by search'
        if prove_wrong is not None:
            try:
                w = prove_wrong.prove(name, src, tag=tag); v['wrong'] = w
                lvl = w.get('level') or ''
                if w.get('ok'): v['verdict'] = 'clearly wrong' if lvl == 'clear' else 'proven wrong'
            except Exception: v['wrong_error'] = traceback.format_exc()[-800:]
    v['sec'] = round(time.time() - v['t0'], 1); return v


def safe(f):
    try: return verdict(f)
    except Exception: return dict(file=os.path.basename(f), verdict='error', error=traceback.format_exc()[-1500:])


if __name__ == '__main__':
    d, outp = sys.argv[1], sys.argv[2]; W = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    done = set()
    if os.path.exists(outp): done = {json.loads(l)['file'] for l in open(outp) if l.strip()}
    todo = [f for f in sorted(glob.glob(f'{d}/*.json')) if os.path.basename(f) not in done]
    print(len(todo), 'readings to judge', flush=True)
    with cf.ThreadPoolExecutor(W) as ex, open(outp, 'a', buffering=1) as fo:
        for fut in cf.as_completed([ex.submit(safe, f) for f in todo]):
            v = fut.result(); fo.write(json.dumps(v, default=str) + '\n'); print(v['file'], v['verdict'], flush=True)
