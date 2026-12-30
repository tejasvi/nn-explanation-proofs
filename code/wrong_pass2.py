"""Second verdict pass: every reading judged 'refuted by search' goes to the wrong-prover (level best: proven wrong at >1%, clearly
wrong at >10%; value: 0.1 / 0.5; finite: one input / >10% of inputs). python3 wrong_pass2.py A_DIR A_verdicts.jsonl OUT.jsonl [workers]
Resumable: readings already in OUT are skipped."""
import sys, os, json, time, traceback, concurrent.futures as cf
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault('PR_NETS', '/opt/study/nets2')
import reading2   # first: stage-two rules and nets path are patched into the module 'reading' that prove_wrong imports
import prove_wrong as PW


def one(v, adir):
    r = json.load(open(f"{adir}/{v['file']}")); t0 = time.time(); tag = 'w_' + v['file'][:-5].replace('-', '_').replace('.', '_')
    try: w = PW.prove_wrong(r['name'], r['program'], tag=tag, level='best')
    except Exception: return dict(file=v['file'], name=r['name'], model=r['model'], verdict2='error', error=traceback.format_exc()[-1200:])
    lvl = w.get('level') if w.get('ok') else None
    return dict(file=v['file'], name=r['name'], model=r['model'], confidence=r.get('confidence'), verdict2=lvl or 'refuted by search', wrong={k: w.get(k) for k in ('ok', 'level', 'why', 'share', 'claimed', 'err', 'count', 'lean_module', 'axioms', 'total_sec', 'leaves')}, sec=round(time.time() - t0, 1))


if __name__ == '__main__':
    adir, vin, outp = sys.argv[1:4]; W = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    done = {json.loads(l)['file'] for l in open(outp)} if os.path.exists(outp) else set()
    todo = [v for v in (json.loads(l) for l in open(vin) if l.strip()) if v.get('verdict') == 'refuted by search' and v['file'] not in done]
    print(len(todo), 'refuted readings to send to the wrong-prover', flush=True)
    with cf.ThreadPoolExecutor(W) as ex, open(outp, 'a', buffering=1) as fo:
        for fut in cf.as_completed([ex.submit(one, v, adir) for v in todo]):
            x = fut.result(); fo.write(json.dumps(x, default=str) + '\n'); print(x['file'], x['verdict2'], flush=True)
