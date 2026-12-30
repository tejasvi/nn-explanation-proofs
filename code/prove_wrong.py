"""The wrong-prover: Python program in, Lean theorem "the program is WRONG" out.

python prove_wrong.py NET PROGRAM_FILE [TAG] [--level best|proven|clearly] [--max-sec S] [--max-leaves N] [--force] [--plant data|net]

Levels (PREREG2 and its addition 1):
  proven wrong:  classes on a box: certified disagreement on more than 1% of the volume (K/D = 101/10000);
                 one clipped output: a point where every float32 evaluation differs by more than 0.1;
                 finite domain: one input where every evaluation is wrong.
  clearly wrong: more than 10% of the volume (K/D = 1001/10000); differs by more than 0.5; wrong on more than 10% of the inputs.
`--level best` (default) aims at the highest level the sampled disagreement supports and reports the highest level reached.
`--force` writes the Lean files even when the search did not reach the level (to see the kernel refuse).
`--plant data` changes one weight in the Lean data (net only); `--plant net` negates the last layer of the network (net and
packed changed together) but keeps the certificate found for the true network (refused where this makes the claim false);
`--plant cert` falsifies the certificate (a given-up box declared certified; an agreeing input added; the box moved).
Result: JSON with ok, level, the certified share / point / count, axioms, kernel seconds.
"""
import sys, os, json, time, subprocess, hashlib, re, copy
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
CODE5 = os.environ.get('PR_CODE5', '/opt/study/code5'); sys.path.insert(1, CODE5)
import numpy as np
from reading import load, NETS, check_rules, Bad
from translate import translate, evtree, Unsupported
sys.set_int_max_str_digits(0)
LEAN = '/opt/study/leanprover--lean4---v4.35.0/bin/lean'; WROOT = os.environ.get('PR_WROOT', '/opt/study/wrong'); OUT = os.environ.get('PR_WGEN', WROOT + '/gen'); PK = '/opt/study/packages'
LPATH = ':'.join([OUT + '/lib', WROOT + '/lib'] + [f'{PK}/{p}/.lake/build/lib/lean' for p in 'mathlib batteries aesop Qq proofwidgets plausible LeanSearchClient importGraph Cli'.split()])
OK_AX = {'propext', 'Classical.choice', 'Quot.sound'}
NSLOT = int(os.environ.get('PR_WJOBS', '24'))
LEAN_GB = int(os.environ.get('PR_LEAN_GB', '24'))   # every lean / leanchecker runs in a transient systemd scope with MemoryMax (prlimit --as breaks Lean's threads)
XDG = os.environ.get('XDG_RUNTIME_DIR', f'/run/user/{os.getuid()}')
SCOPE = ['systemd-run', '--user', '--scope', '--quiet', '-p', f'MemoryMax={LEAN_GB}G', '-p', 'MemorySwapMax=0', '--']
VOL = {'proven wrong': Fr(101, 10000), 'clearly wrong': Fr(1001, 10000)}
EPS = {'proven wrong': Fr(1, 10), 'clearly wrong': Fr(1, 2)}


class Slot:
    """one of NSLOT places shared by my own processes (own folder; another job may use /opt/study/slots)"""
    def __enter__(s):
        import fcntl, random
        os.makedirs(WROOT + '/slots', exist_ok=True)
        while True:
            for i in random.sample(range(NSLOT), NSLOT):
                f = open(f'{WROOT}/slots/{i}', 'w')
                try: fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB); s.f = f; return s
                except OSError: f.close()
            time.sleep(0.3)

    def __exit__(s, *a): s.f.close()


def lean(mod, f, timeout):
    o = f'{OUT}/lib/{mod}'; os.makedirs(o, exist_ok=True)
    for k in range(4):
        with Slot():
            t = time.time()
            try: r = subprocess.run(SCOPE + ['nice', '-n', '5', 'choom', '-n', '900', '--', LEAN, '-o', f'{o}/{f}.olean', f'{OUT}/{mod}/{f}.lean'], capture_output=True, text=True, timeout=timeout, env={'LEAN_PATH': LPATH, 'PATH': '/usr/bin:/bin', 'HOME': WROOT, 'XDG_RUNTIME_DIR': XDG}, cwd=OUT)
            except subprocess.TimeoutExpired: return f, 124, 'time limit', time.time() - t
        if r.returncode not in (-9, 137): break   # killed for memory: try again
        time.sleep(20)
    return f, r.returncode, r.stdout + r.stderr, time.time() - t


def replay(mods):
    """check every finished module once more from its file, with a fresh kernel run; always with the module name"""
    from concurrent.futures import ThreadPoolExecutor

    def one(m):
        with Slot(): r = subprocess.run(SCOPE + ['nice', '-n', '5', 'choom', '-n', '900', '--', os.path.dirname(LEAN) + '/leanchecker', m], capture_output=True, text=True, timeout=3000, env={'LEAN_PATH': LPATH, 'PATH': os.path.dirname(LEAN) + ':/usr/bin:/bin', 'HOME': WROOT, 'XDG_RUNTIME_DIR': XDG}, cwd=OUT)
        return f'{m}: {r.returncode} {r.stdout[-300:]} {r.stderr[-300:]}' if r.returncode else ''
    with ThreadPoolExecutor(NSLOT) as ex: return ' '.join(x for x in ex.map(one, mods) if x)


def compare(n, src, t, fin):
    """the translated program against Python itself (sandbox run of the program, as in prove5)"""
    from prove5 import compare as c5
    return c5(n, src, t, fin)


def plant_data(out, mod):
    """change one weight of `net` in the Lean data (the packed copy stays): the kernel must refuse `ok`"""
    p = f'{out}/{mod}/Data.lean'; s = open(p).read(); i = s.index('W := [z![') + len('W := [z!['); j = i
    while s[j] in '-0123456789': j += 1
    v = int(s[i:j]); s = s[:i] + str(v + 1) + s[j:]; open(p, 'w').write(s); return f'first weight {v} -> {v + 1}'


def negate_last(n):
    m = copy.deepcopy(n); L = m['layers'][-1]; L['W'] = [[-float(np.float32(w)) for w in r] for r in L['W']]; L['b'] = [-float(np.float32(v)) for v in L['b']]
    m['W'] = [np.array(l['W'], np.float32) for l in m['layers']]; m['b'] = [np.array(l['b'], np.float32) for l in m['layers']]; return m


def build(mod, mods, rec, final='Main', alt=None, lean_sec=3000):
    """compile Data, the chunks in parallel, then the final file (or `alt` if it fails); replay; read the axioms"""
    from concurrent.futures import ThreadPoolExecutor
    t1 = time.time(); r = lean(mod, 'Data', 1800)
    rec['data_sec'] = round(r[3], 1)
    if r[1]: rec['why'] = 'Lean rejected the network data: ' + r[2][:600]; return False
    with ThreadPoolExecutor(NSLOT) as ex: rs = list(ex.map(lambda f: lean(mod, f, lean_sec), mods))
    rec['kernel_cpu_sec'] = round(r[3] + sum(x[3] for x in rs), 1); bad = [x for x in rs if x[1]]
    if bad: rec['why'] = f'Lean rejected {len(bad)} of {len(rs)} files: {bad[0][0]} {bad[0][2][:500]}'; rec['failed_files'] = [x[0] for x in bad]; rec['failed_out'] = {x[0]: x[2][-60000:] for x in bad}; return False
    r = lean(mod, final, 1800); last = final
    if r[1] and alt: alt(); r = lean(mod, 'Tree', 1800); last = 'Tree'
    rec['kernel_cpu_sec'] += round(r[3], 1); rec['final_file'] = last
    ax = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", r[2].replace('\n', ' ')); rec['axioms'] = ax; rec['lean_sec'] = round(time.time() - t1, 1)
    if r[1]: rec['why'] = 'the final file failed: ' + r[2][:1500]; return False
    rp = replay([f'{mod}.{x}' for x in ['Data'] + mods + [last]] + ['PR.Wrong'] + [f'PR.{x}' for x in ('Invar', 'Gfree', 'Mirror', 'RowBox', 'RowAvg') if os.path.exists(f'{WROOT}/lib/PR/{x}.olean')]) if os.environ.get('PR_REPLAY', '1') == '1' else ''; rec['replayed'] = rp == ''
    if rp: rec['why'] = 'the kernel replay of the finished files failed: ' + rp[:600]; return False
    good = len(ax) == len(rec.get('theorems', ax)) and all(set(a.strip() for a in v.split(',')) <= OK_AX for _, v in ax) and 'sorry' not in r[2] and 'error' not in r[2]
    if not good: rec['why'] = 'axioms or messages of the final file: ' + r[2][:1500]; return False
    return True


def prove_wrong(name, src, tag='x', level='best', max_leaves=1500000, max_sec=900, force=False, plant=None, log=None):
    import certify_wrong as cw, leangen_wrong as lg
    n = load(f'{NETS}/{name}.json'); fin = 'finite' in n; t0 = time.time()
    rec = dict(ok=False, level=None, name=name, tag=tag, kind=n['kind'] + (' finite' if fin else ''), sha=hashlib.sha256(src.encode()).hexdigest()[:16], plant=plant)
    try: rec.update(check_rules(n, src))
    except Bad as e: rec['rules'] = f'breaks the rules: {e}'   # recorded only: a wrong program is wrong whatever its form
    try: t = translate(src, len(n['groups']) if fin else len(n['domain']), fin, max(n['groups']) if fin else 1)
    except Unsupported as e: return {**rec, 'why': f'the program uses something the prover cannot translate: {e}'}
    gap = compare(n, src, t, fin); rec['translation_gap'] = gap
    if gap > 1e-9: return {**rec, 'why': f'translated program differs from Python by {gap}'}
    mod = 'W_' + re.sub(r'\W', '_', f'{name}_{tag}')   # files are overwritten; only the modules of this run are compiled and replayed
    nn = negate_last(n) if plant == 'net' else n; rec['lean_module'] = mod
    if fin:
        fw = cw.fin_wrong(n, t); rec.update(wrong_inputs=len(fw['idx']), inputs=fw['total'], wrong_float=fw['wrong_float'], invalid_answers=fw['invalid'], search_sec=round(time.time() - t0, 1))
        reached = 'clearly wrong' if 10 * len(fw['idx']) > fw['total'] else 'proven wrong' if fw['idx'] else None
        if not reached and not force: return {**rec, 'why': 'no input found on which the network certainly differs from the program'}
        idx = fw['idx'] or [0]; rec['claimed'] = reached or 'proven wrong'
        if plant == 'cert': extra_i = next(i for i in fw['right']); idx = sorted(set(idx) | {extra_i}); rec['planted'] = f'input {extra_i}, where the network agrees with the program, added to the list'
        mods, info = lg.fin_files(OUT, mod, nn, t, idx); rec.update(info); alt = None
    elif n['kind'] == 'value':
        want = ['clearly wrong', 'proven wrong'] if level == 'best' else [level + ' wrong']
        vb = None
        for lv in want:
            vb = cw.value_box(n, t, EPS[lv])
            if vb['ok']: reached = lv; break
        rec['search_sec'] = round(time.time() - t0, 1)
        if not vb['ok']:
            rec['max_error_found'] = vb.get('best_err')
            if not force: return {**rec, 'why': f"no box found on which program and network certainly differ by more than {EPS[want[-1]]} (largest error found {vb.get('best_err', 0):.4g})"}
            pts = cw.worst_points(n, t); x = pts[0][0]; vb = dict(centre=[int(round(v * cw.S0)) for v in x], half=1, err=pts[0][1], point=list(map(float, x))); reached = None
        if plant == 'cert':
            x = np.zeros(len(n['domain'])); vb = dict(centre=[0] * len(x), half=1, err=None, point=list(map(float, x))); rec['planted'] = 'box moved to the centre of [-1,1]^d (half-width 2^-40)'
        rec.update(point=vb['point'], max_error_found=vb['err'], half_width=vb['half'] / cw.S0, eps=str(EPS[reached or want[-1]])); rec['claimed'] = reached or want[-1]
        mods, info = lg.value_files(OUT, mod, nn, t, vb, EPS[reached or want[-1]]); rec.update(info)
        alt = lambda: lg.value_files(OUT, mod, nn, t, vb, EPS[reached or want[-1]], readable_form=False)
    else:
        aim = None if level == 'best' else VOL[level + ' wrong']
        c = cw.box_beats(n, t, levels=tuple(VOL.values()), max_leaves=max_leaves, max_sec=max_sec, log=log, aim=aim)
        rec.update(certified_share=float(c['share']), certified_share_exact=str(c['share']), sampled_disagreement=c['sampled'], leaves=c['leaves'], depth=c['depth'], search_sec=round(time.time() - t0, 1), level_sec=c['level_sec'])
        reached = {VOL['proven wrong']: 'proven wrong', VOL['clearly wrong']: 'clearly wrong'}.get(c['level'])
        if not reached and not force: return {**rec, 'why': f"the box search reached a certified disagreement of {100 * float(c['share']):.3f}% of the volume (more than 1% needed): {c['why']}"}
        lv = reached or ('proven wrong' if aim is None else level + ' wrong'); rec['claimed'] = lv; slack = True
        if plant == 'cert':   # the shallowest given-up box is declared certified, without reserve: the kernel must refuse its chunk
            st = [(0, 0)]; best = None
            while st:
                i, dd = st.pop(); x = c['nodes'][i]
                if x[0] == 'leaf':
                    if x[2] > 0 and (best is None or dd < best[1]): best = (i, dd)
                else: st += [(x[1], dd + 1), (x[2], dd + 1)]
            c['nodes'][best[0]] = ('leaf', 0, 0.0); slack = False; rec['planted'] = f'given-up box at depth {best[1]} declared certified, no reserve'
        mods, info = lg.box_files(OUT, mod, nn, t, c, VOL[lv], chunk=max(150, c['leaves'] // 1200), slack=slack); rec.update(info)
        alt = lambda: lg.box_files(OUT, mod, nn, t, c, VOL[lv], chunk=max(150, c['leaves'] // 1200), readable_form=False, slack=slack)
    if plant == 'data': rec['planted'] = plant_data(OUT, mod)
    if build(mod, mods, rec, alt=alt):
        rec.update(ok=True, level=reached if reached else rec['claimed'], why='')
    rec['total_sec'] = round(time.time() - t0, 1)
    return rec


if __name__ == '__main__':
    a = sys.argv[1:]; opt = {}; pos = []
    i = 0
    while i < len(a):
        if a[i].startswith('--'):
            k = a[i][2:]
            if k == 'force': opt[k] = True; i += 1
            else: opt[k] = a[i + 1]; i += 2
        else: pos.append(a[i]); i += 1
    r = prove_wrong(pos[0], open(pos[1]).read(), pos[2] if len(pos) > 2 else 'x', level=opt.get('level', 'best'), max_leaves=int(opt.get('max-leaves', 1500000)),
                    max_sec=float(opt.get('max-sec', 900)), force=opt.get('force', False), plant=opt.get('plant'), log=(lambda s: print(s, file=sys.stderr, flush=True)) if os.environ.get('PR_LOG') else None)
    print(json.dumps(r, indent=1, default=str))
