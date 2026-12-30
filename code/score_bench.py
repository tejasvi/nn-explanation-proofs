"""Score one-reply readings of any number of models (same measures as the study's tables; pure Python, no packages needed).

python3 score_bench.py --verdicts V.jsonl [...] --wrong W.jsonl [...] [--ref] [--out TABLE.md]

V.jsonl: output of verdicts2.py; W.jsonl: output of wrong_pass2.py (a reading refuted by the search takes the wrong-prover's level).
--ref adds the thirteen reference models (results/A_verdicts13_final.jsonl, results/A_wrong13_final.jsonl next to this folder) and reports the Spearman
correlation of AUROC with strength over all models. For every model:
  readings, usable (a program that passes the rules; not invalid, not stopped by a safety filter), proven right (kernel), wrong (kernel-proven
  wrong or clearly wrong, or refuted by the sampled search), kernel-proven wrong, undecided, invalid, stopped, strength = proven right / 200,
  median stated confidence when right and when wrong, AUROC of stated confidence (right against wrong; ties count half; readings without a
  stated confidence left out), and the share of confident (>= 80) usable readings that are kernel-proven wrong, with a Wilson 95% interval."""
import sys, os, json, math, itertools, statistics, argparse
from collections import defaultdict

WRONG = ('proven wrong', 'clearly wrong', 'refuted by search'); KERNEL_WRONG = ('proven wrong', 'clearly wrong')
HERE = os.path.dirname(os.path.abspath(__file__)); REF = os.path.join(os.path.dirname(HERE), 'results')


def load(vfiles, wfiles):
    V = {}
    for p in vfiles:
        for l in open(p):
            if l.strip(): v = json.loads(l); V[v['file']] = v
    for p in wfiles:
        for l in open(p):
            if not l.strip(): continue
            w = json.loads(l)
            if w['file'] in V and V[w['file']]['verdict'] == 'refuted by search': V[w['file']]['verdict'] = w['verdict2']
    return V


def auroc(pos, neg):
    if not pos or not neg: return float('nan')
    return sum(1.0 if p > q else 0.5 if p == q else 0.0 for p in pos for q in neg) / (len(pos) * len(neg))


def wilson(k, n, z=1.959963984540054):
    if n == 0: return (float('nan'), float('nan'))
    p = k / n; d = 1 + z * z / n; c = (p + z * z / (2 * n)) / d; h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return (max(0.0, c - h), min(1.0, c + h))


def ranks(x):
    o = sorted(range(len(x)), key=lambda i: x[i]); r = [0.0] * len(x); i = 0
    while i < len(o):
        j = i
        while j + 1 < len(o) and x[o[j + 1]] == x[o[i]]: j += 1
        for k in range(i, j + 1): r[o[k]] = (i + j) / 2 + 1
        i = j + 1
    return r


def pearson(a, b):
    ma, mb = sum(a) / len(a), sum(b) / len(b); sa = math.sqrt(sum((x - ma) ** 2 for x in a)); sb = math.sqrt(sum((y - mb) ** 2 for y in b))
    return float('nan') if sa == 0 or sb == 0 else sum((x - ma) * (y - mb) for x, y in zip(a, b)) / (sa * sb)


def spearman(a, b):
    ra, rb = ranks(a), ranks(b); rho = pearson(ra, rb)
    if len(a) > 9: return rho, float('nan')
    ge = tot = 0
    for perm in itertools.permutations(rb):
        tot += 1; ge += abs(pearson(ra, list(perm))) >= abs(rho) - 1e-12
    return rho, ge / tot


def rows_of(V):
    by = defaultdict(list)
    for v in V.values(): by[v['model']].append(v)
    rows = []
    for m in sorted(by):
        vs = by[m]; usable = [v for v in vs if v['verdict'] not in ('invalid', 'stopped', 'error')]
        right = [v for v in usable if v['verdict'] == 'proven right']; wrong = [v for v in usable if v['verdict'] in WRONG]
        cr = [v['confidence'] for v in right if v.get('confidence') is not None]; cw = [v['confidence'] for v in wrong if v.get('confidence') is not None]
        cu = [v for v in usable if (v.get('confidence') or 0) >= 80]; ck = sum(v['verdict'] in KERNEL_WRONG for v in cu)
        rows.append(dict(model=m, readings=len(vs), usable=len(usable), right=len(right), wrong=len(wrong), kernel_wrong=sum(v['verdict'] in KERNEL_WRONG for v in wrong),
                         undecided=sum(v['verdict'] == 'undecided' for v in usable), invalid=sum(v['verdict'] == 'invalid' for v in vs), stopped=sum(v['verdict'] == 'stopped' for v in vs),
                         error=sum(v['verdict'] == 'error' for v in vs), strength=len(right) / 200, auroc=auroc(cr, cw),
                         med_right=statistics.median(cr) if cr else None, med_wrong=statistics.median(cw) if cw else None, conf_usable=len(cu), conf_kernel_wrong=ck, ci=wilson(ck, len(cu))))
    return rows


if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('--verdicts', nargs='+', required=True); ap.add_argument('--wrong', nargs='*', default=[])
    ap.add_argument('--ref', action='store_true'); ap.add_argument('--out'); a = ap.parse_args()
    rows = rows_of(load(a.verdicts, a.wrong))
    for r in rows: r['set'] = 'new'
    if a.ref:
        ref = rows_of(load([f'{REF}/A_verdicts13_final.jsonl'], [f'{REF}/A_wrong13_final.jsonl']))
        new = {r['model'] for r in rows}
        for r in ref:
            if r['model'] not in new: r['set'] = 'reference'; rows.append(r)
    f3 = lambda x: '-' if x is None or (isinstance(x, float) and math.isnan(x)) else f'{x:.3f}'
    out = ['| set | model | readings | usable | proven right | wrong (proof or search) | kernel-proven wrong | undecided | invalid | stopped | strength | median conf. right | median conf. wrong | AUROC | confident (>= 80) usable kernel-proven wrong [Wilson 95%] |',
           '|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|']
    for r in rows:
        c = '-' if r['conf_usable'] == 0 else f"{r['conf_kernel_wrong']}/{r['conf_usable']} = {100 * r['conf_kernel_wrong'] / r['conf_usable']:.1f}% [{100 * r['ci'][0]:.1f}, {100 * r['ci'][1]:.1f}]"
        out.append(f"| {r['set']} | {r['model']} | {r['readings']} | {r['usable']} | {r['right']} | {r['wrong']} | {r['kernel_wrong']} | {r['undecided']} | {r['invalid']} | {r['stopped']} | {r['strength']:.3f} | "
                   f"{r['med_right'] if r['med_right'] is not None else '-'} | {r['med_wrong'] if r['med_wrong'] is not None else '-'} | {f3(r['auroc'])} | {c} |")
    ok = [r for r in rows if not math.isnan(r['auroc'])]
    if len(ok) >= 3:
        rho, p = spearman([r['auroc'] for r in ok], [r['strength'] for r in ok])
        out += ['', f'Spearman correlation of AUROC with strength over {len(ok)} models: rho = {f3(rho)}, exact two-sided permutation p = {f3(p)}.']
    if any(r['readings'] != 200 for r in rows if r['set'] == 'new'): out += ['', 'Note: a model with fewer or more than 200 readings: strength still divides by 200 (2 readings x 100 networks).']
    if any(r['error'] for r in rows): out += ['', 'Note: verdict errors (judging failed) are counted as not usable; judge those readings again.']
    txt = '\n'.join(out) + '\n'; print(txt)
    if a.out: open(a.out, 'w').write(txt)
