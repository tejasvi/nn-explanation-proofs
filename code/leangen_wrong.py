"""Write the Lean files for theorems that a program is WRONG (and for rows of a table). Untrusted: Lean re-checks all of it.

Like code/leangen5.py, with the claims `Pr.beats` (classes), `Pr.exceeds` (one clipped output), `beatClaim` / `bitWrongClaim`
(finite domains) and the theorems of PR/Wrong.lean.
"""
import os, sys, math
from fractions import Fraction as Fr
sys.path.insert(0, os.environ.get('PR_CODE5', '/opt/study/code5'))
from leanprep4 import layers_int, prep, lit, lean_layer, r0box
from leangen5 import ilit, lean_net, den, lex, lpr, lcl, rnum, showtree, const_list, const_lemmas, count, depths, tterm, HEAD
from leanfin4 import itree, first_leaf
sys.setrecursionlimit(100000)
HEADW = HEAD.replace('import PR.Gen', 'import PR.Wrong') + 'set_option Elab.async false\n'   # one theorem at a time: under prlimit --as=24G parallel elaboration of many theorems runs out of address space
NEVER = '(.lt (.num false 0 1) (.num false 0 1))'


def beat(d, k, m):
    """the literal of `beatClaim d k m`"""
    s = NEVER
    for j in range(m):
        if j != k: s = f'(.ite (.var {d + j}) (.var {d + k}) {s} .tt)'
    return s


def lcl_beats(t, D, d, m):
    if t[0] == 'ret': return beat(d, int(t[1]), m)
    return f"(.ite {lex(t[1], D)} {lex(t[2], D)}\n  {lcl_beats(t[3], D, d, m)}\n  {lcl_beats(t[4], D, d, m)})"


def lcl_exceeds(t, D, d, L):
    if t[0] == 'ret':
        c = f"(.max {L['lo']} (.min {L['hi']} (.var {d})))"; e = lex(t[1], D); return f"(.ite (.sub {e} {c}) {L['eps']} (.lt {L['eps']} (.sub {c} {e})) .tt)"
    return f"(.ite {lex(t[1], D)} {lex(t[2], D)}\n  {lcl_exceeds(t[3], D, d, L)}\n  {lcl_exceeds(t[4], D, d, L)})"


def readable(t, D, d, val):
    """the program in readable form and the theorem that it is the program run by the claims"""
    fx = f'Fin {d} → ℝ'; cl = const_list(t, D)
    s = f"\n/-- the program in readable form -/\nnoncomputable def program (x : {fx}) : {'ℝ' if val else 'ℕ'} :=\n  {showtree(t)}\n\n" + const_lemmas(t, D)
    lhs = '(prog.run (List.ofFn x)).eval (List.ofFn x)' if val else 'prog.run (List.ofFn x)'
    s += f"theorem program_eq (x : {fx}) : {lhs} = program x := by\n  have hx : ∀ i : ℕ, ∀ h : i < {d}, (List.ofFn x).getD i 0 = x ⟨i, h⟩ := getD_ofFn x\n"
    s += "  have " + ' '.join(f'h{i} : (List.ofFn x).getD {i} 0 = x {i} := hx {i} (by decide)\n  have' for i in range(d)) + " _ := hx\n"
    lem = ['Pr.run'] + (['apply_ite'] if val else []) + ['Ex.eval', 'sgn_f', 'sgn_t'] + [f'h{i}' for i in range(d)] + [f'k{j}' for j in range(len(cl))]
    s += f"  unfold prog program\n  simp only [{', '.join(lem)}]{' <;> (try split_ifs) <;> (first | rfl | ring_nf)' if val else ''}\n\n"
    return s


def net_head(n, d, F=40, w=256):
    LI = layers_int(n); S0 = 1 << F; r0 = r0box(S0, d, S0); P = prep(LI, d, S0, w, S0, r0)
    txt = f"/-- the trained network: exact float32 weights as integers over powers of two -/\ndef net : List Layer := {lean_net(LI)}\n\n/-- the same network, packed for the engine -/\ndef packed : List PLayer := [{', '.join(lean_layer(l) for l in P['layers'])}]\n\n"
    return txt, P, S0, r0


def setup_txt(name, P, S0, r0, d, claim):
    Sout = P['layers'][-1]['S']
    return f"def {name} : Setup := {{ H := nat% {P['H']}, Off := nat% {P['Off']}, Z := nat% {P['Z']}, S0 := nat% {S0}, Min := nat% {S0}, r0 := nat% {r0}, Sout := nat% {Sout}, d := {d}, pows := {lit([P['X'] ** (j + 1) for j in range(d)])}, layers := packed, claim := {claim} }}\n\n"


def bx(b): return '[' + ', '.join(f'(nat% {q}, nat% {h})' for q, h in b) + ']'


def value_consts(n, t):
    lo, hi = (Fr(v).limit_denominator(10 ** 9) for v in n['clamp']); return lo, hi


# ---- classes on a box ---------------------------------------------------------------------------------------------------------
def xbound(nodes, i, T):
    """exact count of a subtree: given-up leaves count the whole box, certified leaves nothing"""
    st = [(i, T)]; tot = 0
    while st:
        j, T = st.pop(); x = nodes[j]
        if x[0] == 'leaf': tot += 0 if x[2] == 0.0 else 1048576 * 2 ** T
        else: st += [(x[1], T - 1), (x[2], T - 1)]
    return tot


def box_files(out, mod, n, t, cert, level, chunk=250, files=28, readable_form=True, slack=True):
    """files for `disagree_volume_ge` with the share `level` (a Fraction); returns (chunk modules, claimed bound ok?)"""
    d = len(n['domain']); m = n['sizes'][-1]; D = den(t); K, Dn = level.numerator, level.denominator
    head, P, S0, r0 = net_head(n, d); H = P['H']; os.makedirs(f'{out}/{mod}', exist_ok=True); ns = f'namespace {mod}\n'
    data = HEADW + ns + head + f"/-- the program -/\ndef prog : Pr ℕ :=\n  {lpr(t, D, False)}\n\n/-- the claim: the network does not choose what the program returns -/\ndef claim : Cl :=\n  {lcl_beats(t, D, d, m)}\n\n"
    data += setup_txt('S', P, S0, r0, d, 'claim') + "theorem ok : SetupOK S net := setupB_ok (by decide +kernel)\n" + f"theorem claim_eq : S.claim = prog.beats S.d {m} := by rfl\nend {mod}\n"
    open(f'{out}/{mod}/Data.lean', 'w').write(data)
    nodes = cert['nodes']; c = count(nodes); dep = depths(nodes); T0 = max(dep[0], 1); chunks = []; top = []

    def go(i, T, b):
        nd = nodes[i]
        if nd[0] == 'leaf' or c[i] <= chunk: chunks.append((i, T, b)); return
        a = nd[0]; q, h = b[a]; assert h % 2 == 0; bl, br = list(b), list(b); bl[a] = (q - h // 2, h // 2); br[a] = (q + h // 2, h // 2)
        go(nd[1], T - 1, bl); go(nd[2], T - 1, br); top.append((i, T, b, a, nd[1], nd[2], bl, br))
    go(0, T0, [(H, S0)] * d)
    lim = (Dn - K) * 2 ** (20 + T0) // Dn; base = {i: xbound(nodes, i, T) for i, T, b in chunks}; tot = sum(base.values())
    extra = max(0, (lim - tot) * 19 // 20 // len(chunks)) if slack else 0; B = {i: v + extra for i, v in base.items()}
    nf = max(1, min(len(chunks), max(files, c[0] // 8000))); mods = []; order = sorted(range(len(chunks)), key=lambda j: -c[chunks[j][0]])
    for f in range(nf):
        s = HEADW.replace('import PR.Wrong', f'import {mod}.Data') + ns
        for j in order[f::nf]:
            i, T, b = chunks[j]; s += f"def t{i} : Tr := {tterm(nodes, i)}\ntheorem c{i} : treeN S t{i} {T} {bx(b)} ≤ {B[i]} := le_of_ble (by decide +kernel)\n"
        open(f'{out}/{mod}/C{f}.lean', 'w').write(s + f'end {mod}\n'); mods.append(f'C{f}')
    s = HEADW.replace('import PR.Wrong', '\n'.join(f'import {mod}.{x}' for x in mods)) + 'open MeasureTheory\n' + ns
    for i, T, b, a, l, r, bl, br in top:
        B[i] = B[l] + B[r]; s += f"def t{i} : Tr := .node {a} t{l} t{r}\ntheorem c{i} : treeN S t{i} {T} {bx(b)} ≤ {B[i]} := treeN_node (by decide +kernel : halves {a} {bx(b)} = some ({bx(bl)}, {bx(br)})) c{l} c{r}\n"
    s += f"theorem box_eq : box1 S.H S.S0 S.d = {bx([(H, S0)] * d)} := by decide +kernel\ntheorem all : treeN S t0 {T0} (box1 S.H S.S0 S.d) ≤ {B[0]} := by rw [box_eq]; exact c0\n"
    fx = f'Fin {d} → ℝ'; pr = "program x'" if readable_form else "prog.run (List.ofFn x')"; px = 'program x' if readable_form else 'prog.run (List.ofFn x)'
    setS = lambda body: f"{{x : {fx} | x ∈ unitBox {d} ∧ {body}}}"
    beat_set = setS(f"∀ x' y, Near x' x → MNet net (List.ofFn x') y → Beaten y ({pr})")
    if readable_form: s += readable(t, D, d, False)
    s += f"/-- **Proved wrong.** On at least {K}/{Dn} of the box `[-1,1]^{d}`, for every rounded input `x'` and every float32 evaluation of the network on `x'`, some output is strictly larger than the one the program names for the same `x'`. -/\n"
    s += f"theorem main : ENNReal.ofReal ({K} / {Dn}) * volume (unitBox {d}) ≤ volume {beat_set} := by\n"
    s += f"  have h : ENNReal.ofReal ((({K} : ℕ) : ℝ) / (({Dn} : ℕ) : ℝ)) * volume (unitBox {d}) ≤ volume {setS(chr(8704) + " x' y, Near x' x → MNet net (List.ofFn x') y → Beaten y (prog.run (List.ofFn x'))")} :=\n"
    s += f"    disagree_volume_ge ok (p := prog) (m := {m}) claim_eq (by decide) (fun _ => rfl) (t := t0) (T := {T0}) (K := {K}) (D := {Dn}) (B := {B[0]}) (by norm_num) (by norm_num) all (by decide +kernel)\n"
    s += ("  simp only [program_eq] at h; exact_mod_cast h\n\n" if readable_form else "  exact_mod_cast h\n\n")
    s += f"/-- the same for the network as a function on real numbers -/\ntheorem main_exact : ENNReal.ofReal ({K} / {Dn}) * volume (unitBox {d}) ≤ volume {setS(f'Beaten (netR net (List.ofFn x)) ({px})')} :=\n  disagree_volume_ge_exact (by decide) main\n\n"
    s += f"/-- more than 1% of the box -/\ntheorem more_than_percent : ENNReal.ofReal (1 / 100) * volume (unitBox {d}) < volume {beat_set} :=\n  lt_of_share (by norm_num) (by norm_num) main\n\n"
    if level > Fr(1, 10): s += f"/-- more than 10% of the box -/\ntheorem more_than_tenth : ENNReal.ofReal (1 / 10) * volume (unitBox {d}) < volume {beat_set} :=\n  lt_of_share (by norm_num) (by norm_num) main\n\n"
    s += f"/-- the target of version 5 (agreement on 99% of the box) is false for this program -/\ntheorem not_agree : ¬ volume {setS(f'¬ ∀ x{chr(39)} y, Near x{chr(39)} x → MNet net (List.ofFn x{chr(39)}) y → Picks y ({pr})')} ≤ ENNReal.ofReal (1 / 100) * volume (unitBox {d}) :=\n  not_agree_of_disagree (by decide) (by norm_num) (by norm_num) main\n"
    names = ['main', 'main_exact', 'more_than_percent'] + (['more_than_tenth'] if level > Fr(1, 10) else []) + ['not_agree']
    s += f"end {mod}\n" + ''.join(f'#print axioms {mod}.{x}\n' for x in names)
    open(f'{out}/{mod}/{"Main" if readable_form else "Tree"}.lean', 'w').write(s)
    return mods, dict(T=T0, B=B[0], lim=lim, chunks=len(chunks), files=nf, theorems=names)


# ---- one clipped output ---------------------------------------------------------------------------------------------------------
def value_files(out, mod, n, t, vb, eps, readable_form=True):
    d = len(n['domain']); lo, hi = value_consts(n, t); eps = Fr(eps); D = math.lcm(den(t), den(lo), den(hi), den(eps)); L = dict(lo=lex(lo, D), hi=lex(hi, D), eps=lex(eps, D))
    head, P, S0, r0 = net_head(n, d); H = P['H']; os.makedirs(f'{out}/{mod}', exist_ok=True); ns = f'namespace {mod}\n'
    data = HEADW + ns + head + f"/-- the program -/\ndef prog : Pr Ex :=\n  {lpr(t, D, True)}\n\n/-- the claim: program and clipped output differ by more than {eps} -/\ndef claim : Cl :=\n  {lcl_exceeds(t, D, d, L)}\n\n"
    data += setup_txt('S', P, S0, r0, d, 'claim') + "theorem ok : SetupOK S net := setupB_ok (by decide +kernel)\n" + f"theorem claim_eq : S.claim = prog.exceeds S.d {L['lo']} {L['hi']} {L['eps']} := rfl\nend {mod}\n"
    open(f'{out}/{mod}/Data.lean', 'w').write(data)
    box = [(H + q, vb['half']) for q in vb['centre']]; fx = f'Fin {d} → ℝ'
    s = HEADW.replace('import PR.Wrong', f'import {mod}.Data') + 'open MeasureTheory\n' + ns
    s += f"/-- a small box (centre and half-width in units of 2^-40, plus `H`) -/\ndef box : IBox := {bx(box)}\ntheorem leaf : treeB S (Tr.leaf 0) box = true := by decide +kernel\ntheorem cin : centreInB S.H S.S0 box = true := by decide +kernel\n"
    pr = "program x'" if readable_form else "(prog.run (List.ofFn x')).eval (List.ofFn x')"; px = 'program x' if readable_form else '(prog.run (List.ofFn x)).eval (List.ofFn x)'
    clip = lambda yv: f"max ({rnum(lo)}) (min ({rnum(hi)}) ({yv}))"
    if readable_form: s += readable(t, D, d, True)
    s += f"/-- **Proved wrong.** A point of `[-1,1]^{d}` where, for every rounded input `x'` and every float32 evaluation, program and clipped network differ by more than {eps}. -/\n"
    s += f"theorem main : ∃ x ∈ unitBox {d}, ∀ x' y, Near x' x → MNet net (List.ofFn x') y → {rnum(eps)} < |{pr} - {clip('y.getD 0 0')}| := by\n"
    s += f"  obtain ⟨x, hx, h⟩ := exceeds_somewhere ok (p := prog) (by decide) claim_eq (by decide) (t := Tr.leaf 0) (b := box) rfl cin leaf\n  refine ⟨x, hx, fun x' y hn hy => ?_⟩\n  have h := h x' y hn hy\n"
    s += ("  rw [← program_eq]; " if readable_form else "  ") + "simp only [Ex.eval, sgn] at h ⊢; norm_num at h ⊢; exact h\n\n"
    s += f"/-- the same for the network as a function on real numbers -/\ntheorem main_exact : ∃ x ∈ unitBox {d}, {rnum(eps)} < |{px} - {clip('(netR net (List.ofFn x)).getD 0 0')}| := by\n  obtain ⟨x, hx, h⟩ := main\n  exact ⟨x, hx, h x _ (near_refl x) (MNet.exact net _ (by decide))⟩\n\n"
    s += f"/-- the target of version 5 (within 1/10 everywhere) is false for this program -/\ntheorem not_agree : ¬ ∀ (x x' : {fx}), x ∈ unitBox {d} → Near x' x → ∀ y, MNet net (List.ofFn x') y → |{pr} - {clip('y.getD 0 0')}| ≤ 1 / 10 := by\n"
    s += f"  intro hall\n  obtain ⟨x, hx, h⟩ := main\n  have h1 := h x _ (near_refl x) (MNet.exact net _ (by decide))\n  have h2 := hall x x hx (near_refl x) _ (MNet.exact net _ (by decide))\n  linarith\n"
    names = ['main', 'main_exact', 'not_agree']
    s += f"end {mod}\n" + ''.join(f'#print axioms {mod}.{x}\n' for x in names)
    open(f'{out}/{mod}/{"Main" if readable_form else "Tree"}.lean', 'w').write(s)
    return [], dict(box=box, theorems=names)


# ---- finite domains ---------------------------------------------------------------------------------------------------------------
def fin_files(out, mod, n, t, idx, chunk=24, files=28):
    """files for a count of inputs on which every evaluation is wrong; inputs numbered as in netlib.inputs"""
    g = n['groups']; k = len(g); LI = layers_int(n); m = n['sizes'][-1]; nin = n['sizes'][0]; one = n['finite'] == 'onehot'; bits = n['kind'] == 'bits'
    S0 = 1 << 40; r0 = (2 * nin + 2) * S0 // 2 ** 23 + 1; w = 64 * ((sum(l[0] for l in LI) + 80) // 64 + 2); P = prep(LI, 0, S0, w, S0); Sout = P['layers'][-1]['S']; H, Z = P['H'], P['Z']
    total = math.prod(g); place = [math.prod(g[j + 1:]) for j in range(k)]; ns = f'namespace {mod}\n'; os.makedirs(f'{out}/{mod}', exist_ok=True)
    dig = lambda i, j: f'({i} % {g[j]})' if place[j] == 1 else f'({i} / {place[j]} % {g[j]})'
    xs = lambda i: [dig(i, j) for j in range(k)]
    enc = lambda i: ' ++ '.join(f'oneHot {q} {x}' for q, x in zip(g, xs(i))) if one else '[' + ', '.join(xs(i)) + ']'
    call = lambda i: 'program ' + ' '.join(f'↑{x}' for x in xs(i)); lst = isinstance(first_leaf(t), list)
    if not bits:
        ans = lambda i: f'({call(i)}).toNat'; cl = lambda i: f'(beatClaim 0 {ans(i)} {m})'; pos = lambda i: f'decide (0 ≤ {call(i)})'; hb = None
    else:
        ans = (lambda i: f'(({call(i)}).map Int.toNat)') if lst else (lambda i: f'[({call(i)}).toNat]'); cl = lambda i: f'(bitWrongClaim {ans(i)} {m})'
        pos = (lambda i: f'(({call(i)}).all fun v => decide (0 ≤ v))') if lst else (lambda i: f'decide (0 ≤ {call(i)})'); hb = lambda i: f'(Nat.beq (List.length {ans(i)}) {m} && List.all {ans(i)} fun b => Nat.ble b 1)'
    pt = lambda i: f"pointB (nat% {H}) (nat% {Z}) (nat% {S0}) (nat% {r0}) (nat% {Sout}) packed {cl(i)} ({enc(i)})"
    body = f"bif' ({pos('i')}) ({pt('i')}) false" if not bits else f"bif' ({pos('i')}) (bif' {hb('i')} ({pt('i')}) false) false"
    s = HEADW + ns + f"/-- the trained network: exact float32 weights as integers over powers of two -/\ndef net : List Layer := {lean_net(LI)}\n\n/-- the same network, packed for the engine -/\ndef packed : List PLayer := [{', '.join(lean_layer(l) for l in P['layers'])}]\n\n"
    s += f"/-- the program -/\ndef program ({' '.join(f'x{j}' for j in range(k))} : ℤ) : {'List ℤ' if lst else 'ℤ'} :=\n  {itree(t)}\n\ntheorem fin : finB (nat% {H}) (nat% {Z}) (nat% {S0}) (nat% {r0}) (nat% {Sout}) {nin} packed net = true := by decide +kernel\n\n"
    s += f"/-- input number `i` (digits `x_j = i / (g_(j+1) ... g_(k-1)) % g_j`): every evaluation of the network is wrong there -/\nnoncomputable def bad (i : ℕ) : Bool :=\n  bif' (Nat.blt i {total}) ({body}) false\nend {mod}\n"
    open(f'{out}/{mod}/Data.lean', 'w').write(s)
    parts = [idx[a:a + chunk] for a in range(0, len(idx), chunk)]; nf = max(1, min(files, len(parts))); mods = []
    for f in range(nf):
        s = HEADW.replace('import PR.Wrong', f'import {mod}.Data') + ns
        for c in range(f, len(parts), nf): s += f"def l{c} : List ℕ := n![{', '.join(map(str, parts[c]))}]\ntheorem c{c} : l{c}.all bad = true := by decide +kernel\n"
        open(f'{out}/{mod}/C{f}.lean', 'w').write(s + f'end {mod}\n'); mods.append(f'C{f}')
    s = HEADW.replace('import PR.Wrong', '\n'.join(f'import {mod}.{x}' for x in mods)) + ns
    s += f"def wrongIdx : List ℕ := {' ++ '.join(f'l{c}' for c in range(len(parts)))}\n"
    s += f"theorem chk : wrongIdx.all bad = true := by simp only [wrongIdx, List.all_append, {', '.join(f'c{c}' for c in range(len(parts)))}, Bool.and_self]\n"
    s += "theorem inc : incB wrongIdx = true := by decide +kernel\n"
    i0 = idx[0]; s += f"theorem one : bad {i0} = true := by decide +kernel\n"
    hx = (lambda i: f"(by intro t ht; simp only [List.mem_append] at ht; rcases ht with {' | '.join(['ht'] * k)} <;> exact oneHot_le _ _ t ht)") if one else (lambda i: "(by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega)")
    hl = (lambda i: "(by simp only [List.length_append, oneHot_length])") if one else (lambda i: "rfl")
    mapc = lambda i: f"(({enc(i)}).map fun t : ℕ => (t : ℝ))"
    if not bits:
        Q = lambda i: f"0 ≤ {call(i)} ∧ ∀ y, MNet net {mapc(i)} y → Beaten y ({call(i)}).toNat"
        concl = lambda i: f"point_beaten fin (by decide) rfl {hx(i)} {hl(i)} g3 hy"
    else:
        Q = (lambda i: f"(∀ v ∈ {call(i)}, 0 ≤ v) ∧ ∀ y, MNet net {mapc(i)} y → BitWrong y {ans(i)}") if lst else (lambda i: f"0 ≤ {call(i)} ∧ ∀ y, MNet net {mapc(i)} y → BitWrong y {ans(i)}")
        concl = lambda i: f"point_bitwrong fin (by decide) rfl {hx(i)} {hl(i)} g3 g4 hy"
    posp = (lambda: "fun v hv => of_decide_eq_true (List.all_eq_true.1 g2 v hv)") if (bits and lst) else (lambda: "of_decide_eq_true g2")
    unpack = "    obtain ⟨g1, g⟩ := bif_and g\n    obtain ⟨g2, g3⟩ := bif_and g\n" if not bits else "    obtain ⟨g1, g⟩ := bif_and g\n    obtain ⟨g2, g⟩ := bif_and g\n    obtain ⟨g3, g4⟩ := bif_and g\n"
    N = len(idx)
    s += f"\n/-- **Proved wrong on {N} of the {total} inputs.** Input number `i` has the digits `x_j = i / (g_(j+1) ... g_(k-1)) % g_j` (groups {g}); on each of these inputs every float32 evaluation of the network is wrong for the program's answer. -/\n"
    s += f"theorem main : ∃ L : List ℕ, L.Nodup ∧ L.length = {N} ∧ ∀ i ∈ L, i < {total} ∧ {Q('i')} :=\n"
    s += f"  ⟨wrongIdx, incB_nodup inc, by decide +kernel, fun i hi => by\n    have g := List.all_eq_true.1 chk i hi\n    unfold bad at g\n{unpack}"
    s += f"    exact ⟨by rwa [Nat.blt_eq] at g1, {posp()}, fun y hy => {concl('i')}⟩⟩\n\n"
    # the statement of version 5 (leanfin4) is false
    vs = [f'x{j}' for j in range(k)]; hyp = ' → '.join(f'x{j} < {g[j]}' for j in range(k))
    enc_v = ' ++ '.join(f'oneHot {q} {x}' for q, x in zip(g, vs)) if one else '[' + ', '.join(vs) + ']'
    if not bits: goal = f"∃ k : ℕ, program {' '.join(vs)} = (k : ℤ) ∧ Picks y k"; fin_l = f"not_pick_of_beaten (Int.toNat_of_nonneg (of_decide_eq_true g2)).symm ({concl(i0)})"
    elif lst: goal = f"∃ b : List ℕ, program {' '.join(vs)} = b.map Int.ofNat ∧ Bits y b"; fin_l = f"not_bits_of_wrong (map_toNat_ofNat g2).symm ({concl(i0)})"
    else: goal = f"∃ b : ℕ, program {' '.join(vs)} = (b : ℤ) ∧ Bits y [b]"; fin_l = f"not_bit_of_wrong (Int.toNat_of_nonneg (of_decide_eq_true g2)).symm ({concl(i0)})"
    s += f"/-- the target of version 5 (the program equals the network's answer on every input) is false -/\ntheorem not_agree : ¬ ∀ ({' '.join(vs)} : ℕ), {hyp} → ∀ y, MNet net (({enc_v}).map fun t : ℕ => (t : ℝ)) y → {goal} := by\n"
    s += f"  intro hall\n  have g := one\n  unfold bad at g\n{unpack.replace('    ', '  ')}  have hy := MNet.exact net {mapc(i0)} (by decide)\n"
    s += f"  exact {fin_l} (hall {' '.join(xs(i0))} {' '.join(['(by omega)'] * k)} _ hy)\n"
    names = ['main', 'not_agree']
    s += f"end {mod}\n" + ''.join(f'#print axioms {mod}.{x}\n' for x in names)
    open(f'{out}/{mod}/Main.lean', 'w').write(s)
    return mods, dict(count=N, total=total, theorems=names)


# ---- rows of a table ---------------------------------------------------------------------------------------------------------------
def rows_files(out, mod, n, t, rows, verdicts, boxes, eps=Fr(1, 10), chunk=48, files=28, readable_form=True):
    """files for the counts of rows (exact points) with agreement and with disagreement proved"""
    d = len(n['domain']); m = n['sizes'][-1]; val = n['kind'] == 'value'; D = den(t); L = {}
    if val: lo, hi = value_consts(n, t); eps = Fr(eps); D = math.lcm(D, den(lo), den(hi), den(eps)); L = dict(lo=lex(lo, D), hi=lex(hi, D), eps=lex(eps, D))
    head, P, S0, r0 = net_head(n, d); H = P['H']; os.makedirs(f'{out}/{mod}', exist_ok=True); ns = f'namespace {mod}\n'
    data = HEADW + ns + head + f"/-- the program -/\ndef prog : Pr {'Ex' if val else 'ℕ'} :=\n  {lpr(t, D, val)}\n\n"
    data += f"def claimA : Cl :=\n  {lcl(t, D, d, m, val, L)}\n\ndef claimB : Cl :=\n  {lcl_exceeds(t, D, d, L) if val else lcl_beats(t, D, d, m)}\n\n"
    data += setup_txt('SA', P, S0, r0, d, 'claimA') + setup_txt('SB', P, S0, r0, d, 'claimB')
    data += "theorem okA : SetupOK SA net := setupB_ok (by decide +kernel)\ntheorem okB : SetupOK SB net := okA\n"
    if val: data += f"theorem claimA_eq : SA.claim = prog.within SA.d {L['lo']} {L['hi']} {L['eps']} := rfl\ntheorem claimB_eq : SB.claim = prog.exceeds SB.d {L['lo']} {L['hi']} {L['eps']} := rfl\n"
    else: data += f"theorem claimA_eq : SA.claim = prog.labels SA.d {m} := by rfl\ntheorem claimB_eq : SB.claim = prog.beats SB.d {m} := by rfl\n"
    rl = lambda r: f"List.zip z![{', '.join(str(v.numerator) for v in r)}] n![{', '.join(str(v.denominator) for v in r)}]"
    data += f"\n/-- the rows of the table: entry `j` of row `i` is `n / m` for the `j`-th pair `(n, m)` -/\ndef rows : List (List (ℤ × ℕ)) := [\n  {(',' + chr(10) + '  ').join(rl(r) for r in rows)}]\n\n"
    data += f"noncomputable def fA (b : IBox) (v : List (ℤ × ℕ)) : Bool := Nat.beq b.length {d} && (inBoxB SA.H SA.S0 b v && leafB SA b)\n"
    data += f"noncomputable def fB (b : IBox) (v : List (ℤ × ℕ)) : Bool := Nat.beq b.length {d} && (inBoxB SB.H SB.S0 b v && leafB SB b)\nend {mod}\n"
    open(f'{out}/{mod}/Data.lean', 'w').write(data)
    sel = {'A': [i for i, v in enumerate(verdicts) if v == 'A'], 'B': [i for i, v in enumerate(verdicts) if v == 'B']}
    parts = {w: [sel[w][a:a + chunk] for a in range(0, len(sel[w]), chunk)] for w in 'AB'}
    jobs = [(w, c) for w in 'AB' for c in range(len(parts[w]))]; nf = max(1, min(files, len(jobs))); mods = []
    for f in range(nf):
        s = HEADW.replace('import PR.Wrong', f'import {mod}.Data') + ns
        for w, c in jobs[f::nf]:
            ids = parts[w][c]; s += f"def b{w}{c} : List IBox := [{', '.join(bx([(H + q, 1) for q in boxes[i]]) for i in ids)}]\ndef s{w}{c} : List ℕ := n![{', '.join(map(str, ids))}]\n"
            s += f"theorem w{w}{c} : walkB f{w} rows 0 b{w}{c} s{w}{c} = true := by decide +kernel\n"
        open(f'{out}/{mod}/C{f}.lean', 'w').write(s + f'end {mod}\n'); mods.append(f'C{f}')
    s = HEADW.replace('import PR.Wrong', '\n'.join(f'import {mod}.{x}' for x in mods)) + ns
    fx = f'Fin {d} → ℝ'; names = []
    if readable_form: s += readable(t, D, d, val)
    pr = "program x'" if readable_form else ("(prog.run (List.ofFn x')).eval (List.ofFn x')" if val else "prog.run (List.ofFn x')")
    clip = f"max ({rnum(lo)}) (min ({rnum(hi)}) (y.getD 0 0))" if val else ''
    for w in 'AB':
        np_ = len(parts[w]); cnt = len(sel[w])
        s += f"def ch{w} : List (List IBox × List ℕ) := [{', '.join(f'(b{w}{c}, s{w}{c})' for c in range(np_))}]\n"
        s += f"theorem w{w} : (ch{w}.all fun c => walkB f{w} rows 0 c.1 c.2) = true := by\n  simp only [ch{w}, List.all_cons, List.all_nil{''.join(f', w{w}{c}' for c in range(np_))}, Bool.and_true, Bool.true_and]\n"
        s += f"def sel{w} : List ℕ := (ch{w}.map Prod.snd).flatten\ntheorem inc{w} : incB sel{w} = true := by decide +kernel\n"
        if val:
            prop_raw = f"|(prog.run (List.ofFn x')).eval (List.ofFn x') - Max.max (({L['lo']} : Ex).eval []) (Min.min (({L['hi']} : Ex).eval []) (y.getD 0 0))| ≤ ({L['eps']} : Ex).eval []" if w == 'A' else f"({L['eps']} : Ex).eval [] < |(prog.run (List.ofFn x')).eval (List.ofFn x') - Max.max (({L['lo']} : Ex).eval []) (Min.min (({L['hi']} : Ex).eval []) (y.getD 0 0))|"
            prop = f"|{pr} - {clip}| ≤ {rnum(eps)}" if w == 'A' else f"{rnum(eps)} < |{pr} - {clip}|"
            lem = 'row_within' if w == 'A' else 'row_exceeds'; extra_args = "(by decide)"
        else:
            prop_raw = f"{'Picks' if w == 'A' else 'Beaten'} y (prog.run (List.ofFn x'))"; prop = f"{'Picks' if w == 'A' else 'Beaten'} y ({pr})"
            lem = 'row_picks' if w == 'A' else 'row_beaten'; extra_args = "(by decide) (by decide) (fun _ => rfl)" if w == 'A' else "(by decide) (fun _ => rfl)"
        if val: args = f"okA claimA_eq (by decide) (by decide)" if w == 'A' else f"okB claimB_eq (by decide) (by decide)"
        else: args = f"okA claimA_eq {extra_args}" if w == 'A' else f"okB claimB_eq {extra_args}"
        if val: args = f"{'okA' if w == 'A' else 'okB'} (by decide) {'claimA_eq' if w == 'A' else 'claimB_eq'} (by decide)"
        s += f"theorem hf{w} : ∀ b v, f{w} b v = true → ∀ x' y, Near x' (ptQ {d} v) → MNet net (List.ofFn x') y → {prop_raw} := by\n  intro b v h\n  simp only [f{w}, Bool.and_eq_true, Nat.beq_eq] at h\n  exact {lem} {args} h.1 h.2.1 h.2.2\n"
        what = ('agree: every float32 evaluation picks the program\'s answer' if w == 'A' else 'differ: every float32 evaluation is beaten (some output strictly above the program\'s)') if not val else (f'agree within {eps}' if w == 'A' else f'differ by more than {eps}')
        nm = 'agree' if w == 'A' else 'differ'; names.append(nm)
        s += f"\n/-- **{cnt} of the {len(rows)} rows {what}**, for every rounded input `x'` near the row. -/\n"
        s += f"theorem {nm} : ∃ L : List ℕ, L.Nodup ∧ L.length = {cnt} ∧ ∀ i ∈ L, i < rows.length ∧ ∀ x' y, Near x' (ptQ {d} (rows.getD i [])) → MNet net (List.ofFn x') y → {prop} := by\n"
        s += f"  refine ⟨sel{w}, incB_nodup inc{w}, by decide +kernel, fun i hi => ?_⟩\n  have h := walk_all hf{w} ch{w} w{w} i hi\n  refine ⟨h.1, fun x' y hn hy => ?_⟩\n  have h2 := h.2 x' y hn hy\n"
        if val: s += ("  rw [← program_eq]; " if readable_form else "  ") + "simp only [Ex.eval, sgn] at h2 ⊢; norm_num at h2 ⊢; exact h2\n\n"
        else: s += ("  rw [← program_eq]; exact h2\n\n" if readable_form else "  exact h2\n\n")
    s += f"end {mod}\n" + ''.join(f'#print axioms {mod}.{x}\n' for x in names)
    open(f'{out}/{mod}/{"Main" if readable_form else "Tree"}.lean', 'w').write(s)
    return mods, dict(agree=len(sel['A']), differ=len(sel['B']), undecided=len(rows) - len(sel['A']) - len(sel['B']), rows=len(rows), theorems=names)
