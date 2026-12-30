"""Lean files for networks on finite domains: every input is run through the engine."""
import os
from fractions import Fraction as Fr
from leanprep4 import layers_int, prep, lit, lean_layer
from leangen4 import lean_net, HEAD


def iex(e, p=0):
    if isinstance(e, (int, Fr)): assert Fr(e).denominator == 1; return str(int(e)) if e >= 0 else f'({int(e)})'
    o = e[0]
    if o == 'var': return f'x{e[1]}'
    if o == 'smul': s = f'{iex(e[1], 2)} * {iex(e[2], 2)}'; return f'({s})' if p > 1 else s
    if o in ('mod', 'div'): s = f"{iex(e[1], 2)} {'%' if o == 'mod' else '/'} {e[2]}"; return f'({s})' if p > 0 else s
    if o in ('max', 'min'): s = f'{o} {iex(e[1], 3)} {iex(e[2], 3)}'; return f'({s})' if p > 0 else s
    s = f"{iex(e[1], 2 if o == 'mul' else 1)} {dict(add='+', sub='-', mul='*')[o]} {iex(e[2], 2)}"; return f'({s})' if p > (1 if o == 'mul' else 0) else s


def itree(t, ind='  '):
    if t[0] == 'ret': return iex(t[1]) if not isinstance(t[1], list) else '[' + ', '.join(iex(u) for u in t[1]) + ']'
    return f"if {iex(t[1])} {'≤' if t[0] == 'ite' else '='} {iex(t[2])} then\n{ind}  {itree(t[3], ind + '  ')}\n{ind}else {itree(t[4], ind)}"


def fin_files(out, mod, n, t, w=None):
    g = n['groups']; k = len(g); LI = layers_int(n); m = n['sizes'][-1]; nin = n['sizes'][0]; one = n['finite'] == 'onehot'; bits = n['kind'] == 'bits'
    S0 = 1 << 40; r0 = (2 * nin + 2) * S0 // 2 ** 23 + 1; w = w or 64 * ((sum(l[0] for l in LI) + 80) // 64 + 2); P = prep(LI, 0, S0, w, S0); Sout = P['layers'][-1]['S']; H, Z = P['H'], P['Z']; os.makedirs(f'{out}/{mod}', exist_ok=True); ns = f'namespace {mod}\n'
    xs = [f'x{i}' for i in range(k)]; enc = ' ++ '.join(f'oneHot {q} {x}' for q, x in zip(g, xs)) if one else '[' + ', '.join(xs) + ']'; lst = isinstance(first_leaf(t), list)
    ans = f"(program {' '.join(xs)}).toNat" if not bits else f"((program {' '.join(xs)}).map Int.toNat)" if lst else f"[(program {' '.join(xs)}).toNat]"; cl = f'(pickClaim 0 {ans} {m})' if not bits else f'(bitsClaim {ans} {m})'
    call = f"program {' '.join(xs)}"; pos = f'decide (0 ≤ {call})' if not lst else f'({call}).all fun v => decide (0 ≤ v)'
    chk = f'({pos} && Nat.ble (Nat.succ {ans}) {m})' if not bits else f'(({pos}) && (Nat.beq (List.length {ans}) {m} && List.all {ans} fun b => Nat.ble b 1))'
    s = HEAD + ns + f"/-- the trained network: exact float32 weights as integers over powers of two -/\ndef net : List Layer := {lean_net(LI)}\n\n/-- the same network, packed for the engine -/\ndef packed : List PLayer := [{', '.join(lean_layer(l) for l in P['layers'])}]\n\n"
    s += f"/-- the program -/\ndef program ({' '.join(xs)} : ℤ) : {'List ℤ' if lst else 'ℤ'} :=\n  {itree(t)}\n\ntheorem fin : finB (nat% {H}) (nat% {Z}) (nat% {S0}) (nat% {r0}) (nat% {Sout}) {nin} packed net = true := by decide +kernel\n\n"
    s += f"/-- one input: does the network answer what the program returns? -/\nnoncomputable def good ({' '.join(xs)} : ℕ) : Bool :=\n  bif' {chk} (pointB (nat% {H}) (nat% {Z}) (nat% {S0}) (nat% {r0}) (nat% {Sout}) packed {cl} ({enc})) false\n\n"
    s += f"theorem good_spec {{{' '.join(xs)} : ℕ}} (h : good {' '.join(xs)} = true) :\n    {chk} = true ∧ pointB (nat% {H}) (nat% {Z}) (nat% {S0}) (nat% {r0}) (nat% {Sout}) packed {cl} ({enc}) = true := bif_and h\nend {mod}\n"
    open(f'{out}/{mod}/Data.lean', 'w').write(s); mods = []; nf = min(28, g[0]) if one else 1; rows = list(range(g[0]))
    if one:
        for f in range(nf):
            s = HEAD.replace('import PR.Gen', f'import {mod}.Data') + ns + ''.join(f'theorem r{a} : allB (fun x1 => good {a} x1) {g[1]} = true := by decide +kernel\n' for a in rows[f::nf]) + f'end {mod}\n'; open(f'{out}/{mod}/C{f}.lean', 'w').write(s); mods.append(f'C{f}')
    s = HEAD.replace('import PR.Gen', '\n'.join(f'import {mod}.{x}' for x in (mods or ['Data']))) + ns; hy = ' '.join(f'(h{i} : x{i} < {q})' for i, q in enumerate(g))
    if one: s += f"theorem all (x0 : ℕ) (h : x0 < {g[0]}) : allB (fun x1 => good x0 x1) {g[1]} = true := by\n  interval_cases x0\n" + ''.join(f'  · exact r{a}\n' for a in rows)
    else: s += 'theorem all : ' + ''.join(f'allB (fun {x} => ' for x in xs) + f"good {' '.join(xs)}" + ''.join(f') {q}' for q in reversed(g)) + ' = true := by decide +kernel\n'
    use = 'allB_spec (all x0 h0) x1 h1' if one else fold(k)
    goal = f'∃ k : ℕ, {call} = (k : ℤ) ∧ Picks y k' if not bits else f'∃ b : List ℕ, {call} = b.map Int.ofNat ∧ Bits y b' if lst else f'∃ b : ℕ, {call} = (b : ℤ) ∧ Bits y [b]'
    s += f"\n/-- For every input, every order of float32 operations and every rounding mode, the network's answer is the program's. -/\ntheorem main ({' '.join(xs)} : ℕ) {hy} (y : List ℝ) (hy : MNet net (({enc}).map fun t : ℕ => (t : ℝ)) y) : {goal} := by\n"
    s += f"  have hl : y.length = {m} := mnet_length (N := net) (by decide) hy\n  have h := {use}\n"
    s += "  obtain ⟨hc, h⟩ := good_spec h\n"
    s += f"  have h := point_sound fin (c := {cl}) (x := {enc}) (by {'intro t ht; rcases List.mem_append.1 ht with ht | ht; exact oneHot_le _ _ t ht; exact oneHot_le _ _ t ht' if one else 'intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega'}) (by {'rw [List.length_append, oneHot_length, oneHot_length]' if one else 'rfl'}) h hy\n"
    s += "  rw [Bool.and_eq_true] at hc\n"
    if not bits: s += "  exact ⟨_, (Int.toNat_of_nonneg (of_decide_eq_true hc.1)).symm, pick_holds0 hl (by have := hc.2; rwa [Nat.ble_eq] at this) h⟩\n"
    elif lst: s += "  exact ⟨_, (map_toNat_ofNat hc.1).symm, bits_holds0 hl hc.2 h⟩\n"
    else: s += "  exact ⟨_, (Int.toNat_of_nonneg (of_decide_eq_true hc.1)).symm, bits_holds0 hl hc.2 h⟩\n"
    ex = goal.replace(' y ', f' (netR net (({enc}).map fun t : ℕ => (t : ℝ))) ', 1)
    s += f"\n/-- the same for the network as a function on real numbers -/\ntheorem main_exact ({' '.join(xs)} : ℕ) {hy} : {ex} :=\n  main {' '.join(xs)} {' '.join(f'h{i}' for i in range(k))} _ (MNet.exact net _ (by decide))\nend {mod}\n#print axioms {mod}.main\n#print axioms {mod}.main_exact\n"
    open(f'{out}/{mod}/Main.lean', 'w').write(s); return mods


def first_leaf(t): return t[1] if t[0] == 'ret' else first_leaf(t[3])


def fold(k):
    e = 'all'
    for i in range(k): e = f'allB_spec ({e}) x{i} h{i}' if i else f'allB_spec all x{i} h{i}'
    return e
