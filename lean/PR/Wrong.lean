import PR.Gen

/-! # The opposite verdict: theorems that a program is WRONG

Version 5 proves that a program agrees with a network. This file proves the opposite, with the same engine and the same
meaning of "every machine evaluation" (`MNet`) and "rounded input" (`Near`); nothing of version 5 is changed.

* Classes on a box (`disagree_volume_ge`): on at least the share `K / D` of `[-1,1]^d`, for every rounded input `x'` and every
  machine evaluation on `x'`, some output is strictly larger than the one the program names for the same `x'` (`Beaten`): the
  network does not choose the program's answer under any rule for ties. If `K / D > 1/100`, the statement of `agree_volume`
  with the share `1/100` is false (`not_agree_of_disagree`).
* One clipped output (`exceeds_somewhere`): a point of `[-1,1]^d` where program and clipped output differ by more than `eps`
  for every rounded input and every machine evaluation.
* Finite domains (`point_beaten`, `point_bitwrong`): an input on which every machine evaluation is `Beaten`, or has an output
  whose sign is opposite to the program's bit (`BitWrong`); `count_le` turns a list of such inputs into a count.
* Given points, e.g. the rows of a table (`row_picks`, `row_beaten`): agreement or disagreement at one exact rational point.

Claims are written with `Cl.ite` only: `ite e f REST tt` holds iff `f < e` or `REST` (`holds_or`). -/

open MeasureTheory

namespace PR

/-! ## Claims that say "wrong" -/

/-- Some other output is strictly larger than entry `k`: the network does not choose `k` under any rule for ties. -/
def Beaten (y : List ℝ) (k : ℕ) : Prop := ∃ j < y.length, j ≠ k ∧ y.getD k 0 < y.getD j 0

theorem Beaten.not_picks {y : List ℝ} {k : ℕ} (h : Beaten y k) : ¬ Picks y k := by
  rintro ⟨_, hp⟩
  obtain ⟨j, hj, hne, hlt⟩ := h
  exact absurd (hp j hj hne) (not_lt.2 hlt.le)

theorem holds_ite (vs : List ℝ) (e f : Ex) (c d : Cl) :
    (Cl.ite e f c d).holds vs ↔ (e.eval vs ≤ f.eval vs → c.holds vs) ∧ (f.eval vs < e.eval vs → d.holds vs) := Iff.rfl

/-- `ite e f c tt` is the claim "`f < e` or `c`" -/
theorem holds_or (vs : List ℝ) (e f : Ex) (c : Cl) : (Cl.ite e f c Cl.tt).holds vs ↔ f.eval vs < e.eval vs ∨ c.holds vs := by
  rw [holds_ite]
  constructor
  · intro h
    by_cases hc : e.eval vs ≤ f.eval vs
    · exact Or.inr (h.1 hc)
    · exact Or.inl (not_le.1 hc)
  · rintro (h | h)
    · exact ⟨fun hc => absurd hc (not_le.2 h), fun _ => trivial⟩
    · exact ⟨fun _ => h, fun _ => trivial⟩

/-- the number 0 -/
def zeroEx : Ex := Ex.num false 0 1

theorem zeroEx_eval (v : List ℝ) : zeroEx.eval v = 0 := by simp [zeroEx, Ex.eval, sgn]

/-- the claim `0 < 0`, which never holds (the empty "or") -/
def neverCl : Cl := Cl.lt zeroEx zeroEx

theorem neverCl_not (vs : List ℝ) : ¬ neverCl.holds vs := by
  intro h
  have h' : zeroEx.eval vs < zeroEx.eval vs := h
  exact lt_irrefl _ h'

/-- "`y_k < y_j` for some `j < m`, `j ≠ k`"; the outputs are the variables `d, d+1, ...` -/
def beatClaim (d k : ℕ) : ℕ → Cl
  | 0 => neverCl
  | m + 1 => if m = k then beatClaim d k m else Cl.ite (Ex.var (d + m)) (Ex.var (d + k)) (beatClaim d k m) Cl.tt

theorem beatClaim_holds (x y : List ℝ) (k : ℕ) : ∀ m, (beatClaim x.length k m).holds (x ++ y) → ∃ j < m, j ≠ k ∧ y.getD k 0 < y.getD j 0
  | 0, h => absurd (show neverCl.holds (x ++ y) from h) (neverCl_not _)
  | m + 1, h => by
      unfold beatClaim at h
      by_cases hm : m = k
      · rw [ite_eq_left hm] at h
        obtain ⟨j, hj, hne, hlt⟩ := beatClaim_holds x y k m h
        exact ⟨j, by omega, hne, hlt⟩
      · rw [ite_eq_right hm, holds_or] at h
        rcases h with h | h
        · refine ⟨m, by omega, hm, ?_⟩
          simpa only [Ex.eval, getD_append_right'] using h
        · obtain ⟨j, hj, hne, hlt⟩ := beatClaim_holds x y k m h
          exact ⟨j, by omega, hne, hlt⟩

/-- claim "the network does not choose what the program returns", for `m` outputs -/
def Pr.beats (d m : ℕ) : Pr ℕ → Cl
  | ret k => beatClaim d k m
  | ite e f p q => Cl.ite e f (p.beats d m) (q.beats d m)

theorem beats_holds {x y : List ℝ} {m : ℕ} (hy : y.length = m) : ∀ (p : Pr ℕ), p.varsL ≤ x.length →
    (p.beats x.length m).holds (x ++ y) → Beaten y (p.run x)
  | .ret k, _, h => by
      obtain ⟨j, hj, hne, hlt⟩ := beatClaim_holds x y k m h
      exact ⟨j, by rw [hy]; exact hj, hne, hlt⟩
  | .ite e f p q, hv, h => by
      simp only [Pr.varsL] at hv
      have h1 := (Nat.le_max_left _ _).trans hv
      have h2 := (Nat.le_max_right _ _).trans hv
      simp only [Pr.beats, Cl.holds] at h
      rw [Ex.eval_append e ((Nat.le_max_left _ _).trans h1), Ex.eval_append f ((Nat.le_max_right _ _).trans h1)] at h
      unfold Pr.run
      by_cases hc : e.eval x ≤ f.eval x
      · rw [ite_eq_left hc]; exact beats_holds hy p ((Nat.le_max_left _ _).trans h2) (h.1 hc)
      · rw [ite_eq_right hc]; exact beats_holds hy q ((Nat.le_max_right _ _).trans h2) (h.2 (not_le.1 hc))

/-! ## Classes on a box: a lower bound for the volume of disagreement -/

theorem unitBox_eq_cube (d : ℕ) : unitBox d = cube (fun _ => (0 : ℝ)) (fun _ => 1) := by
  ext x
  show (∀ i, |x i| ≤ 1) ↔ ∀ i, |x i - 0| ≤ 1
  simp only [sub_zero]

theorem volume_unitBox (d : ℕ) : volume (unitBox d) = 2 ^ d := by
  rw [unitBox_eq_cube, volume_cube]
  simp

theorem volume_unitBox_ne_top (d : ℕ) : volume (unitBox d) ≠ ⊤ := by
  rw [volume_unitBox]; exact ENNReal.pow_ne_top (by norm_num)

theorem volume_unitBox_ne_zero (d : ℕ) : volume (unitBox d) ≠ 0 := by
  rw [volume_unitBox]; exact pow_ne_zero _ (by norm_num)

/-- **Classes on a box, proved wrong.** From a tree of boxes whose count of given-up volume is at most the share `(D - K) / D`
of `[-1,1]^d`: the inputs `x` such that, for every `x'` that is `x` up to rounding and every machine evaluation of the network
on `x'`, some output is strictly larger than the one the program names for the same `x'`, fill at least the share `K / D`. -/
theorem disagree_volume_ge {P : Setup} {N : List Layer} (ok : SetupOK P N) {p : Pr ℕ} {m : ℕ} (hc : P.claim = p.beats P.d m)
    (hv : p.varsL ≤ P.d) (hm : ∀ hN : N ≠ [], (N.getLast hN).W.length = m) {t : Tr} {T K D B : ℕ} (hKD : K ≤ D) (hD : 0 < D)
    (h : treeN P t T (box1 P.H P.S0 P.d) ≤ B) (hB : Nat.ble (D * B) ((D - K) * 2 ^ (20 + T)) = true) :
    ENNReal.ofReal (K / D) * volume (unitBox P.d) ≤
      volume {x | x ∈ unitBox P.d ∧ ∀ x' y, Near x' x → MNet N (List.ofFn x') y → Beaten y (p.run (List.ofFn x'))} := by
  have hN : N ≠ [] := ok.2.2.2.2.1
  have tv := tree_volume ok t T (b := box1 P.H P.S0 P.d) (by simp [box1])
  rw [cube_box1 ok.2.1] at tv
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have KD : (K : ℝ) ≤ D := by exact_mod_cast hKD
  have hq : ((treeN P t T (box1 P.H P.S0 P.d) : ℕ) : ℝ) / 2 ^ (20 + T) ≤ ((D : ℝ) - K) / D := by
    have h1 : D * treeN P t T (box1 P.H P.S0 P.d) ≤ (D - K) * 2 ^ (20 + T) :=
      (Nat.mul_le_mul_left D h).trans (by rwa [Nat.ble_eq] at hB)
    have h2 : (D : ℝ) * (treeN P t T (box1 P.H P.S0 P.d) : ℝ) ≤ ((D - K : ℕ) : ℝ) * 2 ^ (20 + T) := by exact_mod_cast h1
    rw [Nat.cast_sub hKD] at h2
    rw [div_le_div_iff₀ (by positivity) D0]
    linarith
  have hbad : volume {x | x ∈ unitBox P.d ∧ ¬ Good P N x} ≤ ENNReal.ofReal (((D : ℝ) - K) / D) * volume (unitBox P.d) :=
    tv.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hq) le_rfl)
  have cover : unitBox P.d ⊆ {x | x ∈ unitBox P.d ∧ ∀ x' y, Near x' x → MNet N (List.ofFn x') y → Beaten y (p.run (List.ofFn x'))} ∪
      {x | x ∈ unitBox P.d ∧ ¬ Good P N x} := by
    intro x hx
    by_cases g : Good P N x
    · refine Or.inl ⟨hx, fun x' y hn hy => ?_⟩
      have hg := g x' y hn hy
      rw [hc] at hg
      have lx : (List.ofFn x').length = P.d := by simp
      have ly : y.length = m := by rw [mnet_length hN hy, hm hN]
      exact beats_holds ly p (by rw [lx]; exact hv) (by rw [lx]; exact hg)
    · exact Or.inr ⟨hx, g⟩
  have h3 := (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add le_rfl hbad))
  have e1 : (K : ℝ) / D + ((D : ℝ) - K) / D = 1 := by rw [← add_div, div_eq_one_iff_eq D0.ne']; ring
  have hsum : ENNReal.ofReal ((K : ℝ) / D) * volume (unitBox P.d) + ENNReal.ofReal (((D : ℝ) - K) / D) * volume (unitBox P.d) =
      volume (unitBox P.d) := by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (div_nonneg (sub_nonneg.2 KD) D0.le), e1, ENNReal.ofReal_one, one_mul]
  have hfin : ENNReal.ofReal (((D : ℝ) - K) / D) * volume (unitBox P.d) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_unitBox_ne_top _)
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  rw [hsum]; exact h3

/-- the same for the network as a function on real numbers -/
theorem disagree_volume_ge_exact {d : ℕ} {N : List Layer} (hN : ∀ L ∈ N, L.W.length = L.b.length) {p : (Fin d → ℝ) → ℕ} {r : ENNReal}
    (h : r ≤ volume {x : Fin d → ℝ | x ∈ unitBox d ∧ ∀ x' y, Near x' x → MNet N (List.ofFn x') y → Beaten y (p x')}) :
    r ≤ volume {x : Fin d → ℝ | x ∈ unitBox d ∧ Beaten (netR N (List.ofFn x)) (p x)} :=
  h.trans (measure_mono fun x hx => ⟨hx.1, hx.2 x _ (near_refl x) (MNet.exact N _ hN)⟩)

/-- a lower bound with the share `s` gives "more than the share `q`" for every `q < s` -/
theorem lt_of_share {d : ℕ} {S : Set (Fin d → ℝ)} {q s : ℝ} (hq : 0 ≤ q) (hs : q < s)
    (h : ENNReal.ofReal s * volume (unitBox d) ≤ volume S) : ENNReal.ofReal q * volume (unitBox d) < volume S :=
  lt_of_lt_of_le ((ENNReal.mul_lt_mul_iff_left (volume_unitBox_ne_zero d) (volume_unitBox_ne_top d)).2
    ((ENNReal.ofReal_lt_ofReal_iff (hq.trans_lt hs)).2 hs)) h

/-- **The 99% statement fails.** With the lower bound above for a share `s` larger than `q ≥ 0`, the statement of
`agree_volume` with the share `q` (version 5 proves it with `q = 1/100` for programs it accepts) is false. -/
theorem not_agree_of_disagree {d : ℕ} {N : List Layer} (hN : ∀ L ∈ N, L.W.length = L.b.length) {p : (Fin d → ℝ) → ℕ} {q s : ℝ}
    (hq : 0 ≤ q) (hs : q < s)
    (h : ENNReal.ofReal s * volume (unitBox d) ≤ volume {x : Fin d → ℝ | x ∈ unitBox d ∧ ∀ x' y, Near x' x → MNet N (List.ofFn x') y → Beaten y (p x')}) :
    ¬ volume {x : Fin d → ℝ | x ∈ unitBox d ∧ ¬ ∀ x' y, Near x' x → MNet N (List.ofFn x') y → Picks y (p x')} ≤
      ENNReal.ofReal q * volume (unitBox d) := by
  intro hA
  have sub : {x : Fin d → ℝ | x ∈ unitBox d ∧ ∀ x' y, Near x' x → MNet N (List.ofFn x') y → Beaten y (p x')} ⊆
      {x | x ∈ unitBox d ∧ ¬ ∀ x' y, Near x' x → MNet N (List.ofFn x') y → Picks y (p x')} :=
    fun x hx => ⟨hx.1, fun g => (hx.2 x _ (near_refl x) (MNet.exact N _ hN)).not_picks (g x _ (near_refl x) (MNet.exact N _ hN))⟩
  have h2 := (ENNReal.mul_le_mul_iff_left (volume_unitBox_ne_zero d) (volume_unitBox_ne_top d)).1 (h.trans ((measure_mono sub).trans hA))
  exact absurd ((ENNReal.ofReal_le_ofReal_iff hq).1 h2) (not_le.2 hs)

/-! ## One clipped output: a point where program and network certainly differ by more than `eps` -/

/-- claim "program and clipped output differ by more than `eps`" (`e - clip > eps` or `clip - e > eps`) -/
def Pr.exceeds (d : ℕ) (lo hi eps : Ex) : Pr Ex → Cl
  | ret e => Cl.ite (Ex.sub e (clipEx lo hi (Ex.var d))) eps (Cl.lt eps (Ex.sub (clipEx lo hi (Ex.var d)) e)) Cl.tt
  | ite e f p q => Cl.ite e f (p.exceeds d lo hi eps) (q.exceeds d lo hi eps)

theorem exceeds_holds {x y : List ℝ} {lo hi eps : Ex} (h0 : lo.vars = 0 ∧ hi.vars = 0 ∧ eps.vars = 0) : ∀ (p : Pr Ex), p.varsE ≤ x.length →
    (p.exceeds x.length lo hi eps).holds (x ++ y) →
      eps.eval [] < |(p.run x).eval x - Max.max (lo.eval []) (Min.min (hi.eval []) (y.getD 0 0))|
  | .ret e, hv, h => by
      have c : ∀ g : Ex, g.vars = 0 → g.eval (x ++ y) = g.eval [] := by
        intro g hg; have := Ex.eval_append (x := []) (y := x ++ y) g (by simp [hg]); simpa using this
      have hy : (Ex.var x.length).eval (x ++ y) = y.getD 0 0 := by simpa [Ex.eval] using getD_append_right' x y 0
      have h' := (holds_or _ _ _ _).1 h
      simp only [Cl.holds, clipEx, Ex.eval] at h'
      simp only [Ex.eval] at hy
      rw [hy, c lo h0.1, c hi h0.2.1, c eps h0.2.2, Ex.eval_append e hv] at h'
      show eps.eval [] < |e.eval x - Max.max (lo.eval []) (Min.min (hi.eval []) (y.getD 0 0))|
      rcases h' with h' | h'
      · linarith [le_abs_self (e.eval x - Max.max (lo.eval []) (Min.min (hi.eval []) (y.getD 0 0)))]
      · linarith [neg_abs_le (e.eval x - Max.max (lo.eval []) (Min.min (hi.eval []) (y.getD 0 0)))]
  | .ite e f p q, hv, h => by
      simp only [Pr.varsE] at hv
      have h1 := (Nat.le_max_left _ _).trans hv
      have h2 := (Nat.le_max_right _ _).trans hv
      simp only [Pr.exceeds, Cl.holds] at h
      rw [Ex.eval_append e ((Nat.le_max_left _ _).trans h1), Ex.eval_append f ((Nat.le_max_right _ _).trans h1)] at h
      unfold Pr.run
      by_cases hc : e.eval x ≤ f.eval x
      · rw [ite_eq_left hc]; exact exceeds_holds h0 p ((Nat.le_max_left _ _).trans h2) (h.1 hc)
      · rw [ite_eq_right hc]; exact exceeds_holds h0 q ((Nat.le_max_right _ _).trans h2) (h.2 (not_le.1 hc))

/-- the centre of every box of the tree lies in `[-1,1]^d` when this check says yes -/
def centreInB (H S0 : ℕ) (b : IBox) : Bool := b.all fun q => Nat.ble q.1 (H + S0) && Nat.ble H (q.1 + S0)

theorem centre_mem {H S0 d : ℕ} (hS : 0 < S0) {b : IBox} (hb : b.length = d) (hin : centreInB H S0 b = true) :
    cR H S0 d b ∈ unitBox d := by
  show ∀ i, |cR H S0 d b i| ≤ 1
  intro i
  have hi : (i : ℕ) < b.length := by rw [hb]; exact i.2
  have hq := List.all_eq_true.1 hin _ (List.getElem_mem hi)
  simp only [Bool.and_eq_true, Nat.ble_eq] at hq
  have S0' : (0 : ℝ) < S0 := by exact_mod_cast hS
  have g : b.getD i (0, 0) = b[(i : ℕ)] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have h1 : ((b[(i : ℕ)]).1 : ℝ) ≤ H + S0 := by exact_mod_cast hq.1
  have h2 : (H : ℝ) ≤ (b[(i : ℕ)]).1 + S0 := by exact_mod_cast hq.2
  show |(((b.getD i (0, 0)).1 : ℝ) - H) / S0| ≤ 1
  rw [g, abs_le]
  constructor
  · rw [le_div_iff₀ S0']; linarith
  · rw [div_le_iff₀ S0']; linarith

theorem centre_in_cube (H S0 d : ℕ) (b : IBox) : cR H S0 d b ∈ cube (cR H S0 d b) (hR S0 d b) := by
  intro i; rw [sub_self, abs_zero]; unfold hR; positivity

/-- **One clipped output, proved wrong.** If the engine shows on one box with centre in `[-1,1]^d` that program and clipped
output differ by more than `eps`, the centre is a point where this holds for every rounded input and every machine evaluation. -/
theorem exceeds_somewhere {P : Setup} {N : List Layer} (ok : SetupOK P N) {p : Pr Ex} {lo hi eps : Ex}
    (h0 : lo.vars = 0 ∧ hi.vars = 0 ∧ eps.vars = 0) (hc : P.claim = p.exceeds P.d lo hi eps) (hv : p.varsE ≤ P.d)
    {t : Tr} {b : IBox} (hb : b.length = P.d) (hin : centreInB P.H P.S0 b = true) (h : treeB P t b = true) :
    ∃ x ∈ unitBox P.d, ∀ x' y, Near x' x → MNet N (List.ofFn x') y →
      eps.eval [] < |(p.run (List.ofFn x')).eval (List.ofFn x') - Max.max (lo.eval []) (Min.min (hi.eval []) (y.getD 0 0))| := by
  refine ⟨cR P.H P.S0 P.d b, centre_mem ok.2.1 hb hin, fun x' y hn hy => ?_⟩
  have hg := tree_all ok t hb h _ (centre_in_cube _ _ _ _) x' y hn hy
  rw [hc] at hg
  have lx : (List.ofFn x').length = P.d := by simp
  exact exceeds_holds h0 p (by rw [lx]; exact hv) (by rw [lx]; exact hg)

/-! ## Finite domains -/

theorem beat_holds0 {y : List ℝ} {k m : ℕ} (hy : y.length = m) (h : (beatClaim 0 k m).holds y) : Beaten y k := by
  obtain ⟨j, hj, hne, hlt⟩ := beatClaim_holds [] y k m (by simpa using h)
  exact ⟨j, by rw [hy]; exact hj, hne, hlt⟩

/-- Some output has the sign opposite to the program's bit, strictly: the bits differ under any rule for an output 0. -/
def BitWrong (y : List ℝ) (bits : List ℕ) : Prop :=
  ∃ i < y.length, (bits.getD i 0 = 1 ∧ y.getD i 0 < 0) ∨ (bits.getD i 0 = 0 ∧ 0 < y.getD i 0)

theorem BitWrong.not_bits {y : List ℝ} {bits : List ℕ} (h : BitWrong y bits) : ¬ Bits y bits := by
  rintro ⟨_, hb⟩
  obtain ⟨i, hi, h1⟩ := h
  rcases hb i hi with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h1 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · linarith
  · omega
  · omega
  · linarith

/-- the claim `BitWrong` for the first `m` outputs -/
def bitWrongClaim (bits : List ℕ) : ℕ → Cl
  | 0 => neverCl
  | m + 1 => if bits.getD m 0 = 1 then Cl.ite zeroEx (Ex.var m) (bitWrongClaim bits m) Cl.tt
      else Cl.ite (Ex.var m) zeroEx (bitWrongClaim bits m) Cl.tt

theorem bitWrongClaim_holds {y : List ℝ} (bits : List ℕ) (h01 : ∀ b ∈ bits, b ≤ 1) : ∀ m, m ≤ bits.length →
    (bitWrongClaim bits m).holds y → ∃ i < m, (bits.getD i 0 = 1 ∧ y.getD i 0 < 0) ∨ (bits.getD i 0 = 0 ∧ 0 < y.getD i 0)
  | 0, _, h => absurd (show neverCl.holds y from h) (neverCl_not _)
  | m + 1, hm, h => by
      have hlt : m < bits.length := by omega
      have hle : bits.getD m 0 ≤ 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact h01 _ (List.getElem_mem _)
      unfold bitWrongClaim at h
      by_cases hb : bits.getD m 0 = 1
      · rw [ite_eq_left hb, holds_or, zeroEx_eval] at h
        rcases h with h | h
        · exact ⟨m, by omega, Or.inl ⟨hb, by simpa only [Ex.eval] using h⟩⟩
        · obtain ⟨i, hi, hh⟩ := bitWrongClaim_holds bits h01 m (by omega) h
          exact ⟨i, by omega, hh⟩
      · rw [ite_eq_right hb, holds_or, zeroEx_eval] at h
        rcases h with h | h
        · exact ⟨m, by omega, Or.inr ⟨by omega, by simpa only [Ex.eval] using h⟩⟩
        · obtain ⟨i, hi, hh⟩ := bitWrongClaim_holds bits h01 m (by omega) h
          exact ⟨i, by omega, hh⟩

theorem bitWrong_holds0 {y : List ℝ} {bits : List ℕ} {m : ℕ} (hy : y.length = m)
    (hb : (Nat.beq bits.length m && bits.all fun b => Nat.ble b 1) = true) (h : (bitWrongClaim bits m).holds y) : BitWrong y bits := by
  simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.ble_eq] at hb
  obtain ⟨hl, h01⟩ := hb
  obtain ⟨i, hi, hh⟩ := bitWrongClaim_holds bits h01 m (by omega) h
  exact ⟨i, by omega, hh⟩

/-- **Finite domain, classes: one input on which every machine evaluation is `Beaten`.** -/
theorem point_beaten {H Z S0 r0 Sout nin : ℕ} {layers : List PLayer} {N : List Layer} (h0 : finB H Z S0 r0 Sout nin layers N = true)
    {k m : ℕ} {x : List ℕ} (hN : N ≠ []) (hm : (N.getLast hN).W.length = m) (hx : ∀ t ∈ x, t ≤ 1) (hl : x.length = nin)
    (h : pointB H Z S0 r0 Sout layers (beatClaim 0 k m) x = true) {y : List ℝ} (hy : MNet N (x.map fun t : ℕ => (t : ℝ)) y) :
    Beaten y k :=
  beat_holds0 (by rw [mnet_length hN hy, hm]) (point_sound h0 hx hl h hy)

/-- **Finite domain, bits: one input on which every machine evaluation has an output of the wrong sign.** -/
theorem point_bitwrong {H Z S0 r0 Sout nin : ℕ} {layers : List PLayer} {N : List Layer} (h0 : finB H Z S0 r0 Sout nin layers N = true)
    {bits : List ℕ} {m : ℕ} {x : List ℕ} (hN : N ≠ []) (hm : (N.getLast hN).W.length = m) (hx : ∀ t ∈ x, t ≤ 1) (hl : x.length = nin)
    (hb : (Nat.beq bits.length m && bits.all fun b => Nat.ble b 1) = true)
    (h : pointB H Z S0 r0 Sout layers (bitWrongClaim bits m) x = true) {y : List ℝ} (hy : MNet N (x.map fun t : ℕ => (t : ℝ)) y) :
    BitWrong y bits :=
  bitWrong_holds0 (by rw [mnet_length hN hy, hm]) hb (point_sound h0 hx hl h hy)

theorem not_pick_of_beaten {y : List ℝ} {k : ℕ} {v : ℤ} (hv : v = (k : ℤ)) (h : Beaten y k) : ¬ ∃ j : ℕ, v = (j : ℤ) ∧ Picks y j := by
  rintro ⟨j, hj, hp⟩
  have e : j = k := by omega
  exact h.not_picks (e ▸ hp)

theorem map_ofNat_inj : ∀ {a b : List ℕ}, a.map Int.ofNat = b.map Int.ofNat → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, z :: b, h => by
      simp only [List.map_cons, List.cons.injEq, Int.ofNat.injEq] at h
      rw [h.1, map_ofNat_inj h.2]

theorem not_bits_of_wrong {y : List ℝ} {bits : List ℕ} {v : List ℤ} (hv : v = bits.map Int.ofNat) (h : BitWrong y bits) :
    ¬ ∃ b : List ℕ, v = b.map Int.ofNat ∧ Bits y b := by
  rintro ⟨b, hb, hB⟩
  have e : b = bits := map_ofNat_inj (hb.symm.trans hv)
  exact h.not_bits (e ▸ hB)

theorem not_bit_of_wrong {y : List ℝ} {k : ℕ} {v : ℤ} (hv : v = (k : ℤ)) (h : BitWrong y [k]) : ¬ ∃ b : ℕ, v = (b : ℤ) ∧ Bits y [b] := by
  rintro ⟨b, hb, hB⟩
  have e : b = k := by omega
  exact h.not_bits (e ▸ hB)

/-! ## Counting -/

/-- the numbers of the list are strictly increasing -/
def incB : List ℕ → Bool
  | a :: b :: l => Nat.blt a b && incB (b :: l)
  | _ => true

theorem incB_spec : ∀ {a : ℕ} {l : List ℕ}, incB (a :: l) = true → (∀ b ∈ l, a < b) ∧ incB l = true
  | _, [], _ => ⟨by simp, rfl⟩
  | a, b :: l, h => by
      simp only [incB, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨h1, _⟩ := incB_spec h.2
      refine ⟨fun c hc => ?_, h.2⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h.1
      · exact lt_trans h.1 (h1 c hc)

theorem incB_nodup : ∀ {l : List ℕ}, incB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: _, h => by
      obtain ⟨h1, h2⟩ := incB_spec h
      exact List.nodup_cons.2 ⟨fun ha => lt_irrefl a (h1 a ha), incB_nodup h2⟩

/-- distinct numbers below `n` that all have the property `Q`: at least that many numbers below `n` have it -/
theorem count_le {n : ℕ} {Q : ℕ → Prop} [DecidablePred Q] {l : List ℕ} (hl : incB l = true) (h : ∀ i ∈ l, i < n ∧ Q i) :
    l.length ≤ ((Finset.range n).filter Q).card := by
  rw [← List.toFinset_card_of_nodup (incB_nodup hl)]
  exact Finset.card_le_card fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (h i (List.mem_toFinset.1 hi)).1, (h i (List.mem_toFinset.1 hi)).2⟩

/-! ## Given points (rows of a table) -/

/-- an exact point: entry `j` is `n / m` for the `j`-th pair `(n, m)` -/
noncomputable def ptQ (d : ℕ) (v : List (ℤ × ℕ)) : Fin d → ℝ := fun j => ((v.getD j (0, 1)).1 : ℝ) / ((v.getD j (0, 1)).2 : ℝ)

/-- the point lies in the box: `|n S0 - (c - H) m| ≤ h m` for each entry, in integers -/
def inBoxB (H S0 : ℕ) : IBox → List (ℤ × ℕ) → Bool
  | p :: b, q :: v => (Nat.blt 0 q.2 && (decide (q.1 * (S0 : ℤ) - ((p.1 : ℤ) - H) * q.2 ≤ (p.2 : ℤ) * q.2) &&
      decide (((p.1 : ℤ) - H) * q.2 - q.1 * (S0 : ℤ) ≤ (p.2 : ℤ) * q.2))) && inBoxB H S0 b v
  | [], [] => true
  | _, _ => false

theorem inBoxB_spec {H S0 : ℕ} : ∀ {b : IBox} {v : List (ℤ × ℕ)}, inBoxB H S0 b v = true → ∀ j < b.length,
    0 < (v.getD j (0, 1)).2 ∧
      |((v.getD j (0, 1)).1 : ℝ) * S0 - (((b.getD j (0, 0)).1 : ℝ) - H) * (v.getD j (0, 1)).2| ≤ ((b.getD j (0, 0)).2 : ℝ) * (v.getD j (0, 1)).2
  | p :: b, q :: v, h, j, hj => by
      simp only [inBoxB, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
      cases j with
      | zero =>
        simp only [List.getD_cons_zero]
        refine ⟨h.1.1, ?_⟩
        have a1 : (((q.1 * (S0 : ℤ) - ((p.1 : ℤ) - H) * q.2 : ℤ)) : ℝ) ≤ (((p.2 : ℤ) * q.2 : ℤ) : ℝ) := by exact_mod_cast h.1.2.1
        have a2 : (((((p.1 : ℤ) - H) * q.2 - q.1 * (S0 : ℤ)) : ℤ) : ℝ) ≤ (((p.2 : ℤ) * q.2 : ℤ) : ℝ) := by exact_mod_cast h.1.2.2
        push_cast at a1 a2
        exact abs_le.2 ⟨by linarith, by linarith⟩
      | succ j =>
        simp only [List.getD_cons_succ]
        exact inBoxB_spec h.2 j (by simpa using hj)
  | [], _, _, j, hj => by simp at hj
  | _ :: _, [], h, _, _ => by simp [inBoxB] at h

theorem ptQ_mem {H S0 d : ℕ} (hS : 0 < S0) {b : IBox} {v : List (ℤ × ℕ)} (hb : b.length = d) (h : inBoxB H S0 b v = true) :
    ptQ d v ∈ cube (cR H S0 d b) (hR S0 d b) := by
  intro j
  obtain ⟨m0, hm⟩ := inBoxB_spec h j (by rw [hb]; exact j.2)
  have m0' : (0 : ℝ) < ((v.getD j (0, 1)).2 : ℝ) := by exact_mod_cast m0
  have S0' : (0 : ℝ) < S0 := by exact_mod_cast hS
  show |((v.getD j (0, 1)).1 : ℝ) / ((v.getD j (0, 1)).2 : ℝ) - (((b.getD j (0, 0)).1 : ℝ) - H) / S0| ≤ ((b.getD j (0, 0)).2 : ℝ) / S0
  have e : ((v.getD j (0, 1)).1 : ℝ) / ((v.getD j (0, 1)).2 : ℝ) - (((b.getD j (0, 0)).1 : ℝ) - H) / S0 =
      (((v.getD j (0, 1)).1 : ℝ) * S0 - (((b.getD j (0, 0)).1 : ℝ) - H) * (v.getD j (0, 1)).2) / (((v.getD j (0, 1)).2 : ℝ) * S0) := by
    field_simp
  rw [e, abs_div, abs_of_pos (mul_pos m0' S0'), div_le_div_iff₀ (mul_pos m0' S0') S0']
  have := mul_le_mul_of_nonneg_right hm S0'.le
  linarith

/-- **One given point.** If the engine says yes on a box that contains the exact point `ptQ d v`, the claim holds at that point
for every rounded input and every machine evaluation. -/
theorem row_good {P : Setup} {N : List Layer} (ok : SetupOK P N) {b : IBox} {v : List (ℤ × ℕ)} (hb : b.length = P.d)
    (hin : inBoxB P.H P.S0 b v = true) (h : leafB P b = true) : Good P N (ptQ P.d v) :=
  leafB_sound ok hb h (ptQ_mem ok.2.1 hb hin)

/-- agreement at one given point: every machine evaluation picks the program's answer -/
theorem row_picks {P : Setup} {N : List Layer} (ok : SetupOK P N) {p : Pr ℕ} {m : ℕ} (hc : P.claim = p.labels P.d m) (hv : p.varsL ≤ P.d)
    (hl : p.maxLabel < m) (hm : ∀ hN : N ≠ [], (N.getLast hN).W.length = m) {b : IBox} {v : List (ℤ × ℕ)} (hb : b.length = P.d)
    (hin : inBoxB P.H P.S0 b v = true) (h : leafB P b = true) :
    ∀ x' y, Near x' (ptQ P.d v) → MNet N (List.ofFn x') y → Picks y (p.run (List.ofFn x')) := by
  intro x' y hn hy
  have hN : N ≠ [] := ok.2.2.2.2.1
  have hg := row_good ok hb hin h x' y hn hy
  rw [hc] at hg
  have lx : (List.ofFn x').length = P.d := by simp
  have ly : y.length = m := by rw [mnet_length hN hy, hm hN]
  refine ⟨by rw [ly]; exact (p.run_le _).trans_lt hl, labels_holds (m := m) ly p (by rw [lx]; exact hv) ?_⟩
  rw [lx]; exact hg

/-- disagreement at one given point: every machine evaluation is `Beaten` -/
theorem row_beaten {P : Setup} {N : List Layer} (ok : SetupOK P N) {p : Pr ℕ} {m : ℕ} (hc : P.claim = p.beats P.d m) (hv : p.varsL ≤ P.d)
    (hm : ∀ hN : N ≠ [], (N.getLast hN).W.length = m) {b : IBox} {v : List (ℤ × ℕ)} (hb : b.length = P.d)
    (hin : inBoxB P.H P.S0 b v = true) (h : leafB P b = true) :
    ∀ x' y, Near x' (ptQ P.d v) → MNet N (List.ofFn x') y → Beaten y (p.run (List.ofFn x')) := by
  intro x' y hn hy
  have hN : N ≠ [] := ok.2.2.2.2.1
  have hg := row_good ok hb hin h x' y hn hy
  rw [hc] at hg
  have lx : (List.ofFn x').length = P.d := by simp
  have ly : y.length = m := by rw [mnet_length hN hy, hm hN]
  exact beats_holds ly p (by rw [lx]; exact hv) (by rw [lx]; exact hg)

/-- within `eps` at one given point (one clipped output) -/
theorem row_within {P : Setup} {N : List Layer} (ok : SetupOK P N) {p : Pr Ex} {lo hi eps : Ex} (h0 : lo.vars = 0 ∧ hi.vars = 0 ∧ eps.vars = 0)
    (hc : P.claim = p.within P.d lo hi eps) (hv : p.varsE ≤ P.d) {b : IBox} {v : List (ℤ × ℕ)} (hb : b.length = P.d)
    (hin : inBoxB P.H P.S0 b v = true) (h : leafB P b = true) :
    ∀ x' y, Near x' (ptQ P.d v) → MNet N (List.ofFn x') y →
      |(p.run (List.ofFn x')).eval (List.ofFn x') - Max.max (lo.eval []) (Min.min (hi.eval []) (y.getD 0 0))| ≤ eps.eval [] := by
  intro x' y hn hy
  have hg := row_good ok hb hin h x' y hn hy
  rw [hc] at hg
  have lx : (List.ofFn x').length = P.d := by simp
  exact within_holds h0 p (by rw [lx]; exact hv) (by rw [lx]; exact hg)

/-- more than `eps` apart at one given point (one clipped output) -/
theorem row_exceeds {P : Setup} {N : List Layer} (ok : SetupOK P N) {p : Pr Ex} {lo hi eps : Ex} (h0 : lo.vars = 0 ∧ hi.vars = 0 ∧ eps.vars = 0)
    (hc : P.claim = p.exceeds P.d lo hi eps) (hv : p.varsE ≤ P.d) {b : IBox} {v : List (ℤ × ℕ)} (hb : b.length = P.d)
    (hin : inBoxB P.H P.S0 b v = true) (h : leafB P b = true) :
    ∀ x' y, Near x' (ptQ P.d v) → MNet N (List.ofFn x') y →
      eps.eval [] < |(p.run (List.ofFn x')).eval (List.ofFn x') - Max.max (lo.eval []) (Min.min (hi.eval []) (y.getD 0 0))| := by
  intro x' y hn hy
  have hg := row_good ok hb hin h x' y hn hy
  rw [hc] at hg
  have lx : (List.ofFn x').length = P.d := by simp
  exact exceeds_holds h0 p (by rw [lx]; exact hv) (by rw [lx]; exact hg)

/-! ## Walking the rows of a table -/

/-- Walk the rows `rs`, numbered from `i0`, and check `f` on the selected ones: `sel` lists their numbers in increasing order,
`bs` holds one box for each of them. -/
noncomputable def walkB (f : IBox → List (ℤ × ℕ) → Bool) (rs : List (List (ℤ × ℕ))) : ℕ → List IBox → List ℕ → Bool :=
  @List.rec (List (ℤ × ℕ)) (fun _ => ℕ → List IBox → List ℕ → Bool)
    (fun _ _ sel => @List.rec ℕ (fun _ => Bool) true (fun _ _ _ => false) sel)
    (fun v _ ih i0 bs sel => @List.rec ℕ (fun _ => Bool) true
      (fun j js _ => @List.rec IBox (fun _ => Bool) false
        (fun b bs' _ => bif' (Nat.beq i0 j) (f b v && ih (Nat.succ i0) bs' js) (ih (Nat.succ i0) bs sel)) bs) sel)
    rs

section walk
variable (f : IBox → List (ℤ × ℕ) → Bool) (i0 j : ℕ) (v : List (ℤ × ℕ)) (vs : List (List (ℤ × ℕ))) (b : IBox) (bs : List IBox) (js : List ℕ)
theorem walkB_nil_nil : walkB f [] i0 bs [] = true := rfl
theorem walkB_nil_cons : walkB f [] i0 bs (j :: js) = false := rfl
theorem walkB_cons_nil : walkB f (v :: vs) i0 bs [] = true := rfl
theorem walkB_cons_cons_nil : walkB f (v :: vs) i0 [] (j :: js) = false := rfl
theorem walkB_cons_cons : walkB f (v :: vs) i0 (b :: bs) (j :: js) =
    bif' (Nat.beq i0 j) (f b v && walkB f vs (i0 + 1) bs js) (walkB f vs (i0 + 1) (b :: bs) (j :: js)) := rfl
end walk

theorem walkB_spec {f : IBox → List (ℤ × ℕ) → Bool} {Q : List (ℤ × ℕ) → Prop} (hf : ∀ b v, f b v = true → Q v) :
    ∀ (rs : List (List (ℤ × ℕ))) (i0 : ℕ) (bs : List IBox) (sel : List ℕ), walkB f rs i0 bs sel = true →
      ∀ j ∈ sel, i0 ≤ j ∧ j < i0 + rs.length ∧ Q (rs.getD (j - i0) [])
  | [], _, _, [], _ => by simp
  | [], i0, bs, j :: js, h => by rw [walkB_nil_cons] at h; exact absurd h (by simp)
  | _ :: _, _, _, [], _ => by simp
  | v :: vs, i0, [], j :: js, h => by rw [walkB_cons_cons_nil] at h; exact absurd h (by simp)
  | v :: vs, i0, b :: bs, j :: js, h => by
      rw [walkB_cons_cons] at h
      cases hb : Nat.beq i0 j with
      | true =>
        rw [hb, bif'_true, Bool.and_eq_true] at h
        have e : i0 = j := Nat.eq_of_beq_eq_true hb
        have ih := walkB_spec hf vs (i0 + 1) bs js h.2
        intro k hk
        rcases List.mem_cons.1 hk with hk | hk
        · subst hk
          refine ⟨by omega, by simp only [List.length_cons]; omega, ?_⟩
          rw [show k - i0 = 0 by omega, List.getD_cons_zero]; exact hf b v h.1
        · obtain ⟨_, a2, a3⟩ := ih k hk
          refine ⟨by omega, by simp only [List.length_cons]; omega, ?_⟩
          rw [show k - i0 = (k - (i0 + 1)) + 1 by omega, List.getD_cons_succ]; exact a3
      | false =>
        rw [hb, bif'_false] at h
        have ih := walkB_spec hf vs (i0 + 1) (b :: bs) (j :: js) h
        intro k hk
        obtain ⟨_, a2, a3⟩ := ih k hk
        refine ⟨by omega, by simp only [List.length_cons]; omega, ?_⟩
        rw [show k - i0 = (k - (i0 + 1)) + 1 by omega, List.getD_cons_succ]; exact a3

/-- the selected rows of several walks over the same rows -/
theorem walk_all {f : IBox → List (ℤ × ℕ) → Bool} {Q : List (ℤ × ℕ) → Prop} (hf : ∀ b v, f b v = true → Q v) {rs : List (List (ℤ × ℕ))} :
    ∀ (cs : List (List IBox × List ℕ)), (cs.all fun c => walkB f rs 0 c.1 c.2) = true →
      ∀ j ∈ (cs.map Prod.snd).flatten, j < rs.length ∧ Q (rs.getD j [])
  | [], _, j, hj => by simp at hj
  | c :: cs, h, j, hj => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.map_cons, List.flatten_cons, List.mem_append] at hj
      rcases hj with hj | hj
      · obtain ⟨_, a2, a3⟩ := walkB_spec hf rs 0 c.1 c.2 h.1 j hj
        exact ⟨by simpa using a2, by simpa using a3⟩
      · exact walk_all hf cs h.2 j hj

end PR
