module

public import S3N7.Cell
public import S3N7.Basic

/-!
# The seven cells and the statements of their certificates

A cell (`Spec`) consists of the classes of the labels `0, …, 6` and of an interval for the inner products of
every pair class. A labelled configuration lies in the cell (`InSpec`) if the inner product of every two points
lies in the interval of their classes. The cells of the proof are `specA`, `specB1`, `specB2`, `specC1`, `specC2`,
`specC3`, `specD` (Section 6 of the computer-assisted proof): a pair with an inner product of at most `-17 / 20`
is *near*; the classes are the near pairs and the remaining points.

* `Excl S`: every configuration of the cell has an energy above `19 / 2`. `excl_of_cert` derives it from the
  bound of a certificate (`CellBound`) whose intervals are those of the cell, which has no penalty, and whose
  constants add up to more than `19 / 2`; these comparisons are decided by the kernel (`fitsExcl`).
* `CoreBound`: in the cell `specC1` the penalty `bracket` is at most `50 * (energy - 19 / 2) + 1 / 600`.
  `core_of_cert` derives it from the certificate with penalties (`fitsCore`).
-/

@[expose] public section

namespace S3N7

open Finset

/-- A cell: the denominator of the ends of the intervals, the classes of the labels, and for the pair class
`(a, b)`, `a ≤ b`, the pair `(lo, wid)` of the interval `[lo / q0, (lo + wid) / q0]`. -/
structure Spec where
  q0 : ℕ
  cls : List ℕ
  ivs : List (List (ℤ × ℕ))

/-- The interval of a pair class. -/
def Spec.iv (S : Spec) (a b : ℕ) : ℤ × ℕ := nthD (0, 1) (nthD [] S.ivs (minN a b)) (maxN a b)

/-- The labelled configuration `x` lies in the cell. -/
def InSpec (S : Spec) (x : Fin 7 → E4) : Prop :=
  ∀ i j : Fin 7, i ≠ j →
    ((S.iv (clOf S.cls i) (clOf S.cls j)).1 : ℝ) ≤ S.q0 * inner ℝ (x i) (x j) ∧
      (S.q0 : ℝ) * inner ℝ (x i) (x j)
        ≤ ((S.iv (clOf S.cls i) (clOf S.cls j)).1 : ℝ) + ((S.iv (clOf S.cls i) (clOf S.cls j)).2 : ℝ)

/-- Cell a: no inner product below `-19 / 20`. -/
def specA : Spec := ⟨100, [0, 0, 0, 0, 0, 0, 0], [[(-95, 132)]]⟩

/-- Cell b₁: one near pair, with an inner product of at most `-99 / 100`. -/
def specB1 : Spec := ⟨500, [0, 0, 1, 1, 1, 1, 1], [[(-500, 5), (-249, 434)], [(0, 1), (-425, 610)]]⟩

/-- Cell b₂: one near pair, with an inner product in `[-99 / 100, -19 / 20]`. -/
def specB2 : Spec := ⟨500, [0, 0, 1, 1, 1, 1, 1], [[(-495, 20), (-321, 506)], [(0, 1), (-425, 610)]]⟩

/-- Cell c₁: two near pairs, both with an inner product of at most `-99 / 100`. -/
def specC1 : Spec :=
  ⟨500, [0, 0, 1, 1, 2, 2, 2],
    [[(-500, 5), (-249, 434), (-249, 434)], [(0, 1), (-500, 5), (-249, 434)], [(0, 1), (0, 1), (-425, 610)]]⟩

/-- Cell c₂: two near pairs, the first one at most `-99 / 100`, the second one in `[-99 / 100, -17 / 20]`. -/
def specC2 : Spec :=
  ⟨500, [0, 0, 1, 1, 2, 2, 2],
    [[(-500, 5), (-249, 434), (-249, 434)], [(0, 1), (-495, 70), (-402, 587)], [(0, 1), (0, 1), (-425, 610)]]⟩

/-- Cell c₃: two near pairs, the smaller inner product in `[-99 / 100, -19 / 20]`. -/
def specC3 : Spec :=
  ⟨500, [0, 0, 1, 1, 2, 2, 2],
    [[(-495, 20), (-321, 506), (-321, 506)], [(0, 1), (-495, 70), (-402, 587)], [(0, 1), (0, 1), (-425, 610)]]⟩

/-- Cell d: three near pairs. -/
def specD : Spec :=
  ⟨500, [0, 0, 1, 1, 2, 2, 3],
    [[(-500, 75), (-402, 587), (-402, 587), (-402, 587)], [(0, 1), (-500, 75), (-402, 587), (-402, 587)],
      [(0, 1), (0, 1), (-500, 75), (-402, 587)], [(0, 1), (0, 1), (0, 1), (0, 1)]]⟩

/-- Every configuration of the cell has an energy above `19 / 2`. -/
def Excl (S : Spec) : Prop := ∀ x : Fin 7 → E4, (∀ i, ‖x i‖ = 1) → InSpec S x → 19 / 2 < energyE x

/-! ## The potential and the energy -/

theorem pot_inner {x y : E4} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : pot (inner ℝ x y) = 1 / ‖x - y‖ ^ 2 := by
  unfold pot
  rw [norm_sub_sq_real, hx, hy]
  congr 1
  ring

theorem energyE_eq_pot (x : Fin 7 → E4) (hx : ∀ i, ‖x i‖ = 1) :
    energyE x = ∑ i, ∑ j ∈ univ.filter (fun j => i < j), pot (inner ℝ (x i) (x j)) := by
  unfold energyE
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pot_inner (hx i) (hx j)]

/-! ## Certificates without a penalty -/

/-- The comparisons between a certificate and a cell: the same intervals and classes, no penalty, and the sum
of the constants of the certificate exceeds `19 / 2`. -/
def fitsExcl (C : Cert) (cls : List ℕ) (S : Spec) : Bool :=
  decide (C.q0 = S.q0) && decide (cls = S.cls) && decide (C.ivs = S.ivs) && decide (C.pen = []) &&
    decide (19 * 6 * 2 ^ 40 < 2 * tripZ C cls 7)

theorem inIv_of_inSpec (C : Cert) (cls : List ℕ) (S : Spec) (hq : C.q0 = S.q0) (hc : cls = S.cls)
    (hi : C.ivs = S.ivs) (x : Fin 7 → E4) (h : InSpec S x) (i j : Fin 7) (hij : i ≠ j) :
    InIv C (clOf cls i) (clOf cls j) (inner ℝ (x i) (x j)) := by
  have e : ∀ a b, C.iv a b = S.iv a b := by
    intro a b
    unfold Cert.iv Spec.iv
    rw [hi]
  unfold InIv
  rw [e, hq, hc]
  exact h i j hij

theorem penR_zero (C : Cert) (hp : C.pen = []) (a b : ℕ) (w : ℝ) : penR C a b w = 0 := by
  have e : C.penc a b = [] := by
    unfold Cert.penc
    rw [hp]
    rfl
  unfold penR penA
  rw [e]
  show ((0 : ℕ) : ℝ) / _ = 0
  simp

/-- **A certificate without a penalty excludes its cell.** -/
theorem excl_of_cert (C : Cert) (cls : List ℕ) (S : Spec) (hb : CellBound C cls) (hf : fitsExcl C cls S = true) :
    Excl S := by
  unfold fitsExcl at hf
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hf
  have hq := of_decide_eq_true h1
  have hc := of_decide_eq_true h2
  have hi := of_decide_eq_true h3
  have hp := of_decide_eq_true h4
  have hn := of_decide_eq_true h5
  intro x hx hin
  have key := hb x hx (inIv_of_inSpec C cls S hq hc hi x hin)
  have e : ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      (pot (inner ℝ (x i) (x j)) - penR C (clOf cls i) (clOf cls j) (inner ℝ (x i) (x j))) = energyE x := by
    rw [energyE_eq_pot x hx]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [penR_zero C hp, sub_zero]
  rw [e] at key
  have hn' : ((19 * 6 * 2 ^ 40 : ℤ) : ℝ) < ((2 * tripZ C cls 7 : ℤ) : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have h40 : (0 : ℝ) < 2 ^ 40 := by positivity
  rw [div_le_iff₀ h40] at key
  nlinarith

/-! ## The certificate with penalties -/

/-- The penalty of a pair of points with the classes `a`, `b` of the cell `specC1` at the inner product `w`,
times `50`. -/
noncomputable def penC1 (a b : ℕ) (w : ℝ) : ℝ :=
  if a = b then (if a = 2 then (w + 1 / 2) ^ 2 else 1 + w) else w ^ 2

/-- The sum of the penalties of a labelled configuration of the cell `specC1`, times `50`: `1 + t` for the two
near pairs, `t²` for the pairs of points of two different classes, `(t + 1 / 2)²` for the pairs of the three
remaining points. -/
noncomputable def bracket (x : Fin 7 → E4) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j), penC1 (clOf specC1.cls i) (clOf specC1.cls j) (inner ℝ (x i) (x j))

/-- The statement of the certificate with penalties. -/
def CoreBound : Prop :=
  ∀ x : Fin 7 → E4, (∀ i, ‖x i‖ = 1) → InSpec specC1 x → bracket x ≤ 50 * (energyE x - 19 / 2) + 1 / 600

/-- The comparisons between the certificate with penalties and the cell `specC1`. -/
def fitsCore (C : Cert) (cls : List ℕ) : Bool :=
  decide (C.q0 = 500) && decide (cls = specC1.cls) && decide (C.ivs = specC1.ivs) && decide (C.dq = 200) &&
    decide (C.dp = 2) &&
    decide (C.pen = [[[4, 4], [0, 0, 4], [0, 0, 4]], [[], [4, 4], [0, 0, 4]], [[], [], [1, 4, 4]]]) &&
    decide (30000 * (19 * 6 * 2 ^ 40 - 2 * tripZ C cls 7) ≤ 12 * 2 ^ 40)

theorem penR_core (C : Cert) (hq : C.q0 = 500) (hdq : C.dq = 200) (hdp : C.dp = 2)
    (hp : C.pen = [[[4, 4], [0, 0, 4], [0, 0, 4]], [[], [4, 4], [0, 0, 4]], [[], [], [1, 4, 4]]]) (a b : ℕ)
    (ha : a < 3) (hb : b < 3) (w : ℝ) : penR C a b w = penC1 a b w / 50 := by
  have hc3 : (C.c3 : ℝ) = 50000000 := by
    show ((C.dq * C.q0 ^ C.dp : ℕ) : ℝ) = _
    rw [hdq, hq, hdp]
    norm_num
  have lin : ∀ a b, C.penc a b = [4, 4] → penR C a b w = (1 + w) / 50 := by
    intro a b h
    unfold penR penA
    rw [h, hc3, hq, hdp]
    simp only [penGo, algR_add, algR_mul, algR_nat, algR_int]
    norm_num
    ring
  have sq : ∀ a b, C.penc a b = [0, 0, 4] → penR C a b w = w ^ 2 / 50 := by
    intro a b h
    unfold penR penA
    rw [h, hc3, hq, hdp]
    simp only [penGo, algR_add, algR_mul, algR_nat, algR_int]
    norm_num
    ring
  have rest : ∀ a b, C.penc a b = [1, 4, 4] → penR C a b w = (w + 1 / 2) ^ 2 / 50 := by
    intro a b h
    unfold penR penA
    rw [h, hc3, hq, hdp]
    simp only [penGo, algR_add, algR_mul, algR_nat, algR_int]
    norm_num
    ring
  have e : ∀ a b, C.penc a b
      = nthD [] (nthD [] [[[4, 4], [0, 0, 4], [0, 0, 4]], [[], [4, 4], [0, 0, 4]], [[], [], [1, 4, 4]]] (minN a b))
        (maxN a b) := by
    intro a b
    unfold Cert.penc
    rw [hp]
  interval_cases a <;> interval_cases b
  · rw [lin 0 0 (by rw [e]; rfl)]
    simp [penC1]
  · rw [sq 0 1 (by rw [e]; rfl)]
    simp [penC1]
  · rw [sq 0 2 (by rw [e]; rfl)]
    simp [penC1]
  · rw [sq 1 0 (by rw [e]; rfl)]
    simp [penC1]
  · rw [lin 1 1 (by rw [e]; rfl)]
    simp [penC1]
  · rw [sq 1 2 (by rw [e]; rfl)]
    simp [penC1]
  · rw [sq 2 0 (by rw [e]; rfl)]
    simp [penC1]
  · rw [sq 2 1 (by rw [e]; rfl)]
    simp [penC1]
  · rw [rest 2 2 (by rw [e]; rfl)]
    simp [penC1]

/-- **The certificate with penalties bounds the penalty in its cell.** -/
theorem core_of_cert (C : Cert) (cls : List ℕ) (hb : CellBound C cls) (hf : fitsCore C cls = true) :
    CoreBound := by
  unfold fitsCore at hf
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hf
  have hq := of_decide_eq_true h1
  have hc := of_decide_eq_true h2
  have hi := of_decide_eq_true h3
  have hdq := of_decide_eq_true h4
  have hdp := of_decide_eq_true h5
  have hp := of_decide_eq_true h6
  have hn := of_decide_eq_true h7
  intro x hx hin
  have key := hb x hx (inIv_of_inSpec C cls specC1 hq hc hi x hin)
  have hcl : ∀ i : Fin 7, clOf cls i < 3 := by
    rw [hc]
    decide
  have e : ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      (pot (inner ℝ (x i) (x j)) - penR C (clOf cls i) (clOf cls j) (inner ℝ (x i) (x j)))
        = energyE x - bracket x / 50 := by
    rw [energyE_eq_pot x hx]
    unfold bracket
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [penR_core C hq hdq hdp hp _ _ (hcl i) (hcl j), hc]
  rw [e] at key
  have hn' : ((30000 * (19 * 6 * 2 ^ 40 - 2 * tripZ C cls 7) : ℤ) : ℝ) ≤ ((12 * 2 ^ 40 : ℤ) : ℝ) := by
    exact_mod_cast hn
  push_cast at hn'
  have h40 : (0 : ℝ) < 2 ^ 40 := by positivity
  rw [div_le_iff₀ h40] at key
  nlinarith

/-- info: 'S3N7.excl_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms excl_of_cert

/-- info: 'S3N7.core_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms core_of_cert

end S3N7
