module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import S3N7.Tree

/-!
# The slack of a pattern as a function of the inner products

The generic program over the real numbers defines the functions of a certificate:

* `varR C a b w`: the variable of the pair class `(a, b)` at the inner product `w`;
* `sform C r β γ p q w`: the rooted form of the root class `r` for the classes `β`, `γ`;
* `penR C a b w`: the penalty of the pair class; `pot w = 1 / (2 - 2 w)`: the potential;
* `psi C a b c w`: the share of the pair class `(a, b)` for the class `c`; the share of the residual class is
  defined by the equation of the shares;
* `lam C a b c u v t`: the slack of the pattern `(a, b, c)`.

`slackA_eq`: the polynomial `H` of the checker is `2 * S * D * (lam - cst / 2 ^ 40)`, and `gramA_eq`: the constraint
is `- q0³ * G * D`. Hence the statement of the checker (`PatHolds`) gives the inequality of the pattern on its
domain (`SlackHolds`, `slackHolds_of`).
-/

@[expose] public section

namespace S3N7

open Finset

/-! ## The real numbers as an algebra -/

@[simp] theorem algR_add (a b : ℝ) : (algR ℝ).add a b = a + b := rfl

@[simp] theorem algR_sub (a b : ℝ) : (algR ℝ).sub a b = a - b := rfl

@[simp] theorem algR_mul (a b : ℝ) : (algR ℝ).mul a b = a * b := rfl

@[simp] theorem algR_nat (k : ℕ) : (algR ℝ).nat k = (k : ℝ) := rfl

theorem algR_int (z : ℤ) : (algR ℝ).int z = (z : ℝ) := by
  cases z with
  | ofNat k =>
    show ((k : ℕ) : ℝ) = ((Int.ofNat k : ℤ) : ℝ)
    simp
  | negSucc k =>
    show ((0 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = ((Int.negSucc k : ℤ) : ℝ)
    rw [Int.cast_negSucc]
    push_cast
    ring

theorem algR_imul (z : ℤ) (x : ℝ) : (algR ℝ).imul z x = (z : ℝ) * x := by
  cases z with
  | ofNat k =>
    show ((k : ℕ) : ℝ) * x = ((Int.ofNat k : ℤ) : ℝ) * x
    simp
  | negSucc k =>
    show ((0 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) * x = ((Int.negSucc k : ℤ) : ℝ) * x
    rw [Int.cast_negSucc]
    push_cast
    ring

/-! ## The constants of a certificate -/

theorem minN_comm (a b : ℕ) : minN a b = minN b a := by
  unfold minN
  split_ifs <;> omega

theorem maxN_comm (a b : ℕ) : maxN a b = maxN b a := by
  unfold maxN
  split_ifs <;> omega

theorem Cert.iv_comm (C : Cert) (a b : ℕ) : C.iv a b = C.iv b a := by
  unfold Cert.iv
  rw [minN_comm, maxN_comm]

theorem Cert.penc_comm (C : Cert) (a b : ℕ) : C.penc a b = C.penc b a := by
  unfold Cert.penc
  rw [minN_comm, maxN_comm]

theorem Cert.share_comm (C : Cert) (a b c : ℕ) : C.share a b c = C.share b a c := by
  unfold Cert.share
  rw [minN_comm, maxN_comm]

theorem Cert.resc_comm (C : Cert) (a b : ℕ) : C.resc a b = C.resc b a := by
  unfold Cert.resc
  rw [minN_comm, maxN_comm]

theorem Cert.mult_comm (C : Cert) (a b c : ℕ) : C.mult a b c = C.mult b a c := by
  show C.size c - (if c = a then 1 else 0) - (if c = b then 1 else 0)
    = C.size c - (if c = b then 1 else 0) - (if c = a then 1 else 0)
  omega

theorem Cert.rise_pos : ∀ d k : ℕ, 0 < Cert.rise d k
  | 0, _ => Nat.one_pos
  | d + 1, k => Nat.mul_pos (Nat.succ_pos k) (Cert.rise_pos d (k + 1))

theorem Cert.kf_pos (C : Cert) (hq0 : 1 ≤ C.q0) : 0 < C.kf :=
  Nat.mul_pos (Cert.rise_pos _ _) (Nat.pow_pos hq0)

theorem Cert.c3_pos (C : Cert) (hq0 : 1 ≤ C.q0) (hdq : 1 ≤ C.dq) : 0 < C.c3 :=
  Nat.mul_pos hdq (Nat.pow_pos hq0)

theorem Cert.c2_pos (C : Cert) (hq0 : 1 ≤ C.q0) : 0 < C.c2 :=
  Nat.mul_pos (C.kf_pos hq0) (Nat.pow_pos (by norm_num))

theorem Cert.c2_cast (C : Cert) : (C.c2 : ℝ) = (C.kf : ℝ) * 2 ^ 80 := by
  show ((C.kf * 2 ^ 80 : ℕ) : ℝ) = _
  push_cast
  ring

theorem Cert.c1_cast (C : Cert) : (C.c1 : ℝ) = (C.c2 : ℝ) * C.c3 * C.q0 := by
  show ((C.c2 * C.c3 * C.q0 : ℕ) : ℝ) = _
  push_cast
  ring

theorem Cert.c4_cast (C : Cert) : (C.c4 : ℝ) = (C.kf : ℝ) * 2 ^ 40 * C.c3 := by
  show ((C.kf * 2 ^ 40 * C.c3 : ℕ) : ℝ) = _
  push_cast
  ring

theorem Cert.fs_cast (C : Cert) : (C.fs : ℝ) = (C.kf : ℝ) * 2 ^ 40 * 60 * C.c3 := by
  show ((C.kf * 2 ^ 40 * 60 * C.c3 : ℕ) : ℝ) = _
  push_cast
  ring

/-! ## The functions of a certificate -/

/-- The potential. -/
noncomputable def pot (w : ℝ) : ℝ := 1 / (2 - 2 * w)

/-- The local coordinate of the inner product `w` in the interval of the pair class `(a, b)`. -/
noncomputable def loc (C : Cert) (a b : ℕ) (w : ℝ) : ℝ := (C.q0 * w - ((C.iv a b).1 : ℝ)) / ((C.iv a b).2 : ℝ)

/-- The variable of the pair class `(a, b)` at the inner product `w`. -/
noncomputable def varR (C : Cert) (a b : ℕ) (w : ℝ) : VarA ℝ := mkVar (algR ℝ) C a b (loc C a b w)

theorem varR_comm (C : Cert) (a b : ℕ) (w : ℝ) : varR C a b w = varR C b a w := by
  unfold varR loc mkVar
  rw [C.iv_comm a b]

theorem varR_P (C : Cert) (a b : ℕ) (w : ℝ) (hwid : 1 ≤ (C.iv a b).2) : (varR C a b w).P = C.q0 * w := by
  show (algR ℝ).add ((algR ℝ).int (C.iv a b).1) ((algR ℝ).mul ((algR ℝ).nat (C.iv a b).2) (loc C a b w)) = _
  rw [algR_int]
  simp only [algR_add, algR_mul, algR_nat]
  unfold loc
  have h : ((C.iv a b).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

theorem varR_d (C : Cert) (a b : ℕ) (w : ℝ) (hwid : 1 ≤ (C.iv a b).2) : (varR C a b w).d = C.q0 - C.q0 * w := by
  show (algR ℝ).sub ((algR ℝ).nat C.q0) (varR C a b w).P = _
  rw [varR_P C a b w hwid]
  rfl

/-- The rooted form of the root class `r` for the classes `β`, `γ` at the inner products `p`, `q` with the root
and `w` between the two points. -/
noncomputable def sform (C : Cert) (r β γ : ℕ) (p q w : ℝ) : ℝ :=
  rootedA (algR ℝ) C r β γ (varR C r β p) (varR C r γ q) (C.q0 * w) / C.c2

/-- The penalty of the pair class `(a, b)`. -/
noncomputable def penR (C : Cert) (a b : ℕ) (w : ℝ) : ℝ := penA (algR ℝ) C a b (C.q0 * w) / C.c3

/-- The free share of the pair class `(a, b)` for the class `c`. -/
noncomputable def freeR (C : Cert) (a b c : ℕ) (w : ℝ) : ℝ :=
  lincomb (algR ℝ) (C.share a b c) (tl (varR C a b w).T) / 2 ^ 40

/-- The share of the pair class `(a, b)` for the class `c`: the free share, or, for the residual class, the share
that the equation of the shares defines. -/
noncomputable def psi (C : Cert) (a b c : ℕ) (w : ℝ) : ℝ :=
  if c = C.resc a b then
    (pot w - penR C a b w - sform C a b b w w 1 - sform C b a a w w 1
      - ∑ c' ∈ range C.nc, (if c' = c then 0 else (C.mult a b c' : ℝ) * freeR C a b c' w)) / C.mult a b c
  else freeR C a b c w

/-- The slack of the pattern `(a, b, c)`. -/
noncomputable def lam (C : Cert) (a b c : ℕ) (u v t : ℝ) : ℝ :=
  psi C a b c u + psi C a c b v + psi C b c a t
    - 2 * (sform C a b c u v t + sform C b a c u t v + sform C c a b v t u)

/-- The scale of the polynomial `H`. -/
noncomputable def SS (C : Cert) : ℝ := (C.c2 : ℝ) * 60 * C.c3

theorem SS_pos (C : Cert) (hq0 : 1 ≤ C.q0) (hdq : 1 ≤ C.dq) : 0 < SS C := by
  unfold SS
  have h2 : (0 : ℝ) < C.c2 := by exact_mod_cast C.c2_pos hq0
  have h3 : (0 : ℝ) < C.c3 := by exact_mod_cast C.c3_pos hq0 hdq
  positivity

theorem othersGo_eq (C : Cert) (a b c0 : ℕ) (Tt : List ℝ) : ∀ n : ℕ,
    othersGo (algR ℝ) C a b c0 Tt n
      = ∑ c ∈ range n, (if c = c0 then 0 else (C.mult a b c : ℝ) * lincomb (algR ℝ) (C.share a b c) Tt)
  | 0 => by
    show ((0 : ℕ) : ℝ) = _
    simp
  | n + 1 => by
    rw [sum_range_succ, ← othersGo_eq C a b c0 Tt n]
    show (algR ℝ).add (if n = c0 then (algR ℝ).nat 0
        else (algR ℝ).mul ((algR ℝ).nat (C.mult a b n)) (lincomb (algR ℝ) (C.share a b n) Tt))
      (othersGo (algR ℝ) C a b c0 Tt n) = _
    by_cases h : n = c0
    · rw [if_pos h, if_pos h]
      simp only [algR_add, algR_nat]
      push_cast
      ring
    · rw [if_neg h, if_neg h]
      simp only [algR_add, algR_mul, algR_nat]
      ring

/-- **The share in the polynomial `H`.** -/
theorem shareA_eq (C : Cert) (hq0 : 1 ≤ C.q0) (hdq : 1 ≤ C.dq) (a b c : ℕ) (w : ℝ) (hw : w < 1) (Doth D : ℝ)
    (hD : D = (C.q0 - C.q0 * w) * Doth) (hwid : 1 ≤ (C.iv a b).2)
    (hm : c = C.resc a b → 1 ≤ C.mult a b c ∧ 60 / C.mult a b c * C.mult a b c = 60) :
    shareA (algR ℝ) C a b c (varR C a b w) Doth D = 2 * SS C * D * psi C a b c w := by
  have h2 : (C.c2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.c2_pos hq0).ne'
  have h3 : (C.c3 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.c3_pos hq0 hdq).ne'
  have hk : (C.kf : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.kf_pos hq0).ne'
  have hw2 : (2 : ℝ) - 2 * w ≠ 0 := by
    intro h
    linarith
  have hw1 : (1 : ℝ) - w ≠ 0 := by
    intro h
    linarith
  unfold shareA psi
  by_cases hc : c = C.resc a b
  · rw [if_pos hc, if_pos hc]
    obtain ⟨hm1, hm2⟩ := hm hc
    have hmr : (C.mult a b c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk60 : ((60 / C.mult a b c : ℕ) : ℝ) = 60 / (C.mult a b c : ℝ) := by
      rw [eq_div_iff hmr]
      exact_mod_cast hm2
    simp only [algR_add, algR_sub, algR_mul, algR_nat]
    rw [varR_P C a b w hwid, othersGo_eq, hk60]
    unfold penR sform freeR pot SS
    rw [← varR_comm C a b w, mul_one]
    have hsum : ∑ c' ∈ range C.nc, (if c' = c then (0 : ℝ)
          else (C.mult a b c' : ℝ) * (lincomb (algR ℝ) (C.share a b c') (tl (varR C a b w).T) / 2 ^ 40))
        = (∑ c' ∈ range C.nc, (if c' = c then (0 : ℝ)
          else (C.mult a b c' : ℝ) * lincomb (algR ℝ) (C.share a b c') (tl (varR C a b w).T))) / 2 ^ 40 := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun c' _ => ?_
      split_ifs <;> ring
    rw [hsum, C.c1_cast, C.c4_cast, C.c2_cast, hD]
    generalize penA (algR ℝ) C a b (↑C.q0 * w) = pe
    generalize rootedA (algR ℝ) C a b b (varR C a b w) (varR C a b w) ↑C.q0 = r1
    generalize rootedA (algR ℝ) C b a a (varR C a b w) (varR C a b w) ↑C.q0 = r2
    generalize (∑ c' ∈ range C.nc, (if c' = c then (0 : ℝ)
          else (C.mult a b c' : ℝ) * lincomb (algR ℝ) (C.share a b c') (tl (varR C a b w).T))) = sm
    field_simp
    ring
  · rw [if_neg hc, if_neg hc]
    simp only [algR_mul, algR_nat]
    unfold freeR SS
    rw [C.fs_cast, C.c2_cast]
    push_cast
    ring

/-- **The polynomial `H` of a pattern.** -/
theorem slackA_eq (C : Cert) (hq0 : 1 ≤ C.q0) (hdq : 1 ≤ C.dq) (a b c : ℕ) (u v t : ℝ) (hu : u < 1) (hv : v < 1)
    (ht : t < 1) (h1 : 1 ≤ (C.iv a b).2) (h2 : 1 ≤ (C.iv a c).2) (h3 : 1 ≤ (C.iv b c).2)
    (hm1 : c = C.resc a b → 1 ≤ C.mult a b c ∧ 60 / C.mult a b c * C.mult a b c = 60)
    (hm2 : b = C.resc a c → 1 ≤ C.mult a c b ∧ 60 / C.mult a c b * C.mult a c b = 60)
    (hm3 : a = C.resc b c → 1 ≤ C.mult b c a ∧ 60 / C.mult b c a * C.mult b c a = 60) :
    slackA (algR ℝ) C a b c (loc C a b u) (loc C a c v) (loc C b c t)
      = 2 * SS C * ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * v) * (C.q0 - C.q0 * t))
        * (lam C a b c u v t - (C.cstc a b c : ℝ) / 2 ^ 40) := by
  have key : slackA (algR ℝ) C a b c (loc C a b u) (loc C a c v) (loc C b c t)
      = shareA (algR ℝ) C a b c (varR C a b u) ((varR C a c v).d * (varR C b c t).d)
          ((varR C a b u).d * (varR C a c v).d * (varR C b c t).d)
        + shareA (algR ℝ) C a c b (varR C a c v) ((varR C a b u).d * (varR C b c t).d)
          ((varR C a b u).d * (varR C a c v).d * (varR C b c t).d)
        + shareA (algR ℝ) C b c a (varR C b c t) ((varR C a b u).d * (varR C a c v).d)
          ((varR C a b u).d * (varR C a c v).d * (varR C b c t).d)
        - ((240 * C.c3 : ℕ) : ℝ) * ((varR C a b u).d * (varR C a c v).d * (varR C b c t).d)
          * (rootedA (algR ℝ) C a b c (varR C a b u) (varR C a c v) (varR C b c t).P
            + rootedA (algR ℝ) C b a c (varR C a b u) (varR C b c t) (varR C a c v).P
            + rootedA (algR ℝ) C c a b (varR C a c v) (varR C b c t) (varR C a b u).P)
        - (algR ℝ).imul (C.cstc a b c)
          (((2 : ℕ) : ℝ) * ((varR C a b u).d * (varR C a c v).d * (varR C b c t).d) * (C.fs : ℝ)) := rfl
  have hc2 : (C.c2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.c2_pos hq0).ne'
  have e1 := shareA_eq C hq0 hdq a b c u hu ((C.q0 - C.q0 * v) * (C.q0 - C.q0 * t))
    ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * v) * (C.q0 - C.q0 * t)) (by ring) h1 hm1
  have e2 := shareA_eq C hq0 hdq a c b v hv ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * t))
    ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * v) * (C.q0 - C.q0 * t)) (by ring) h2 hm2
  have e3 := shareA_eq C hq0 hdq b c a t ht ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * v))
    ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * v) * (C.q0 - C.q0 * t)) (by ring) h3 hm3
  have r1 : rootedA (algR ℝ) C a b c (varR C a b u) (varR C a c v) (C.q0 * t) = C.c2 * sform C a b c u v t := by
    unfold sform
    field_simp
  have r2 : rootedA (algR ℝ) C b a c (varR C a b u) (varR C b c t) (C.q0 * v) = C.c2 * sform C b a c u t v := by
    unfold sform
    rw [← varR_comm C a b u]
    field_simp
  have r3 : rootedA (algR ℝ) C c a b (varR C a c v) (varR C b c t) (C.q0 * u) = C.c2 * sform C c a b v t u := by
    unfold sform
    rw [← varR_comm C a c v, ← varR_comm C b c t]
    field_simp
  rw [key, varR_d C a b u h1, varR_d C a c v h2, varR_d C b c t h3, varR_P C a b u h1, varR_P C a c v h2,
    varR_P C b c t h3, e1, e2, e3, r1, r2, r3, algR_imul]
  unfold lam SS
  rw [C.fs_cast, C.c2_cast]
  push_cast
  ring

/-- **The constraint of a pattern.** -/
theorem gramA_eq (C : Cert) (a b c : ℕ) (u v t : ℝ) (h1 : 1 ≤ (C.iv a b).2) (h2 : 1 ≤ (C.iv a c).2)
    (h3 : 1 ≤ (C.iv b c).2) :
    gramA (algR ℝ) C a b c (loc C a b u) (loc C a c v) (loc C b c t)
      = -((C.q0 : ℝ) ^ 3 * (1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2))
        * ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * v) * (C.q0 - C.q0 * t)) := by
  have key : gramA (algR ℝ) C a b c (loc C a b u) (loc C a c v) (loc C b c t)
      = ((C.q0 : ℝ) * ((varR C a b u).P * (varR C a b u).P + (varR C a c v).P * (varR C a c v).P
            + (varR C b c t).P * (varR C b c t).P)
          - (((C.q0 ^ 3 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * ((varR C a b u).P * (varR C a c v).P * (varR C b c t).P)))
        * ((varR C a b u).d * (varR C a c v).d * (varR C b c t).d) := rfl
  rw [key, varR_d C a b u h1, varR_d C a c v h2, varR_d C b c t h3, varR_P C a b u h1, varR_P C a c v h2,
    varR_P C b c t h3]
  push_cast
  ring

/-! ## The inequality of a pattern -/

/-- The inner product `w` lies in the interval of the pair class `(a, b)`. -/
def InIv (C : Cert) (a b : ℕ) (w : ℝ) : Prop :=
  ((C.iv a b).1 : ℝ) ≤ C.q0 * w ∧ (C.q0 : ℝ) * w ≤ ((C.iv a b).1 : ℝ) + ((C.iv a b).2 : ℝ)

/-- **The inequality of a pattern**: the slack is at least the constant of the pattern, at the triples of inner
products in the intervals of the pair classes whose Gram determinant is nonnegative. -/
def SlackHolds (C : Cert) (a b c : ℕ) : Prop :=
  ∀ u v t : ℝ, InIv C a b u → InIv C a c v → InIv C b c t → 0 ≤ 1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2 →
    (C.cstc a b c : ℝ) / 2 ^ 40 ≤ lam C a b c u v t

theorem pairOk_eq (C : Cert) (a b : ℕ) (h : pairOk C a b = true) :
    1 ≤ (C.iv a b).2 ∧ (C.iv a b).1 + ((C.iv a b).2 : ℤ) < (C.q0 : ℤ) ∧ C.resc a b < C.nc ∧
      1 ≤ C.mult a b (C.resc a b) ∧ 60 / C.mult a b (C.resc a b) * C.mult a b (C.resc a b) = 60 := by
  unfold pairOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [Nat.ble_eq] at h1 h4
  simp only [Nat.blt_eq] at h3
  have h2' := of_decide_eq_true h2
  exact ⟨h1, h2', h3, h4, Nat.eq_of_beq_eq_true h5⟩

theorem InIv.lt_one {C : Cert} {a b : ℕ} {w : ℝ} (h : InIv C a b w) (hq0 : 1 ≤ C.q0)
    (hl : (C.iv a b).1 + ((C.iv a b).2 : ℤ) < (C.q0 : ℤ)) : w < 1 := by
  have hq : (0 : ℝ) < C.q0 := by exact_mod_cast hq0
  have h1 : (((C.iv a b).1 + ((C.iv a b).2 : ℤ) : ℤ) : ℝ) < ((C.q0 : ℤ) : ℝ) := by exact_mod_cast hl
  push_cast at h1
  have h2 : (C.q0 : ℝ) * w < C.q0 * 1 := by linarith [h.2]
  exact lt_of_mul_lt_mul_left h2 hq.le

theorem InIv.loc {C : Cert} {a b : ℕ} {w : ℝ} (h : InIv C a b w) (hwid : 1 ≤ (C.iv a b).2) :
    0 ≤ loc C a b w ∧ loc C a b w ≤ 1 := by
  have hp : (0 : ℝ) < ((C.iv a b).2 : ℝ) := by exact_mod_cast hwid
  unfold S3N7.loc
  constructor
  · exact div_nonneg (by linarith [h.1]) hp.le
  · rw [div_le_one hp]
    linarith [h.2]

/-- **From the statement of the checker to the inequality of the pattern.** -/
theorem slackHolds_of (C : Cert) (hq0 : 1 ≤ C.q0) (hdq : 1 ≤ C.dq) (a b c : ℕ) (p1 : pairOk C a b = true)
    (p2 : pairOk C a c = true) (p3 : pairOk C b c = true) (h : PatHolds C a b c) : SlackHolds C a b c := by
  intro u v t hu hv ht hG
  obtain ⟨w1, l1, -, m1, n1⟩ := pairOk_eq C a b p1
  obtain ⟨w2, l2, -, m2, n2⟩ := pairOk_eq C a c p2
  obtain ⟨w3, l3, -, m3, n3⟩ := pairOk_eq C b c p3
  have hu1 := hu.lt_one hq0 l1
  have hv1 := hv.lt_one hq0 l2
  have ht1 := ht.lt_one hq0 l3
  have hq : (0 : ℝ) < C.q0 := by exact_mod_cast hq0
  have hD : 0 < (C.q0 - C.q0 * u) * (C.q0 - C.q0 * v) * (C.q0 - C.q0 * t) := by
    have a1 : (0 : ℝ) < C.q0 - C.q0 * u := by nlinarith
    have a2 : (0 : ℝ) < C.q0 - C.q0 * v := by nlinarith
    have a3 : (0 : ℝ) < C.q0 - C.q0 * t := by nlinarith
    positivity
  have key := h (loc C a b u) (loc C a c v) (loc C b c t) (hu.loc w1).1 (hu.loc w1).2 (hv.loc w2).1 (hv.loc w2).2
    (ht.loc w3).1 (ht.loc w3).2 (by
      rw [gramA_eq C a b c u v t w1 w2 w3]
      have : 0 ≤ (C.q0 : ℝ) ^ 3 * (1 + 2 * u * v * t - u ^ 2 - v ^ 2 - t ^ 2) := mul_nonneg (by positivity) hG
      nlinarith)
  rw [slackA_eq C hq0 hdq a b c u v t hu1 hv1 ht1 w1 w2 w3
    (fun hc => by subst hc; exact ⟨m1, n1⟩) (fun hc => by subst hc; exact ⟨m2, n2⟩)
    (fun hc => by subst hc; exact ⟨m3, n3⟩)] at key
  have hS := SS_pos C hq0 hdq
  have hpos : 0 < 2 * SS C * ((C.q0 - C.q0 * u) * (C.q0 - C.q0 * v) * (C.q0 - C.q0 * t)) := by positivity
  have := (mul_nonneg_iff_of_pos_left hpos).mp key
  linarith

/-- info: 'S3N7.slackHolds_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slackHolds_of

end S3N7
