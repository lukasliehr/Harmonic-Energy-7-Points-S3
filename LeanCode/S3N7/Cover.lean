module

public import Mathlib.Analysis.Real.Sqrt
public import S3N7.Spec

/-!
# The cover of the separated configurations by the seven cells

Let `z` be a labelled configuration of seven unit vectors whose inner products are below `37 / 100`
(`S3N7.Separated`). A pair with an inner product of at most `-17 / 20` is *near*.

* `inner_ge_cap` (the cap bound): if `⟪p, q⟫ ≤ -c` and `⟪q, y⟫ ≤ T` for unit vectors and `0 ≤ T ≤ c`, then
  `⟪p, y⟫ ≥ -(c T + √(1 - c²) √(1 - T²))`. `capZ_le` is the bound with rational ends for `T = 37 / 100` and
  `c = 99 / 100`, `19 / 20`, `17 / 20`: the ends `-249 / 500`, `-321 / 500`, `-201 / 250`.
* `IsChain`, `exists_chain`: a labelling in which the pair of the positions `0, 1` has the smallest inner product
  of all pairs, the pair `2, 3` the smallest one among the positions from `2` on, and the pair `4, 5` the smallest
  one among the positions `4, 5, 6`.
* `chain_bounds`: the intervals that such a labelling provides for all inner products, when the first `p` pairs
  of the chain have inner products in given intervals below `-17 / 20` and the next pair has a given lower bound;
  `inSpec_of_chain`: the configuration lies in every cell whose intervals contain these ones, a comparison of
  integers that the kernel decides.
* `cover`: **a chain labelling of a separated configuration lies in one of the seven cells.**
-/

@[expose] public section

namespace S3N7

open Finset

/-! ## The cap bound -/

/-- The algebraic core of the bound: if `r U - m W ≤ T` for `r ^ 2 + m ^ 2 = 1`, `U ^ 2 + W ^ 2 = 1` and
`m ≤ m₀`, then `U ≤ r₀ T + m₀ √(1 - T ^ 2)`. -/
theorem cap_core {r m U W T r₀ m₀ : ℝ} (hm : 0 ≤ m) (hmm : m ≤ m₀) (hr : 0 < r) (hrm : r ^ 2 + m ^ 2 = 1)
    (hr₀ : 0 ≤ r₀) (hrm₀ : r₀ ^ 2 + m₀ ^ 2 = 1) (hT : 0 ≤ T) (hmT : m₀ ^ 2 + T ^ 2 ≤ 1) (hW : 0 ≤ W)
    (hUW : U ^ 2 + W ^ 2 = 1) (h : r * U - m * W ≤ T) : U ≤ r₀ * T + m₀ * √(1 - T ^ 2) := by
  have hm₀ : 0 ≤ m₀ := le_trans hm hmm
  have hS0 : 0 ≤ √(1 - T ^ 2) := Real.sqrt_nonneg _
  have hS2 : √(1 - T ^ 2) ^ 2 = 1 - T ^ 2 := Real.sq_sqrt (by nlinarith)
  set S := √(1 - T ^ 2) with hS
  set U₁ := r₀ * T + m₀ * S with hU₁
  set V₁ := r₀ * S - m₀ * T with hV₁
  have hV0 : 0 ≤ V₁ := by
    have h1 : (m₀ * T) ^ 2 ≤ (r₀ * S) ^ 2 := by
      have : (r₀ * S) ^ 2 - (m₀ * T) ^ 2 = 1 - m₀ ^ 2 - T ^ 2 := by
        rw [mul_pow, mul_pow, hS2]
        have : r₀ ^ 2 = 1 - m₀ ^ 2 := by linarith
        rw [this]
        ring
      linarith
    have h2 := sq_le_sq.1 h1
    rw [abs_of_nonneg (mul_nonneg hm₀ hT), abs_of_nonneg (mul_nonneg hr₀ hS0)] at h2
    rw [hV₁]
    linarith
  have hU0 : 0 ≤ U₁ := add_nonneg (mul_nonneg hr₀ hT) (mul_nonneg hm₀ hS0)
  have hUV : U₁ ^ 2 + V₁ ^ 2 = 1 := by
    have : U₁ ^ 2 + V₁ ^ 2 = (r₀ ^ 2 + m₀ ^ 2) * (T ^ 2 + S ^ 2) := by
      rw [hU₁, hV₁]
      ring
    rw [this, hrm₀, hS2]
    ring
  have hT' : r₀ * U₁ - m₀ * V₁ = T := by
    have : r₀ * U₁ - m₀ * V₁ = (r₀ ^ 2 + m₀ ^ 2) * T := by
      rw [hU₁, hV₁]
      ring
    rw [this, hrm₀, one_mul]
  have hrr : r₀ ≤ r := by
    have h1 : r₀ ^ 2 ≤ r ^ 2 := by nlinarith
    have h2 := sq_le_sq.1 h1
    rwa [abs_of_nonneg hr₀, abs_of_nonneg (le_of_lt hr)] at h2
  by_contra hcon
  rw [not_le] at hcon
  have hWV : W < V₁ := by
    have h1 : W ^ 2 < V₁ ^ 2 := by nlinarith
    have h2 := sq_lt_sq.1 h1
    rwa [abs_of_nonneg hW, abs_of_nonneg hV0] at h2
  have h1 : r * U₁ < r * U := mul_lt_mul_of_pos_left hcon hr
  have h2 : m * W ≤ m * V₁ := mul_le_mul_of_nonneg_left (le_of_lt hWV) hm
  have h3 : r₀ * U₁ ≤ r * U₁ := mul_le_mul_of_nonneg_right hrr hU0
  have h4 : m * V₁ ≤ m₀ * V₁ := mul_le_mul_of_nonneg_right hmm hV0
  linarith

/-- The cap bound in the plane. -/
theorem cap2d {A b c T : ℝ} (hc0 : 0 < c) (hcA : c ≤ A) (hA1 : A ≤ 1) (hb : b ≤ T) (hb1 : -1 ≤ b) (hT0 : 0 ≤ T)
    (hTc : T ≤ c) :
    A * b + √(1 - A ^ 2) * √(1 - b ^ 2) ≤ c * T + √(1 - c ^ 2) * √(1 - T ^ 2) := by
  have hA0 : 0 < A := lt_of_lt_of_le hc0 hcA
  have hc1 : c ≤ 1 := le_trans hcA hA1
  have hA2 : A ^ 2 ≤ 1 := by nlinarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hcA2 : c ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (le_of_lt hc0) hcA 2
  obtain ⟨Sa, hSa⟩ : ∃ s : ℝ, s = √(1 - A ^ 2) := ⟨_, rfl⟩
  obtain ⟨Sb, hSb⟩ : ∃ s : ℝ, s = √(1 - b ^ 2) := ⟨_, rfl⟩
  obtain ⟨Sc, hSc⟩ : ∃ s : ℝ, s = √(1 - c ^ 2) := ⟨_, rfl⟩
  have hSac : Sa ≤ Sc := by
    rw [hSa, hSc]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [← hSa, ← hSb, ← hSc]
  have hSa0 : 0 ≤ Sa := by
    rw [hSa]
    exact Real.sqrt_nonneg _
  have hSb0 : 0 ≤ Sb := by
    rw [hSb]
    exact Real.sqrt_nonneg _
  have hSc0 : 0 ≤ Sc := le_trans hSa0 hSac
  have hSa2 : Sa ^ 2 = 1 - A ^ 2 := by
    rw [hSa]
    exact Real.sq_sqrt (by linarith)
  have hSb2 : Sb ^ 2 = 1 - b ^ 2 := by
    rw [hSb]
    exact Real.sq_sqrt (by linarith)
  have hSc2 : Sc ^ 2 = 1 - c ^ 2 := by
    rw [hSc]
    exact Real.sq_sqrt (by linarith)
  have hL0 : 0 ≤ c * T + Sc * √(1 - T ^ 2) :=
    add_nonneg (mul_nonneg (le_of_lt hc0) hT0) (mul_nonneg hSc0 (Real.sqrt_nonneg _))
  by_cases hU : 0 ≤ A * b + Sa * Sb
  · have hW : 0 ≤ A * Sb - Sa * b := by
      by_cases hb0 : b ≤ 0
      · have h1 := mul_nonneg (le_of_lt hA0) hSb0
        have h2 := mul_nonneg hSa0 (neg_nonneg.2 hb0)
        linarith
      · rw [not_le] at hb0
        have hbA : b ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (le_of_lt hb0) (by linarith) 2
        have h1 : (Sa * b) ^ 2 ≤ (A * Sb) ^ 2 := by
          rw [mul_pow, mul_pow, hSa2, hSb2]
          linarith
        have h2 := sq_le_sq.1 h1
        rw [abs_of_nonneg (mul_nonneg hSa0 (le_of_lt hb0)), abs_of_nonneg (mul_nonneg (le_of_lt hA0) hSb0)] at h2
        linarith
    have hTc2 : T ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hT0 hTc 2
    refine cap_core (r := A) (m := Sa) (U := A * b + Sa * Sb) (W := A * Sb - Sa * b) (T := T) (r₀ := c) (m₀ := Sc)
      hSa0 hSac hA0 (by rw [hSa2]; ring) (le_of_lt hc0) (by rw [hSc2]; ring) hT0 (by rw [hSc2]; linarith) hW
      ?_ ?_
    · have e : (A * b + Sa * Sb) ^ 2 + (A * Sb - Sa * b) ^ 2 = (A ^ 2 + Sa ^ 2) * (b ^ 2 + Sb ^ 2) := by ring
      rw [e, hSa2, hSb2]
      ring
    · have e : A * (A * b + Sa * Sb) - Sa * (A * Sb - Sa * b) = (A ^ 2 + Sa ^ 2) * b := by ring
      rw [e, hSa2]
      linarith
  · rw [not_le] at hU
    linarith

/-- **The cap bound**: if `⟪p, q⟫ ≤ -c` and `⟪q, y⟫ ≤ T` for unit vectors and `0 ≤ T ≤ c`, then
`⟪p, y⟫ ≥ -(c T + √(1 - c²) √(1 - T²))`. -/
theorem inner_ge_cap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p q y : V} (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hy : ‖y‖ = 1) {c T : ℝ} (hc0 : 0 < c) (hT0 : 0 ≤ T) (hTc : T ≤ c)
    (hpq : inner ℝ p q ≤ -c) (hqy : inner ℝ q y ≤ T) :
    -(c * T + √(1 - c ^ 2) * √(1 - T ^ 2)) ≤ inner ℝ p y := by
  have ha1 : |inner ℝ p q| ≤ 1 := by
    have := abs_real_inner_le_norm p q
    rwa [hp, hq, mul_one] at this
  have hb1 : |inner ℝ q y| ≤ 1 := by
    have := abs_real_inner_le_norm q y
    rwa [hq, hy, mul_one] at this
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = inner ℝ p q := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = inner ℝ q y := ⟨_, rfl⟩
  rw [← ha] at ha1 hpq
  rw [← hb] at hb1 hqy
  have hqq : inner ℝ q q = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have h1 : inner ℝ (p - a • q) (y - b • q) = inner ℝ p y - a * b := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, hqq, ← ha, ← hb]
    ring
  have h2 : ‖p - a • q‖ ^ 2 = 1 - a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, hqq, real_inner_self_eq_norm_sq, hp,
      real_inner_comm p q, ← ha]
    ring
  have h3 : ‖y - b • q‖ ^ 2 = 1 - b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, hqq, real_inner_self_eq_norm_sq, hy,
      real_inner_comm q y, ← hb]
    ring
  have h4 := abs_real_inner_le_norm (p - a • q) (y - b • q)
  have h5 : ‖p - a • q‖ = √(1 - a ^ 2) := by rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  have h6 : ‖y - b • q‖ = √(1 - b ^ 2) := by rw [← h3, Real.sqrt_sq (norm_nonneg _)]
  rw [h1, h5, h6] at h4
  have h7 := (abs_le.1 h4).1
  have h8 := cap2d (A := -a) (b := b) hc0 (by linarith) (by linarith [(abs_le.1 ha1).1]) hqy (abs_le.1 hb1).1 hT0
    hTc
  rw [neg_sq] at h8
  linarith

/-- The cap bound with a rational bound `r` for the root: `√(1 - c²) √(1 - T²) ≤ r` for `T = 37 / 100`. -/
theorem cap_rat {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p q y : V} (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hy : ‖y‖ = 1) {c r : ℝ} (hc0 : 0 < c) (hTc : 37 / 100 ≤ c) (hr : 0 ≤ r)
    (hcr : (1 - c ^ 2) * (1 - (37 / 100) ^ 2) ≤ r ^ 2) (hpq : inner ℝ p q ≤ -c)
    (hqy : inner ℝ q y ≤ 37 / 100) : -(c * (37 / 100) + r) ≤ inner ℝ p y := by
  have h := inner_ge_cap hp hq hy hc0 (by norm_num) hTc hpq hqy
  have h1 : √(1 - c ^ 2) * √(1 - (37 / 100 : ℝ) ^ 2) ≤ r := by
    rw [← Real.sqrt_mul' _ (by norm_num : (0 : ℝ) ≤ 1 - (37 / 100) ^ 2)]
    calc √((1 - c ^ 2) * (1 - (37 / 100) ^ 2)) ≤ √(r ^ 2) := Real.sqrt_le_sqrt hcr
      _ = r := Real.sqrt_sq hr
  linarith

/-- The lower end, in units of `1 / 500`, for the inner product of a point of a pair with a third point, when
the inner product of the pair is at most `h / 500`: the cap bound for `-99 / 100`, `-19 / 20` and `-17 / 20`. -/
def capZ (h : ℤ) : ℤ :=
  if h ≤ -495 then -249 else if h ≤ -475 then -321 else if h ≤ -425 then -402 else -500

theorem capZ_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p q y : V} (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hy : ‖y‖ = 1) {h : ℤ} (hpq : 500 * inner ℝ p q ≤ h) (hqy : inner ℝ q y ≤ 37 / 100) :
    (capZ h : ℝ) ≤ 500 * inner ℝ p y := by
  unfold capZ
  split_ifs with h1 h2 h3
  · have hh : inner ℝ p q ≤ -(99 / 100 : ℝ) := by
      have : (h : ℝ) ≤ -495 := by exact_mod_cast h1
      linarith
    have := cap_rat hp hq hy (c := 99 / 100) (r := 1317 / 10000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hh hqy
    push_cast
    linarith
  · have hh : inner ℝ p q ≤ -(19 / 20 : ℝ) := by
      have : (h : ℝ) ≤ -475 := by exact_mod_cast h2
      linarith
    have := cap_rat hp hq hy (c := 19 / 20) (r := 581 / 2000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hh hqy
    push_cast
    linarith
  · have hh : inner ℝ p q ≤ -(17 / 20 : ℝ) := by
      have : (h : ℝ) ≤ -425 := by exact_mod_cast h3
      linarith
    have := cap_rat hp hq hy (c := 17 / 20) (r := 979 / 2000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hh hqy
    push_cast
    linarith
  · have := abs_real_inner_le_norm p y
    rw [hp, hy, mul_one] at this
    have := (abs_le.1 this).1
    push_cast
    linarith

/-! ## Chain labellings -/

/-- A permutation of the positions that fixes the positions below `s` and maps the positions `s` and `s + 1` to
two given distinct positions from `s` on. -/
theorem exists_perm_front {s : ℕ} {a b i j : Fin 7} (ha : a.val = s) (hb : b.val = s + 1) (hi : s ≤ i.val)
    (hj : s ≤ j.val) (hij : i ≠ j) :
    ∃ τ : Equiv.Perm (Fin 7), τ a = i ∧ τ b = j ∧ ∀ m : Fin 7, m.val < s → τ m = m := by
  have hab : a ≠ b := fun h => by
    have := congrArg Fin.val h
    omega
  have haj : a ≠ Equiv.swap a i j := by
    intro h
    apply hij
    have h' := congrArg (Equiv.swap a i) h
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at h'
    exact h'
  have hjs : s ≤ (Equiv.swap a i j).val := by
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · exact hi
    · exact le_of_eq ha.symm
    · exact hj
  refine ⟨Equiv.swap a i * Equiv.swap b (Equiv.swap a i j), ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab haj, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
  · intro m hm
    have h1 : m ≠ b := fun h => by
      have := congrArg Fin.val h
      omega
    have h2 : m ≠ Equiv.swap a i j := fun h => by
      have := congrArg Fin.val h
      omega
    have h3 : m ≠ a := fun h => by
      have := congrArg Fin.val h
      omega
    have h4 : m ≠ i := fun h => by
      have := congrArg Fin.val h
      omega
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]

/-- A labelled configuration is a chain up to `k`: for `c < k` the pair of the positions `2 c`, `2 c + 1` has the
smallest inner product among the pairs of positions from `2 c` on. -/
def IsChain (y : Fin 7 → E4) (k : ℕ) : Prop :=
  ∀ c < k, ∀ a b : Fin 7, a.val = 2 * c → b.val = 2 * c + 1 → ∀ m n : Fin 7, 2 * c ≤ m.val → 2 * c ≤ n.val →
    m ≠ n → inner ℝ (y a) (y b) ≤ inner ℝ (y m) (y n)

/-- **Every configuration has a chain labelling.** -/
theorem exists_chain (x : Fin 7 → E4) : ∀ k ≤ 3, ∃ σ : Equiv.Perm (Fin 7), IsChain (x ∘ σ) k
  | 0, _ => ⟨1, fun c hc => absurd hc (Nat.not_lt_zero c)⟩
  | k + 1, hk => by
    obtain ⟨σ, hσ⟩ := exists_chain x k (by omega)
    have hk2 : k ≤ 2 := by omega
    have hcard : 1 < (univ.filter fun m : Fin 7 => 2 * k ≤ m.val).card := by
      interval_cases k <;> decide
    obtain ⟨i, hi, j, hj, hij, hmin⟩ := exists_min_pair (x ∘ σ) _ hcard
    simp only [mem_filter, mem_univ, true_and] at hi hj
    obtain ⟨pa, hpa⟩ : ∃ p : Fin 7, p.val = 2 * k := ⟨⟨2 * k, by omega⟩, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ p : Fin 7, p.val = 2 * k + 1 := ⟨⟨2 * k + 1, by omega⟩, rfl⟩
    obtain ⟨τ, hτa, hτb, hτfix⟩ := exists_perm_front hpa hpb hi hj hij
    have hτge : ∀ m : Fin 7, 2 * k ≤ m.val → 2 * k ≤ (τ m).val := by
      intro m hm
      by_contra hlt
      have h1 := hτfix (τ m) (not_le.1 hlt)
      have h2 := τ.injective h1
      rw [h2] at hlt
      exact hlt hm
    refine ⟨σ * τ, fun c hc a b ha hb m n hm hn hmn => ?_⟩
    show inner ℝ (x (σ (τ a))) (x (σ (τ b))) ≤ inner ℝ (x (σ (τ m))) (x (σ (τ n)))
    have hne : τ m ≠ τ n := fun h => hmn (τ.injective h)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hlt | hck
    · rw [hτfix a (by omega), hτfix b (by omega)]
      have hm' : 2 * c ≤ (τ m).val := by
        by_cases h : m.val < 2 * k
        · rw [hτfix m h]
          exact hm
        · have := hτge m (not_lt.1 h)
          omega
      have hn' : 2 * c ≤ (τ n).val := by
        by_cases h : n.val < 2 * k
        · rw [hτfix n h]
          exact hn
        · have := hτge n (not_lt.1 h)
          omega
      exact hσ c hlt a b ha hb (τ m) (τ n) hm' hn' hne
    · have ea : a = pa := Fin.ext (by omega)
      have eb : b = pb := Fin.ext (by omega)
      rw [ea, eb, hτa, hτb]
      rw [hck] at hm hn
      exact hmin (τ m) (by simp only [mem_filter, mem_univ, true_and]; exact hτge m hm) (τ n)
        (by simp only [mem_filter, mem_univ, true_and]; exact hτge n hn) hne

/-! ## The intervals of a chain -/

/-- The lower end, in units of `1 / 500`, that a chain provides for the inner product of the positions `i`, `j`:
the first `p` pairs of the chain have inner products in the intervals `I`, the next pair has an inner product of
at least `ell / 500`. Two points of one of the `p` pairs: the lower end of its interval. A point of one of these
pairs and another point: the cap bound. Two points behind the `p` pairs: `ell`. -/
def lowOf (p : ℕ) (I : List (ℤ × ℤ)) (ell : ℤ) (i j : ℕ) : ℤ :=
  if i / 2 = j / 2 ∧ i / 2 < p then (nthD (0, 0) I (i / 2)).1
  else if i / 2 < p then
    (if j / 2 < p then max (capZ (nthD (0, 0) I (i / 2)).2) (capZ (nthD (0, 0) I (j / 2)).2)
      else capZ (nthD (0, 0) I (i / 2)).2)
  else if j / 2 < p then capZ (nthD (0, 0) I (j / 2)).2
  else ell

/-- The upper end: the upper end of the interval for two points of one of the `p` pairs, and `37 / 100`
otherwise. -/
def highOf (p : ℕ) (I : List (ℤ × ℤ)) (i j : ℕ) : ℤ :=
  if i / 2 = j / 2 ∧ i / 2 < p then (nthD (0, 0) I (i / 2)).2 else 185

/-- **The intervals of a chain.** -/
theorem chain_bounds {z : Fin 7 → E4} (hu : ∀ i, ‖z i‖ = 1) (hs : Separated z) (hc : IsChain z 3) {p : ℕ}
    (hp : p ≤ 3) (I : List (ℤ × ℤ)) (ell : ℤ)
    (hI : ∀ c < p, ∀ a b : Fin 7, a.val = 2 * c → b.val = 2 * c + 1 →
      ((nthD (0, 0) I c).1 : ℝ) ≤ 500 * inner ℝ (z a) (z b)
        ∧ 500 * inner ℝ (z a) (z b) ≤ ((nthD (0, 0) I c).2 : ℝ))
    (hell : p < 3 → ∀ a b : Fin 7, a.val = 2 * p → b.val = 2 * p + 1 → (ell : ℝ) ≤ 500 * inner ℝ (z a) (z b))
    {i j : Fin 7} (hij : i ≠ j) :
    (lowOf p I ell i.val j.val : ℝ) ≤ 500 * inner ℝ (z i) (z j)
      ∧ 500 * inner ℝ (z i) (z j) ≤ (highOf p I i.val j.val : ℝ) := by
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hT := hs i j hij
  -- the two points of a pair
  have pairle : ∀ m n : Fin 7, m ≠ n → m.val / 2 = n.val / 2 → m.val / 2 < p →
      ((nthD (0, 0) I (m.val / 2)).1 : ℝ) ≤ 500 * inner ℝ (z m) (z n)
        ∧ 500 * inner ℝ (z m) (z n) ≤ ((nthD (0, 0) I (m.val / 2)).2 : ℝ) := by
    intro m n hmn hdiv hlt
    have hv : m.val ≠ n.val := fun h => hmn (Fin.ext h)
    by_cases hpar : m.val % 2 = 0
    · exact hI (m.val / 2) hlt m n (by omega) (by omega)
    · rw [real_inner_comm]
      exact hI (m.val / 2) hlt n m (by omega) (by omega)
  -- a point of a pair and a point outside of it
  have cap : ∀ m n : Fin 7, m ≠ n → m.val / 2 < p → m.val / 2 ≠ n.val / 2 →
      (capZ (nthD (0, 0) I (m.val / 2)).2 : ℝ) ≤ 500 * inner ℝ (z m) (z n) := by
    intro m n hmn hlt hdiv
    obtain ⟨m', hm'⟩ : ∃ r : Fin 7, r.val = if m.val % 2 = 0 then m.val + 1 else m.val - 1 :=
      ⟨⟨if m.val % 2 = 0 then m.val + 1 else m.val - 1, by split_ifs <;> omega⟩, rfl⟩
    have hmm' : m ≠ m' := fun h => by
      have h' := congrArg Fin.val h
      rw [hm'] at h'
      split_ifs at h' <;> omega
    have hdiv' : m.val / 2 = m'.val / 2 := by
      rw [hm']
      split_ifs <;> omega
    have hm'n : m' ≠ n := fun h => by
      rw [h] at hdiv'
      exact hdiv hdiv'
    have h1 := (pairle m m' hmm' hdiv' hlt).2
    exact capZ_le (hu m) (hu m') (hu n) h1 (le_of_lt (hs m' n hm'n))
  unfold lowOf highOf
  by_cases h1 : i.val / 2 = j.val / 2 ∧ i.val / 2 < p
  · rw [if_pos h1, if_pos h1]
    exact pairle i j hij h1.1 h1.2
  · rw [if_neg h1, if_neg h1]
    have hup : 500 * inner ℝ (z i) (z j) ≤ ((185 : ℤ) : ℝ) := by
      push_cast
      linarith
    refine ⟨?_, hup⟩
    by_cases h2 : i.val / 2 < p
    · have hne : i.val / 2 ≠ j.val / 2 := fun h => h1 ⟨h, h2⟩
      rw [if_pos h2]
      by_cases h3 : j.val / 2 < p
      · rw [if_pos h3, Int.cast_max]
        refine max_le (cap i j hij h2 hne) ?_
        rw [real_inner_comm]
        exact cap j i (Ne.symm hij) h3 (Ne.symm hne)
      · rw [if_neg h3]
        exact cap i j hij h2 hne
    · rw [if_neg h2]
      by_cases h3 : j.val / 2 < p
      · rw [if_pos h3, real_inner_comm]
        exact cap j i (Ne.symm hij) h3 (fun h => h2 (h ▸ h3))
      · rw [if_neg h3]
        have hp3 : p < 3 := by
          have h1' := i.isLt
          have h2' := j.isLt
          omega
        obtain ⟨a, ha⟩ : ∃ r : Fin 7, r.val = 2 * p := ⟨⟨2 * p, by omega⟩, rfl⟩
        obtain ⟨b, hb⟩ : ∃ r : Fin 7, r.val = 2 * p + 1 := ⟨⟨2 * p + 1, by omega⟩, rfl⟩
        have h4 := hell hp3 a b ha hb
        have h5 := hc p hp3 a b ha hb i j (by omega) (by omega) hij
        linarith

/-- **A chain lies in every cell that contains its intervals.** -/
theorem inSpec_of_chain {z : Fin 7 → E4} (hu : ∀ i, ‖z i‖ = 1) (hs : Separated z) (hc : IsChain z 3)
    (S : Spec) {p : ℕ} (hp : p ≤ 3) (I : List (ℤ × ℤ)) (ell : ℤ)
    (hI : ∀ c < p, ∀ a b : Fin 7, a.val = 2 * c → b.val = 2 * c + 1 →
      ((nthD (0, 0) I c).1 : ℝ) ≤ 500 * inner ℝ (z a) (z b)
        ∧ 500 * inner ℝ (z a) (z b) ≤ ((nthD (0, 0) I c).2 : ℝ))
    (hell : p < 3 → ∀ a b : Fin 7, a.val = 2 * p → b.val = 2 * p + 1 → (ell : ℝ) ≤ 500 * inner ℝ (z a) (z b))
    (hq : S.q0 = 500)
    (hfit : ∀ i j : Fin 7, i ≠ j →
      (S.iv (clOf S.cls i) (clOf S.cls j)).1 ≤ lowOf p I ell i.val j.val
        ∧ highOf p I i.val j.val
          ≤ (S.iv (clOf S.cls i) (clOf S.cls j)).1 + ((S.iv (clOf S.cls i) (clOf S.cls j)).2 : ℤ)) :
    InSpec S z := by
  intro i j hij
  obtain ⟨a, b⟩ := chain_bounds hu hs hc hp I ell hI hell hij
  obtain ⟨f1, f2⟩ := hfit i j hij
  have f1' : ((S.iv (clOf S.cls i) (clOf S.cls j)).1 : ℝ) ≤ (lowOf p I ell i.val j.val : ℝ) := by
    exact_mod_cast f1
  have f2' : (highOf p I i.val j.val : ℝ)
      ≤ ((S.iv (clOf S.cls i) (clOf S.cls j)).1 : ℝ) + ((S.iv (clOf S.cls i) (clOf S.cls j)).2 : ℝ) := by
    exact_mod_cast f2
  have e : ((500 : ℕ) : ℝ) = 500 := by norm_num
  rw [hq, e]
  exact ⟨le_trans f1' a, le_trans b f2'⟩

/-! ## The cover -/

/-- **A chain labelling of a separated configuration lies in one of the seven cells.** Let `m₀ ≤ m₁ ≤ m₂` be the
inner products of the pairs `(0, 1)`, `(2, 3)`, `(4, 5)` of the chain. Cell a: `m₀ ≥ -19 / 20`. Otherwise the
first pair is near. Cells b₁, b₂: `m₁ ≥ -17 / 20`, and `m₀ ≤ -99 / 100` or not. Cells c₁, c₂, c₃:
`m₁ < -17 / 20 ≤ m₂`, and `m₀, m₁ ≤ -99 / 100`, or `m₀ ≤ -99 / 100 < m₁`, or `-99 / 100 < m₀`. Cell d:
`m₂ < -17 / 20`. -/
theorem cover {z : Fin 7 → E4} (hu : ∀ i, ‖z i‖ = 1) (hs : Separated z) (hc : IsChain z 3) :
    InSpec specA z ∨ InSpec specB1 z ∨ InSpec specB2 z ∨ InSpec specC1 z ∨ InSpec specC2 z ∨ InSpec specC3 z
      ∨ InSpec specD z := by
  have hlow : ∀ i j : Fin 7, -1 ≤ inner ℝ (z i) (z j) := by
    intro i j
    have := abs_real_inner_le_norm (z i) (z j)
    rw [hu, hu, mul_one] at this
    exact (abs_le.1 this).1
  obtain ⟨m0, hm0⟩ : ∃ m : ℝ, m = inner ℝ (z 0) (z 1) := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m : ℝ, m = inner ℝ (z 2) (z 3) := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m : ℝ, m = inner ℝ (z 4) (z 5) := ⟨_, rfl⟩
  have h01 : m0 ≤ m1 := by
    rw [hm0, hm1]
    exact hc 0 (by norm_num) 0 1 rfl rfl 2 3 (by decide) (by decide) (by decide)
  have h12 : m1 ≤ m2 := by
    rw [hm1, hm2]
    exact hc 1 (by norm_num) 2 3 rfl rfl 4 5 (by decide) (by decide) (by decide)
  have hm0l := hlow 0 1
  rw [← hm0] at hm0l
  have pr0 : ∀ a b : Fin 7, a.val = 2 * 0 → b.val = 2 * 0 + 1 → inner ℝ (z a) (z b) = m0 := by
    intro a b ha hb
    have ea : a = 0 := Fin.ext (by rw [ha]; rfl)
    have eb : b = 1 := Fin.ext (by rw [hb]; rfl)
    rw [ea, eb, hm0]
  have pr1 : ∀ a b : Fin 7, a.val = 2 * 1 → b.val = 2 * 1 + 1 → inner ℝ (z a) (z b) = m1 := by
    intro a b ha hb
    have ea : a = 2 := Fin.ext (by rw [ha]; rfl)
    have eb : b = 3 := Fin.ext (by rw [hb]; rfl)
    rw [ea, eb, hm1]
  have pr2 : ∀ a b : Fin 7, a.val = 2 * 2 → b.val = 2 * 2 + 1 → inner ℝ (z a) (z b) = m2 := by
    intro a b ha hb
    have ea : a = 4 := Fin.ext (by rw [ha]; rfl)
    have eb : b = 5 := Fin.ext (by rw [hb]; rfl)
    rw [ea, eb, hm2]
  by_cases hA : -(19 : ℝ) / 20 ≤ m0
  · -- cell a
    left
    intro i j hij
    have hcl : ∀ k : Fin 7, clOf specA.cls k = 0 := by decide
    have hiv : specA.iv 0 0 = (-95, 132) := rfl
    rw [hcl, hcl, hiv]
    have h1 := hc 0 (by norm_num) 0 1 rfl rfl i j (by omega) (by omega) hij
    rw [← hm0] at h1
    have h2 := hs i j hij
    show ((-95 : ℤ) : ℝ) ≤ ((100 : ℕ) : ℝ) * inner ℝ (z i) (z j)
      ∧ ((100 : ℕ) : ℝ) * inner ℝ (z i) (z j) ≤ ((-95 : ℤ) : ℝ) + ((132 : ℕ) : ℝ)
    push_cast
    constructor <;> linarith
  · rw [not_le] at hA
    by_cases hB : -(17 : ℝ) / 20 ≤ m1
    · by_cases h99 : m0 ≤ -(99 : ℝ) / 100
      · -- cell b₁
        refine Or.inr (Or.inl (inSpec_of_chain hu hs hc specB1 (p := 1) (by norm_num) [(-500, -495)] (-425)
          ?_ ?_ rfl (by decide)))
        · intro c hc' a b ha hb
          interval_cases c
          rw [pr0 a b ha hb]
          simp only [nthD]
          push_cast
          constructor <;> linarith
        · intro _ a b ha hb
          rw [pr1 a b ha hb]
          push_cast
          linarith
      · -- cell b₂
        rw [not_le] at h99
        refine Or.inr (Or.inr (Or.inl (inSpec_of_chain hu hs hc specB2 (p := 1) (by norm_num) [(-495, -475)]
          (-425) ?_ ?_ rfl (by decide))))
        · intro c hc' a b ha hb
          interval_cases c
          rw [pr0 a b ha hb]
          simp only [nthD]
          push_cast
          constructor <;> linarith
        · intro _ a b ha hb
          rw [pr1 a b ha hb]
          push_cast
          linarith
    · rw [not_le] at hB
      by_cases hC : -(17 : ℝ) / 20 ≤ m2
      · by_cases h99 : m0 ≤ -(99 : ℝ) / 100
        · by_cases h99' : m1 ≤ -(99 : ℝ) / 100
          · -- cell c₁
            refine Or.inr (Or.inr (Or.inr (Or.inl (inSpec_of_chain hu hs hc specC1 (p := 2) (by norm_num)
              [(-500, -495), (-500, -495)] (-425) ?_ ?_ rfl (by decide)))))
            · intro c hc' a b ha hb
              interval_cases c
              · rw [pr0 a b ha hb]
                simp only [nthD]
                push_cast
                constructor <;> linarith
              · rw [pr1 a b ha hb]
                simp only [nthD]
                push_cast
                constructor <;> linarith
            · intro _ a b ha hb
              rw [pr2 a b ha hb]
              push_cast
              linarith
          · -- cell c₂
            rw [not_le] at h99'
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (inSpec_of_chain hu hs hc specC2 (p := 2)
              (by norm_num) [(-500, -495), (-495, -425)] (-425) ?_ ?_ rfl (by decide))))))
            · intro c hc' a b ha hb
              interval_cases c
              · rw [pr0 a b ha hb]
                simp only [nthD]
                push_cast
                constructor <;> linarith
              · rw [pr1 a b ha hb]
                simp only [nthD]
                push_cast
                constructor <;> linarith
            · intro _ a b ha hb
              rw [pr2 a b ha hb]
              push_cast
              linarith
        · -- cell c₃
          rw [not_le] at h99
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (inSpec_of_chain hu hs hc specC3 (p := 2)
            (by norm_num) [(-495, -475), (-495, -425)] (-425) ?_ ?_ rfl (by decide)))))))
          · intro c hc' a b ha hb
            interval_cases c
            · rw [pr0 a b ha hb]
              simp only [nthD]
              push_cast
              constructor <;> linarith
            · rw [pr1 a b ha hb]
              simp only [nthD]
              push_cast
              constructor <;> linarith
          · intro _ a b ha hb
            rw [pr2 a b ha hb]
            push_cast
            linarith
      · -- cell d
        rw [not_le] at hC
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (inSpec_of_chain hu hs hc specD (p := 3)
          le_rfl [(-500, -425), (-500, -425), (-500, -425)] 0 ?_ (fun h => absurd h (lt_irrefl 3)) rfl
          (by decide)))))))
        intro c hc' a b ha hb
        interval_cases c
        · rw [pr0 a b ha hb]
          simp only [nthD]
          push_cast
          constructor <;> linarith
        · rw [pr1 a b ha hb]
          simp only [nthD]
          push_cast
          constructor <;> linarith
        · rw [pr2 a b ha hb]
          simp only [nthD]
          push_cast
          constructor <;> linarith

/-- info: 'S3N7.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cover

end S3N7
