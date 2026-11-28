module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The local theorem: configurations near the minimizer

Let `a₁, a₂, b₁, b₂, c₁, c₂, c₃` be unit vectors of a four-dimensional Euclidean space. In the minimizer the pairs
`a₁ a₂` and `b₁ b₂` are antipodal (inner product `-1`), the points `c` form an equilateral triangle on a great
circle (inner products `-1 / 2`), and all other inner products vanish. We write `Δ` for the deviation of an inner
product from this value.

`local_core`: if `(1 + ⟪a₁, a₂⟫) + (1 + ⟪b₁, b₂⟫) + ∑ Δ²` (the sum over the other nineteen pairs) is at most
`1 / 600`, then the energy is at least `19 / 2 + (1 / 100) ∑ Δ²` (the sum over all twenty-one pairs).

The proof has four steps.

1. *Taylor* (`taylor_pair`, `taylor_zero`, `taylor_half`). The potential `1 / (2 - 2 t)` is at least its Taylor
   polynomial of the first order at `-1`, `0`, `-1 / 2` plus `Δ² / 16`, `(12 / 25) Δ²`, `Δ² / 7`.
2. *The linear part.* With `s = a₁ + a₂`, `r = b₁ + b₂`, `w = c₁ + c₂ + c₃` the sum of the terms of the first order
   is `L = (|s|² + |r|²) / 16 + |w|² / 9 + (⟪s, r⟫ + ⟪s, w⟫ + ⟪r, w⟫) / 2`, and
   `2 L + (3 / 16) |s - r|² + (2 / 35) |s + r - (15 / 8) w|² = (207 / 560) |s + r + (220 / 207) w|² + (37 / 6624) |w|²`.
   Hence `L ≥ -(3 / 32) |s - r|² - (1 / 35) |s + r - (15 / 8) w|²`.
3. *The frame* (`frame_lower`). The vectors `u₁ = (a₁ - a₂) / 2`, `u₂ = (b₁ - b₂) / 2`,
   `u₃ = (2 / 3) (c₁ - c₂ / 2 - c₃ / 2)`, `u₄ = c₂ - c₃` have a Gram matrix close to `diag (1, 1, 1, 3)`, so
   `(4 / 5) |v|² ≤ ⟪u₁, v⟫² + ⟪u₂, v⟫² + ⟪u₃, v⟫² + ⟪u₄, v⟫² / 3` for every vector `v`. For `v = s - r` and
   `v = s + r - (15 / 8) w` the inner products on the right are linear in the deviations.
4. *A quadratic form* (`quad_form`): what remains is an inequality between quadratic forms in the deviations, and
   the difference of its two sides is a sum of squares.
-/

@[expose] public section

namespace S3N7

open RealInnerProductSpace

/-! ## The potential -/

/-- The potential near `-1`. -/
theorem taylor_pair {t : ℝ} (h1 : -1 ≤ t) (h2 : t < 1) :
    1 / 4 + (1 + t) / 8 + (1 + t) ^ 2 / 16 ≤ 1 / (2 - 2 * t) := by
  have h : 0 < 2 - 2 * t := by linarith
  rw [le_div_iff₀ h]
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + t) 3]

/-- The potential near `0`. -/
theorem taylor_zero {t : ℝ} (h : |t| ≤ 1 / 24) : 1 / 2 + t / 2 + 12 / 25 * t ^ 2 ≤ 1 / (2 - 2 * t) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h0 : 0 < 2 - 2 * t := by linarith
  rw [le_div_iff₀ h0]
  nlinarith [mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 1 / 24 + t)]

/-- The potential near `-1 / 2`. -/
theorem taylor_half {t : ℝ} (h : |t + 1 / 2| ≤ 1 / 24) :
    1 / 3 + 2 / 9 * (t + 1 / 2) + 1 / 7 * (t + 1 / 2) ^ 2 ≤ 1 / (2 - 2 * t) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h0 : 0 < 2 - 2 * t := by linarith
  rw [le_div_iff₀ h0]
  nlinarith [sq_nonneg (t + 1 / 2), mul_nonneg (sq_nonneg (t + 1 / 2)) (by linarith : (0 : ℝ) ≤ 1 / 24 + (t + 1 / 2))]

theorem abs_le_of_sq {x : ℝ} (h : x ^ 2 ≤ 1 / 600) : |x| ≤ 1 / 24 := by
  rw [abs_le]
  constructor <;> nlinarith

/-! ## The frame -/

theorem cross_le {g e x y : ℝ} (hg : |g| ≤ e) : -(e * (x ^ 2 + y ^ 2)) ≤ 2 * g * x * y := by
  obtain ⟨h1, h2⟩ := abs_le.1 hg
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ g + e) (sq_nonneg (x + y)),
    mul_nonneg (by linarith : (0 : ℝ) ≤ e - g) (sq_nonneg (x - y))]

theorem cross_le' {g e x y : ℝ} (hg : |g| ≤ e) : -(e * (x ^ 2 / 2 + 2 * y ^ 2)) ≤ 2 * g * x * y := by
  obtain ⟨h1, h2⟩ := abs_le.1 hg
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ g + e) (sq_nonneg (x + 2 * y)),
    mul_nonneg (by linarith : (0 : ℝ) ≤ e - g) (sq_nonneg (x - 2 * y))]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The frame bound.** Four vectors of a four-dimensional space whose Gram matrix is close to the diagonal
matrix with the entries `1, 1, 1, 3`. The Gram matrix is at least `4 / 5` times this diagonal matrix, so the
vectors form a basis, and the bound follows by duality: write `v = ∑ c_k u_k`; then
`|v|² = ∑ c_k ⟪u_k, v⟫`, and the Cauchy–Schwarz inequality with the weights `1, 1, 1, 3` gives
`|v|⁴ ≤ (c₁² + c₂² + c₃² + 3 c₄²) (⟪u₁, v⟫² + ⟪u₂, v⟫² + ⟪u₃, v⟫² + ⟪u₄, v⟫² / 3) ≤ (5 / 4) |v|² (…)`. -/
theorem frame_lower [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 4) {u1 u2 u3 u4 : V}
    (h11 : |⟪u1, u1⟫ - 1| ≤ 1 / 1200) (h22 : |⟪u2, u2⟫ - 1| ≤ 1 / 1200) (h33 : |⟪u3, u3⟫ - 1| ≤ 5 / 108)
    (h44 : |⟪u4, u4⟫ - 3| ≤ 1 / 12) (h12 : |⟪u1, u2⟫| ≤ 1 / 24) (h13 : |⟪u1, u3⟫| ≤ 1 / 18)
    (h23 : |⟪u2, u3⟫| ≤ 1 / 18) (h14 : |⟪u1, u4⟫| ≤ 1 / 12) (h24 : |⟪u2, u4⟫| ≤ 1 / 12)
    (h34 : |⟪u3, u4⟫| ≤ 1 / 18) (v : V) :
    4 / 5 * ‖v‖ ^ 2 ≤ ⟪u1, v⟫ ^ 2 + ⟪u2, v⟫ ^ 2 + ⟪u3, v⟫ ^ 2 + 1 / 3 * ⟪u4, v⟫ ^ 2 := by
  -- the Gram form
  have hG : ∀ c1 c2 c3 c4 : ℝ,
      4 / 5 * (c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + 3 * c4 ^ 2) ≤ ‖c1 • u1 + c2 • u2 + c3 • u3 + c4 • u4‖ ^ 2 := by
    intro c1 c2 c3 c4
    have e : ‖c1 • u1 + c2 • u2 + c3 • u3 + c4 • u4‖ ^ 2
        = c1 ^ 2 * ⟪u1, u1⟫ + c2 ^ 2 * ⟪u2, u2⟫ + c3 ^ 2 * ⟪u3, u3⟫ + c4 ^ 2 * ⟪u4, u4⟫
          + 2 * ⟪u1, u2⟫ * c1 * c2 + 2 * ⟪u1, u3⟫ * c1 * c3 + 2 * ⟪u2, u3⟫ * c2 * c3
          + 2 * ⟪u1, u4⟫ * c1 * c4 + 2 * ⟪u2, u4⟫ * c2 * c4 + 2 * ⟪u3, u4⟫ * c3 * c4 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm u1 u2, real_inner_comm u1 u3, real_inner_comm u2 u3, real_inner_comm u1 u4,
        real_inner_comm u2 u4, real_inner_comm u3 u4]
      ring
    rw [e]
    have d1 : 0 ≤ c1 ^ 2 * (⟪u1, u1⟫ - (1 - 1 / 1200)) :=
      mul_nonneg (sq_nonneg c1) (by linarith [(abs_le.1 h11).1])
    have d2 : 0 ≤ c2 ^ 2 * (⟪u2, u2⟫ - (1 - 1 / 1200)) :=
      mul_nonneg (sq_nonneg c2) (by linarith [(abs_le.1 h22).1])
    have d3 : 0 ≤ c3 ^ 2 * (⟪u3, u3⟫ - (1 - 5 / 108)) :=
      mul_nonneg (sq_nonneg c3) (by linarith [(abs_le.1 h33).1])
    have d4 : 0 ≤ c4 ^ 2 * (⟪u4, u4⟫ - (3 - 1 / 12)) :=
      mul_nonneg (sq_nonneg c4) (by linarith [(abs_le.1 h44).1])
    have k12 := cross_le (x := c1) (y := c2) h12
    have k13 := cross_le (x := c1) (y := c3) h13
    have k23 := cross_le (x := c2) (y := c3) h23
    have k14 := cross_le' (x := c1) (y := c4) h14
    have k24 := cross_le' (x := c2) (y := c4) h24
    have k34 := cross_le' (x := c3) (y := c4) h34
    linarith [sq_nonneg c1, sq_nonneg c2, sq_nonneg c3, sq_nonneg c4]
  -- the vectors span the space
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℝ, c 0 • u1 + c 1 • u2 + c 2 • u3 + c 3 • u4 = v := by
    let T : (Fin 4 → ℝ) →ₗ[ℝ] V :=
      { toFun := fun c => c 0 • u1 + c 1 • u2 + c 2 • u3 + c 3 • u4
        map_add' := fun c d => by
          simp only [Pi.add_apply, add_smul]
          abel
        map_smul' := fun r c => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add] }
    have hT : ∀ c : Fin 4 → ℝ, T c = c 0 • u1 + c 1 • u2 + c 2 • u3 + c 3 • u4 := fun _ => rfl
    have hinj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro c hc0
      have h := hG (c 0) (c 1) (c 2) (c 3)
      rw [← hT, hc0, norm_zero] at h
      have n0 := sq_nonneg (c 0)
      have n1 := sq_nonneg (c 1)
      have n2 := sq_nonneg (c 2)
      have n3 := sq_nonneg (c 3)
      have z0 : c 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
      have z1 : c 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
      have z2 : c 2 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
      have z3 : c 3 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
      funext i
      fin_cases i
      · exact z0
      · exact z1
      · exact z2
      · exact z3
    have hsurj : Function.Surjective T :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [hdim]; simp)).1 hinj
    obtain ⟨c, hc⟩ := hsurj v
    exact ⟨c, by rw [← hT, hc]⟩
  obtain ⟨c1, e1⟩ : ∃ r : ℝ, r = c 0 := ⟨_, rfl⟩
  obtain ⟨c2, e2⟩ : ∃ r : ℝ, r = c 1 := ⟨_, rfl⟩
  obtain ⟨c3, e3⟩ : ∃ r : ℝ, r = c 2 := ⟨_, rfl⟩
  obtain ⟨c4, e4⟩ : ∃ r : ℝ, r = c 3 := ⟨_, rfl⟩
  rw [← e1, ← e2, ← e3, ← e4] at hc
  obtain ⟨p1, f1⟩ : ∃ r : ℝ, r = ⟪u1, v⟫ := ⟨_, rfl⟩
  obtain ⟨p2, f2⟩ : ∃ r : ℝ, r = ⟪u2, v⟫ := ⟨_, rfl⟩
  obtain ⟨p3, f3⟩ : ∃ r : ℝ, r = ⟪u3, v⟫ := ⟨_, rfl⟩
  obtain ⟨p4, f4⟩ : ∃ r : ℝ, r = ⟪u4, v⟫ := ⟨_, rfl⟩
  rw [← f1, ← f2, ← f3, ← f4]
  have hN : ‖v‖ ^ 2 = c1 * p1 + c2 * p2 + c3 * p3 + c4 * p4 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [← hc]
    rw [inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, f1, f2, f3, f4]
  have hS := hG c1 c2 c3 c4
  rw [hc] at hS
  -- the Cauchy–Schwarz inequality with the weights `1, 1, 1, 3`
  have hCS : (c1 * p1 + c2 * p2 + c3 * p3 + c4 * p4) ^ 2
      ≤ (c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + 3 * c4 ^ 2) * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + 1 / 3 * p4 ^ 2) := by
    linarith [sq_nonneg (c1 * p2 - c2 * p1), sq_nonneg (c1 * p3 - c3 * p1), sq_nonneg (c2 * p3 - c3 * p2),
      sq_nonneg (c1 * p4 - 3 * c4 * p1), sq_nonneg (c2 * p4 - 3 * c4 * p2), sq_nonneg (c3 * p4 - 3 * c4 * p3)]
  rw [← hN] at hCS
  obtain ⟨N, hNd⟩ : ∃ r : ℝ, r = ‖v‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ r : ℝ, r = c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + 3 * c4 ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ r : ℝ, r = p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + 1 / 3 * p4 ^ 2 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hPd]
    positivity
  rw [← hNd, ← hSd] at hS
  rw [← hNd, ← hSd, ← hPd] at hCS
  rw [← hNd, ← hPd]
  by_contra hcon
  rw [not_le] at hcon
  have hNpos : 0 < N := by linarith
  have h1 : S * P ≤ 5 / 4 * N * P := by
    have := mul_le_mul_of_nonneg_right (by linarith : S ≤ 5 / 4 * N) hP0
    linarith
  linarith [mul_pos hNpos (sub_pos.2 hcon)]

/-! ## The quadratic form -/

/-- **The quadratic form of the local theorem.** The two forms on the left are the frame sums of the vectors
`a₁ + a₂ - b₁ - b₂` and `a₁ + a₂ + b₁ + b₂ - (15 / 8) (c₁ + c₂ + c₃)` in terms of the inner products. The proof is an
identity: the difference of the two sides is a sum of 33 squares with positive weights. -/
theorem quad_form (x11 x12 x21 x22 y11 y12 y13 y21 y22 y23 w11 w12 w13 w21 w22 w23 d12 d13 d23 : ℝ) :
    15 / 128 * ((1 / 2 * (-x11 - x12 + x21 + x22)) ^ 2 + (1 / 2 * (x11 + x21 - x12 - x22)) ^ 2 + (2 / 3 *
      ((y11 + y21 - w11 - w21) - 1 / 2 * (y12 + y22 - w12 - w22) - 1 / 2 * (y13 + y23 - w13 - w23))) ^ 2 + 1
      / 3 * ((y12 + y22 - w12 - w22) - (y13 + y23 - w13 - w23)) ^ 2) + 1 / 28 * ((1 / 2 * (x11 + x12 - x21 -
      x22 - 15 / 8 * (y11 + y12 + y13 - y21 - y22 - y23))) ^ 2 + (1 / 2 * (x11 + x21 - x12 - x22 - 15 / 8 *
      (w11 + w12 + w13 - w21 - w22 - w23))) ^ 2 + (2 / 3 * ((y11 + y21 + w11 + w21 - 15 / 8 * (d12 + d13)) -
      1 / 2 * (y12 + y22 + w12 + w22 - 15 / 8 * (d12 + d23)) - 1 / 2 * (y13 + y23 + w13 + w23 - 15 / 8 *
      (d13 + d23)))) ^ 2 + 1 / 3 * ((y12 + y22 + w12 + w22 - 15 / 8 * (d12 + d23)) - (y13 + y23 + w13 + w23
      - 15 / 8 * (d13 + d23))) ^ 2)
      ≤ 47 / 100 * (x11 ^ 2 + x12 ^ 2 + x21 ^ 2 + x22 ^ 2 + y11 ^ 2 + y12 ^ 2 + y13 ^ 2 + y21 ^ 2 + y22 ^ 2 + y23 ^ 2 +
        w11 ^ 2 + w12 ^ 2 + w13 ^ 2 + w21 ^ 2 + w22 ^ 2 + w23 ^ 2) + 93 / 700 * (d12 ^ 2 + d13 ^ 2 + d23 ^ 2) := by
  have key : 47 / 100 * (x11 ^ 2 + x12 ^ 2 + x21 ^ 2 + x22 ^ 2 + y11 ^ 2 + y12 ^ 2 + y13 ^ 2 + y21 ^ 2 + y22 ^ 2 + y23 ^ 2 +
        w11 ^ 2 + w12 ^ 2 + w13 ^ 2 + w21 ^ 2 + w22 ^ 2 + w23 ^ 2) + 93 / 700 * (d12 ^ 2 + d13 ^ 2 + d23 ^ 2)
      - (15 / 128 * ((1 / 2 * (-x11 - x12 + x21 + x22)) ^ 2 + (1 / 2 * (x11 + x21 - x12 - x22)) ^ 2 + (2 / 3 * ((y11 +
          y21 - w11 - w21) - 1 / 2 * (y12 + y22 - w12 - w22) - 1 / 2 * (y13 + y23 - w13 - w23))) ^ 2 + 1 / 3 * ((y12 +
          y22 - w12 - w22) - (y13 + y23 - w13 - w23)) ^ 2) + 1 / 28 * ((1 / 2 * (x11 + x12 - x21 - x22 - 15 / 8 * (y11 +
          y12 + y13 - y21 - y22 - y23))) ^ 2 + (1 / 2 * (x11 + x21 - x12 - x22 - 15 / 8 * (w11 + w12 + w13 - w21 - w22 -
          w23))) ^ 2 + (2 / 3 * ((y11 + y21 + w11 + w21 - 15 / 8 * (d12 + d13)) - 1 / 2 * (y12 + y22 + w12 + w22 - 15 /
          8 * (d12 + d23)) - 1 / 2 * (y13 + y23 + w13 + w23 - 15 / 8 * (d13 + d23)))) ^ 2 + 1 / 3 * ((y12 + y22 + w12 +
          w22 - 15 / 8 * (d12 + d23)) - (y13 + y23 + w13 + w23 - 15 / 8 * (d13 + d23))) ^ 2))
      = 47 / 400 * (x11 + x12 + x21 + x22) ^ 2 + 47 / 400 * (x11 - x12 - x21 + x22) ^ 2 + 6303 / 89600 * (x11 + x12 -
          x21 - x22) ^ 2 + 6303 / 89600 * (x11 - x12 + x21 - x22) ^ 2 + 4181 / 89600 * (y11 - y21) ^ 2 + 4181 / 89600 *
          (y12 - y22) ^ 2 + 4181 / 89600 * (y13 - y23) ^ 2 + 4181 / 89600 * (w11 - w21) ^ 2 + 4181 / 89600 * (w12 - w22)
          ^ 2 + 4181 / 89600 * (w13 - w23) ^ 2 + 1 / 112 * ((x11 + x12 - x21 - x22) + 15 / 8 * ((y11 - y21) + (y12 -
          y22) + (y13 - y23))) ^ 2 + 1 / 112 * ((x11 - x12 + x21 - x22) + 15 / 8 * ((w11 - w21) + (w12 - w22) + (w13 -
          w23))) ^ 2 + 225 / 3584 * ((y11 - y21) - (y12 - y22)) ^ 2 + 225 / 3584 * ((y11 - y21) - (y13 - y23)) ^ 2 + 225
          / 3584 * ((y12 - y22) - (y13 - y23)) ^ 2 + 225 / 3584 * ((w11 - w21) - (w12 - w22)) ^ 2 + 225 / 3584 * ((w11 -
          w21) - (w13 - w23)) ^ 2 + 225 / 3584 * ((w12 - w22) - (w13 - w23)) ^ 2 + 63 / 1600 * (y11 + y21 - w11 - w21) ^
          2 + 63 / 1600 * (y12 + y22 - w12 - w22) ^ 2 + 63 / 1600 * (y13 + y23 - w13 - w23) ^ 2 + 5 / 192 * ((y11 + y21
          - w11 - w21) + (y12 + y22 - w12 - w22) + (y13 + y23 - w13 - w23)) ^ 2 + 129 / 2800 * (y11 + y21 + w11 + w21) ^
          2 + 129 / 2800 * (y12 + y22 + w12 + w22) ^ 2 + 129 / 2800 * (y13 + y23 + w13 + w23) ^ 2 + 1 / 42 * ((y11 + y21
          + w11 + w21) + (y12 + y22 + w12 + w22) + (y13 + y23 + w13 + w23)) ^ 2 + 327 / 44800 * d12 ^ 2 + 327 / 44800 *
          d13 ^ 2 + 327 / 44800 * d23 ^ 2 + 75 / 1792 * (d12 + d13 + d23) ^ 2 + 1 / 252 * (2 * ((y11 + y21 + w11 + w21)
          - (y12 + y22 + w12 + w22)) + 15 / 8 * ((d12 + d13) - (d12 + d23))) ^ 2 + 1 / 252 * (2 * ((y11 + y21 + w11 +
          w21) - (y13 + y23 + w13 + w23)) + 15 / 8 * ((d12 + d13) - (d13 + d23))) ^ 2 + 1 / 252 * (2 * ((y12 + y22 + w12
          + w22) - (y13 + y23 + w13 + w23)) + 15 / 8 * ((d12 + d23) - (d13 + d23))) ^ 2 := by
    ring
  have h : 0 ≤ 47 / 400 * (x11 + x12 + x21 + x22) ^ 2 + 47 / 400 * (x11 - x12 - x21 + x22) ^ 2 + 6303 / 89600 * (x11 + x12 -
        x21 - x22) ^ 2 + 6303 / 89600 * (x11 - x12 + x21 - x22) ^ 2 + 4181 / 89600 * (y11 - y21) ^ 2 + 4181 / 89600 *
        (y12 - y22) ^ 2 + 4181 / 89600 * (y13 - y23) ^ 2 + 4181 / 89600 * (w11 - w21) ^ 2 + 4181 / 89600 * (w12 - w22)
        ^ 2 + 4181 / 89600 * (w13 - w23) ^ 2 + 1 / 112 * ((x11 + x12 - x21 - x22) + 15 / 8 * ((y11 - y21) + (y12 -
        y22) + (y13 - y23))) ^ 2 + 1 / 112 * ((x11 - x12 + x21 - x22) + 15 / 8 * ((w11 - w21) + (w12 - w22) + (w13 -
        w23))) ^ 2 + 225 / 3584 * ((y11 - y21) - (y12 - y22)) ^ 2 + 225 / 3584 * ((y11 - y21) - (y13 - y23)) ^ 2 + 225
        / 3584 * ((y12 - y22) - (y13 - y23)) ^ 2 + 225 / 3584 * ((w11 - w21) - (w12 - w22)) ^ 2 + 225 / 3584 * ((w11 -
        w21) - (w13 - w23)) ^ 2 + 225 / 3584 * ((w12 - w22) - (w13 - w23)) ^ 2 + 63 / 1600 * (y11 + y21 - w11 - w21) ^
        2 + 63 / 1600 * (y12 + y22 - w12 - w22) ^ 2 + 63 / 1600 * (y13 + y23 - w13 - w23) ^ 2 + 5 / 192 * ((y11 + y21
        - w11 - w21) + (y12 + y22 - w12 - w22) + (y13 + y23 - w13 - w23)) ^ 2 + 129 / 2800 * (y11 + y21 + w11 + w21) ^
        2 + 129 / 2800 * (y12 + y22 + w12 + w22) ^ 2 + 129 / 2800 * (y13 + y23 + w13 + w23) ^ 2 + 1 / 42 * ((y11 + y21
        + w11 + w21) + (y12 + y22 + w12 + w22) + (y13 + y23 + w13 + w23)) ^ 2 + 327 / 44800 * d12 ^ 2 + 327 / 44800 *
        d13 ^ 2 + 327 / 44800 * d23 ^ 2 + 75 / 1792 * (d12 + d13 + d23) ^ 2 + 1 / 252 * (2 * ((y11 + y21 + w11 + w21)
        - (y12 + y22 + w12 + w22)) + 15 / 8 * ((d12 + d13) - (d12 + d23))) ^ 2 + 1 / 252 * (2 * ((y11 + y21 + w11 +
        w21) - (y13 + y23 + w13 + w23)) + 15 / 8 * ((d12 + d13) - (d13 + d23))) ^ 2 + 1 / 252 * (2 * ((y12 + y22 + w12
        + w22) - (y13 + y23 + w13 + w23)) + 15 / 8 * ((d12 + d23) - (d13 + d23))) ^ 2 := by
    positivity
  linarith

/-! ## The local theorem -/

/-- The sum of the penalties of the cell c₁ for seven points: `1 + t` for the pairs `a₁ a₂` and `b₁ b₂`, `t²` for
the pairs of points with different letters, `(t + 1 / 2)²` for the pairs of the points `c`. -/
noncomputable def locBracket (a1 a2 b1 b2 c1 c2 c3 : V) : ℝ :=
  (1 + ⟪a1, a2⟫) + (1 + ⟪b1, b2⟫) + ⟪a1, b1⟫ ^ 2 + ⟪a1, b2⟫ ^ 2 + ⟪a2, b1⟫ ^ 2 + ⟪a2, b2⟫ ^ 2 + ⟪a1, c1⟫ ^ 2 +
    ⟪a1, c2⟫ ^ 2 + ⟪a1, c3⟫ ^ 2 + ⟪a2, c1⟫ ^ 2 + ⟪a2, c2⟫ ^ 2 + ⟪a2, c3⟫ ^ 2 + ⟪b1, c1⟫ ^ 2 + ⟪b1, c2⟫ ^ 2 +
    ⟪b1, c3⟫ ^ 2 + ⟪b2, c1⟫ ^ 2 + ⟪b2, c2⟫ ^ 2 + ⟪b2, c3⟫ ^ 2 + (⟪c1, c2⟫ + 1 / 2) ^ 2 +
    (⟪c1, c3⟫ + 1 / 2) ^ 2 + (⟪c2, c3⟫ + 1 / 2) ^ 2

/-- The sum of the squares of the deviations of the inner products from those of the minimizer. -/
noncomputable def locSq (a1 a2 b1 b2 c1 c2 c3 : V) : ℝ :=
  (1 + ⟪a1, a2⟫) ^ 2 + (1 + ⟪b1, b2⟫) ^ 2 + ⟪a1, b1⟫ ^ 2 + ⟪a1, b2⟫ ^ 2 + ⟪a2, b1⟫ ^ 2 + ⟪a2, b2⟫ ^ 2 +
    ⟪a1, c1⟫ ^ 2 + ⟪a1, c2⟫ ^ 2 + ⟪a1, c3⟫ ^ 2 + ⟪a2, c1⟫ ^ 2 + ⟪a2, c2⟫ ^ 2 + ⟪a2, c3⟫ ^ 2 + ⟪b1, c1⟫ ^ 2 +
    ⟪b1, c2⟫ ^ 2 + ⟪b1, c3⟫ ^ 2 + ⟪b2, c1⟫ ^ 2 + ⟪b2, c2⟫ ^ 2 + ⟪b2, c3⟫ ^ 2 + (⟪c1, c2⟫ + 1 / 2) ^ 2 +
    (⟪c1, c3⟫ + 1 / 2) ^ 2 + (⟪c2, c3⟫ + 1 / 2) ^ 2

/-- The harmonic energy of seven unit vectors, in terms of their inner products. -/
noncomputable def locEnergy (a1 a2 b1 b2 c1 c2 c3 : V) : ℝ :=
  1 / (2 - 2 * ⟪a1, a2⟫) + 1 / (2 - 2 * ⟪b1, b2⟫) + 1 / (2 - 2 * ⟪a1, b1⟫) + 1 / (2 - 2 * ⟪a1, b2⟫) +
    1 / (2 - 2 * ⟪a2, b1⟫) + 1 / (2 - 2 * ⟪a2, b2⟫) + 1 / (2 - 2 * ⟪a1, c1⟫) + 1 / (2 - 2 * ⟪a1, c2⟫) +
    1 / (2 - 2 * ⟪a1, c3⟫) + 1 / (2 - 2 * ⟪a2, c1⟫) + 1 / (2 - 2 * ⟪a2, c2⟫) + 1 / (2 - 2 * ⟪a2, c3⟫) +
    1 / (2 - 2 * ⟪b1, c1⟫) + 1 / (2 - 2 * ⟪b1, c2⟫) + 1 / (2 - 2 * ⟪b1, c3⟫) + 1 / (2 - 2 * ⟪b2, c1⟫) +
    1 / (2 - 2 * ⟪b2, c2⟫) + 1 / (2 - 2 * ⟪b2, c3⟫) + 1 / (2 - 2 * ⟪c1, c2⟫) + 1 / (2 - 2 * ⟪c1, c3⟫) +
    1 / (2 - 2 * ⟪c2, c3⟫)

/-- The vector `(x - y) / 2` of the frame. -/
noncomputable def frU (x y : V) : V := (1 / 2 : ℝ) • (x - y)

/-- The vector `(2 / 3) (c₁ - c₂ / 2 - c₃ / 2)` of the frame. -/
noncomputable def frT (c1 c2 c3 : V) : V := (2 / 3 : ℝ) • (c1 - (1 / 2 : ℝ) • c2 - (1 / 2 : ℝ) • c3)

/-- The vector `s - r`. -/
def linM (a1 a2 b1 b2 : V) : V := a1 + a2 - b1 - b2

/-- The vector `s + r + t w`. -/
def linP (t : ℝ) (a1 a2 b1 b2 c1 c2 c3 : V) : V := a1 + a2 + b1 + b2 + t • (c1 + c2 + c3)

section Expand

/-! Inner products of the vectors of the frame and of the linear part, in terms of the twenty-one inner products
of the points: `p`, `q` for the pairs `a₁ a₂`, `b₁ b₂`; `x`, `y`, `w` for the pairs `a b`, `a c`, `b c`; `e` for the
pairs of the points `c`. -/

variable {a1 a2 b1 b2 c1 c2 c3 : V}
  {p q x11 x12 x21 x22 y11 y12 y13 y21 y22 y23 w11 w12 w13 w21 w22 w23 e12 e13 e23 : ℝ}
  (ha1 : ‖a1‖ = 1) (ha2 : ‖a2‖ = 1) (hb1 : ‖b1‖ = 1) (hb2 : ‖b2‖ = 1) (hc1 : ‖c1‖ = 1) (hc2 : ‖c2‖ = 1)
  (hc3 : ‖c3‖ = 1)
  (hp : ⟪a1, a2⟫ = p) (hq : ⟪b1, b2⟫ = q) (hx11 : ⟪a1, b1⟫ = x11) (hx12 : ⟪a1, b2⟫ = x12)
  (hx21 : ⟪a2, b1⟫ = x21) (hx22 : ⟪a2, b2⟫ = x22) (hy11 : ⟪a1, c1⟫ = y11) (hy12 : ⟪a1, c2⟫ = y12)
  (hy13 : ⟪a1, c3⟫ = y13) (hy21 : ⟪a2, c1⟫ = y21) (hy22 : ⟪a2, c2⟫ = y22) (hy23 : ⟪a2, c3⟫ = y23)
  (hw11 : ⟪b1, c1⟫ = w11) (hw12 : ⟪b1, c2⟫ = w12) (hw13 : ⟪b1, c3⟫ = w13) (hw21 : ⟪b2, c1⟫ = w21)
  (hw22 : ⟪b2, c2⟫ = w22) (hw23 : ⟪b2, c3⟫ = w23) (he12 : ⟪c1, c2⟫ = e12) (he13 : ⟪c1, c3⟫ = e13)
  (he23 : ⟪c2, c3⟫ = e23)

include ha1 ha2 hb1 hb2 hc1 hc2 hc3 hp hq hx11 hx12 hx21 hx22 hy11 hy12 hy13 hy21 hy22 hy23 hw11 hw12 hw13 hw21
  hw22 hw23 he12 he13 he23

/-- The squared lengths of `s - r`, `s + r + t w` and `w`. -/
theorem expand_norms (t : ℝ) :
    (⟪linM a1 a2 b1 b2, linM a1 a2 b1 b2⟫ = 4 + 2 * p + 2 * q - 2 * (x11 + x12 + x21 + x22))
    ∧ (⟪linP t a1 a2 b1 b2 c1 c2 c3, linP t a1 a2 b1 b2 c1 c2 c3⟫ = 4 + 2 * p + 2 * q + 2 * (x11 + x12 + x21
      + x22) + 2 * t * ((y11 + y12 + y13 + y21 + y22 + y23) + (w11 + w12 + w13 + w21 + w22 + w23)) + t ^ 2 *
      (3 + 2 * (e12 + e13 + e23)))
    ∧ (⟪c1 + c2 + c3, c1 + c2 + c3⟫ = 3 + 2 * (e12 + e13 + e23)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [linM, linP, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq a1,
        real_inner_self_eq_norm_sq a2, real_inner_self_eq_norm_sq b1, real_inner_self_eq_norm_sq b2,
        real_inner_self_eq_norm_sq c1, real_inner_self_eq_norm_sq c2, real_inner_self_eq_norm_sq c3, ha1, ha2,
        hb1, hb2, hc1, hc2, hc3, one_pow, real_inner_comm a1 a2, real_inner_comm b1 b2, real_inner_comm a1 b1,
        real_inner_comm a1 b2, real_inner_comm a2 b1, real_inner_comm a2 b2, real_inner_comm a1 c1,
        real_inner_comm a1 c2, real_inner_comm a1 c3, real_inner_comm a2 c1, real_inner_comm a2 c2,
        real_inner_comm a2 c3, real_inner_comm b1 c1, real_inner_comm b1 c2, real_inner_comm b1 c3,
        real_inner_comm b2 c1, real_inner_comm b2 c2, real_inner_comm b2 c3, real_inner_comm c1 c2,
        real_inner_comm c1 c3, real_inner_comm c2 c3, hp, hq, hx11, hx12, hx21, hx22, hy11, hy12, hy13, hy21,
        hy22, hy23, hw11, hw12, hw13, hw21, hw22, hw23, he12, he13, he23]
     ring)

/-- The Gram matrix of the frame. -/
theorem expand_gram :
    (⟪frU a1 a2, frU a1 a2⟫ = (1 - p) / 2)
    ∧ (⟪frU b1 b2, frU b1 b2⟫ = (1 - q) / 2)
    ∧ (⟪frT c1 c2 c3, frT c1 c2 c3⟫ = 4 / 9 * (3 / 2 - e12 - e13 + e23 / 2))
    ∧ (⟪c2 - c3, c2 - c3⟫ = 2 - 2 * e23)
    ∧ (⟪frU a1 a2, frU b1 b2⟫ = (x11 - x12 - x21 + x22) / 4)
    ∧ (⟪frU a1 a2, frT c1 c2 c3⟫ = 1 / 3 * (y11 - y12 / 2 - y13 / 2 - y21 + y22 / 2 + y23 / 2))
    ∧ (⟪frU b1 b2, frT c1 c2 c3⟫ = 1 / 3 * (w11 - w12 / 2 - w13 / 2 - w21 + w22 / 2 + w23 / 2))
    ∧ (⟪frU a1 a2, c2 - c3⟫ = (y12 - y13 - y22 + y23) / 2)
    ∧ (⟪frU b1 b2, c2 - c3⟫ = (w12 - w13 - w22 + w23) / 2)
    ∧ (⟪frT c1 c2 c3, c2 - c3⟫ = 2 / 3 * (e12 - e13)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [frU, frT, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq a1, real_inner_self_eq_norm_sq a2, real_inner_self_eq_norm_sq b1,
        real_inner_self_eq_norm_sq b2, real_inner_self_eq_norm_sq c1, real_inner_self_eq_norm_sq c2,
        real_inner_self_eq_norm_sq c3, ha1, ha2, hb1, hb2, hc1, hc2, hc3, one_pow, real_inner_comm a1 a2,
        real_inner_comm b1 b2, real_inner_comm c1 c2, real_inner_comm c1 c3, real_inner_comm c2 c3, hp, hq,
        hx11, hx12, hx21, hx22, hy11, hy12, hy13, hy21, hy22, hy23, hw11, hw12, hw13, hw21, hw22, hw23, he12,
        he13, he23]
     ring)

/-- The inner products of the frame with `s - r` and with `s + r + t w`. -/
theorem expand_frame (t : ℝ) :
    (⟪frU a1 a2, linM a1 a2 b1 b2⟫ = 1 / 2 * (-x11 - x12 + x21 + x22))
    ∧ (⟪frU b1 b2, linM a1 a2 b1 b2⟫ = 1 / 2 * (x11 + x21 - x12 - x22))
    ∧ (⟪frT c1 c2 c3, linM a1 a2 b1 b2⟫ = 2 / 3 * ((y11 + y21 - w11 - w21) - 1 / 2 * (y12 + y22 - w12 - w22)
      - 1 / 2 * (y13 + y23 - w13 - w23)))
    ∧ (⟪c2 - c3, linM a1 a2 b1 b2⟫ = (y12 + y22 - w12 - w22) - (y13 + y23 - w13 - w23))
    ∧ (⟪frU a1 a2, linP t a1 a2 b1 b2 c1 c2 c3⟫ = 1 / 2 * (x11 + x12 - x21 - x22 + t * (y11 + y12 + y13 -
      y21 - y22 - y23)))
    ∧ (⟪frU b1 b2, linP t a1 a2 b1 b2 c1 c2 c3⟫ = 1 / 2 * (x11 + x21 - x12 - x22 + t * (w11 + w12 + w13 -
      w21 - w22 - w23)))
    ∧ (⟪frT c1 c2 c3, linP t a1 a2 b1 b2 c1 c2 c3⟫ = 2 / 3 * ((y11 + y21 + w11 + w21 + t * (1 + e12 + e13))
      - 1 / 2 * (y12 + y22 + w12 + w22 + t * (e12 + 1 + e23)) - 1 / 2 * (y13 + y23 + w13 + w23 + t * (e13 +
      e23 + 1))))
    ∧ (⟪c2 - c3, linP t a1 a2 b1 b2 c1 c2 c3⟫ = (y12 + y22 + w12 + w22 + t * (e12 + 1 + e23)) - (y13 + y23 +
      w13 + w23 + t * (e13 + e23 + 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [frU, frT, linM, linP, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq a1, real_inner_self_eq_norm_sq a2,
        real_inner_self_eq_norm_sq b1, real_inner_self_eq_norm_sq b2, real_inner_self_eq_norm_sq c1,
        real_inner_self_eq_norm_sq c2, real_inner_self_eq_norm_sq c3, ha1, ha2, hb1, hb2, hc1, hc2, hc3,
        one_pow, real_inner_comm a1 a2, real_inner_comm b1 b2, real_inner_comm a1 b1, real_inner_comm a1 b2,
        real_inner_comm a2 b1, real_inner_comm a2 b2, real_inner_comm a1 c1, real_inner_comm a1 c2,
        real_inner_comm a1 c3, real_inner_comm a2 c1, real_inner_comm a2 c2, real_inner_comm a2 c3,
        real_inner_comm b1 c1, real_inner_comm b1 c2, real_inner_comm b1 c3, real_inner_comm b2 c1,
        real_inner_comm b2 c2, real_inner_comm b2 c3, real_inner_comm c1 c2, real_inner_comm c1 c3,
        real_inner_comm c2 c3, hp, hq, hx11, hx12, hx21, hx22, hy11, hy12, hy13, hy21, hy22, hy23, hw11, hw12,
        hw13, hw21, hw22, hw23, he12, he13, he23]
     ring)

end Expand

/-! ### The three steps in terms of the inner products -/

/-- If the penalty is at most `1 / 600`, every deviation is at most `1 / 24` in absolute value. -/
theorem small_of_bracket
    {p q x11 x12 x21 x22 y11 y12 y13 y21 y22 y23 w11 w12 w13 w21 w22 w23 e12 e13 e23 : ℝ}
    (hp0 : -1 ≤ p) (hq0 : -1 ≤ q)
    (hbr : (1 + p) + (1 + q) + x11 ^ 2 + x12 ^ 2 + x21 ^ 2 + x22 ^ 2 + y11 ^ 2 + y12 ^ 2 + y13 ^ 2 + y21 ^ 2 +
      y22 ^ 2 + y23 ^ 2 + w11 ^ 2 + w12 ^ 2 + w13 ^ 2 + w21 ^ 2 + w22 ^ 2 + w23 ^ 2 + (e12 + 1 / 2) ^ 2 +
      (e13 + 1 / 2) ^ 2 + (e23 + 1 / 2) ^ 2 ≤ 1 / 600) :
    1 + p ≤ 1 / 600 ∧ 1 + q ≤ 1 / 600 ∧ |x11| ≤ 1 / 24 ∧ |x12| ≤ 1 / 24 ∧ |x21| ≤ 1 / 24 ∧ |x22| ≤ 1 / 24 ∧
      |y11| ≤ 1 / 24 ∧ |y12| ≤ 1 / 24 ∧ |y13| ≤ 1 / 24 ∧ |y21| ≤ 1 / 24 ∧ |y22| ≤ 1 / 24 ∧ |y23| ≤ 1 / 24 ∧
      |w11| ≤ 1 / 24 ∧ |w12| ≤ 1 / 24 ∧ |w13| ≤ 1 / 24 ∧ |w21| ≤ 1 / 24 ∧ |w22| ≤ 1 / 24 ∧ |w23| ≤ 1 / 24 ∧
      |e12 + 1 / 2| ≤ 1 / 24 ∧ |e13 + 1 / 2| ≤ 1 / 24 ∧ |e23 + 1 / 2| ≤ 1 / 24 := by
  have zx11 := sq_nonneg x11
  have zx12 := sq_nonneg x12
  have zx21 := sq_nonneg x21
  have zx22 := sq_nonneg x22
  have zy11 := sq_nonneg y11
  have zy12 := sq_nonneg y12
  have zy13 := sq_nonneg y13
  have zy21 := sq_nonneg y21
  have zy22 := sq_nonneg y22
  have zy23 := sq_nonneg y23
  have zw11 := sq_nonneg w11
  have zw12 := sq_nonneg w12
  have zw13 := sq_nonneg w13
  have zw21 := sq_nonneg w21
  have zw22 := sq_nonneg w22
  have zw23 := sq_nonneg w23
  have ze12 := sq_nonneg (e12 + 1 / 2)
  have ze13 := sq_nonneg (e13 + 1 / 2)
  have ze23 := sq_nonneg (e23 + 1 / 2)
  exact ⟨by linarith, by linarith, abs_le_of_sq (by linarith), abs_le_of_sq (by linarith),
    abs_le_of_sq (by linarith), abs_le_of_sq (by linarith), abs_le_of_sq (by linarith),
    abs_le_of_sq (by linarith), abs_le_of_sq (by linarith), abs_le_of_sq (by linarith),
    abs_le_of_sq (by linarith), abs_le_of_sq (by linarith), abs_le_of_sq (by linarith),
    abs_le_of_sq (by linarith), abs_le_of_sq (by linarith), abs_le_of_sq (by linarith),
    abs_le_of_sq (by linarith), abs_le_of_sq (by linarith), abs_le_of_sq (by linarith),
    abs_le_of_sq (by linarith), abs_le_of_sq (by linarith)⟩

/-- The entries of the Gram matrix of the frame differ little from those of `diag (1, 1, 1, 3)`. -/
theorem gram_small
    {p q x11 x12 x21 x22 y11 y12 y13 y21 y22 y23 w11 w12 w13 w21 w22 w23 e12 e13 e23 : ℝ}
    (hp0 : -1 ≤ p) (hq0 : -1 ≤ q) (hp1 : 1 + p ≤ 1 / 600) (hq1 : 1 + q ≤ 1 / 600) (bx11 : |x11| ≤ 1 / 24)
    (bx12 : |x12| ≤ 1 / 24) (bx21 : |x21| ≤ 1 / 24) (bx22 : |x22| ≤ 1 / 24) (by11 : |y11| ≤ 1 / 24)
    (by12 : |y12| ≤ 1 / 24) (by13 : |y13| ≤ 1 / 24) (by21 : |y21| ≤ 1 / 24) (by22 : |y22| ≤ 1 / 24)
    (by23 : |y23| ≤ 1 / 24) (bw11 : |w11| ≤ 1 / 24) (bw12 : |w12| ≤ 1 / 24) (bw13 : |w13| ≤ 1 / 24)
    (bw21 : |w21| ≤ 1 / 24) (bw22 : |w22| ≤ 1 / 24) (bw23 : |w23| ≤ 1 / 24) (be12 : |e12 + 1 / 2| ≤ 1 / 24)
    (be13 : |e13 + 1 / 2| ≤ 1 / 24) (be23 : |e23 + 1 / 2| ≤ 1 / 24) :
    |(1 - p) / 2 - 1| ≤ 1 / 1200 ∧ |(1 - q) / 2 - 1| ≤ 1 / 1200 ∧
      |4 / 9 * (3 / 2 - e12 - e13 + e23 / 2) - 1| ≤ 5 / 108 ∧ |2 - 2 * e23 - 3| ≤ 1 / 12 ∧
      |(x11 - x12 - x21 + x22) / 4| ≤ 1 / 24 ∧
      |1 / 3 * (y11 - y12 / 2 - y13 / 2 - y21 + y22 / 2 + y23 / 2)| ≤ 1 / 18 ∧
      |1 / 3 * (w11 - w12 / 2 - w13 / 2 - w21 + w22 / 2 + w23 / 2)| ≤ 1 / 18 ∧
      |(y12 - y13 - y22 + y23) / 2| ≤ 1 / 12 ∧ |(w12 - w13 - w22 + w23) / 2| ≤ 1 / 12 ∧
      |2 / 3 * (e12 - e13)| ≤ 1 / 18 := by
  obtain ⟨lx11, ux11⟩ := abs_le.1 bx11
  obtain ⟨lx12, ux12⟩ := abs_le.1 bx12
  obtain ⟨lx21, ux21⟩ := abs_le.1 bx21
  obtain ⟨lx22, ux22⟩ := abs_le.1 bx22
  obtain ⟨ly11, uy11⟩ := abs_le.1 by11
  obtain ⟨ly12, uy12⟩ := abs_le.1 by12
  obtain ⟨ly13, uy13⟩ := abs_le.1 by13
  obtain ⟨ly21, uy21⟩ := abs_le.1 by21
  obtain ⟨ly22, uy22⟩ := abs_le.1 by22
  obtain ⟨ly23, uy23⟩ := abs_le.1 by23
  obtain ⟨lw11, uw11⟩ := abs_le.1 bw11
  obtain ⟨lw12, uw12⟩ := abs_le.1 bw12
  obtain ⟨lw13, uw13⟩ := abs_le.1 bw13
  obtain ⟨lw21, uw21⟩ := abs_le.1 bw21
  obtain ⟨lw22, uw22⟩ := abs_le.1 bw22
  obtain ⟨lw23, uw23⟩ := abs_le.1 bw23
  obtain ⟨le12, ue12⟩ := abs_le.1 be12
  obtain ⟨le13, ue13⟩ := abs_le.1 be13
  obtain ⟨le23, ue23⟩ := abs_le.1 be23
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith only [hp0, hp1]
  · rw [abs_le]
    constructor <;> linarith only [hq0, hq1]
  · rw [abs_le]
    constructor <;> linarith only [le12, ue12, le13, ue13, le23, ue23]
  · rw [abs_le]
    constructor <;> linarith only [le23, ue23]
  · rw [abs_le]
    constructor <;> linarith only [lx11, ux11, lx12, ux12, lx21, ux21, lx22, ux22]
  · rw [abs_le]
    constructor <;> linarith only [ly11, uy11, ly12, uy12, ly13, uy13, ly21, uy21, ly22, uy22, ly23, uy23]
  · rw [abs_le]
    constructor <;> linarith only [lw11, uw11, lw12, uw12, lw13, uw13, lw21, uw21, lw22, uw22, lw23, uw23]
  · rw [abs_le]
    constructor <;> linarith only [ly12, uy12, ly13, uy13, ly22, uy22, ly23, uy23]
  · rw [abs_le]
    constructor <;> linarith only [lw12, uw12, lw13, uw13, lw22, uw22, lw23, uw23]
  · rw [abs_le]
    constructor <;> linarith only [le12, ue12, le13, ue13]

/-- The local theorem in terms of the inner products. `F1` and `F2` are the frame bounds for `s - r` and for
`s + r - (15 / 8) w`; `hv`, `hc` say that the squared lengths of `s + r + (220 / 207) w` and of `w` are not
negative. -/
theorem local_real
    {p q x11 x12 x21 x22 y11 y12 y13 y21 y22 y23 w11 w12 w13 w21 w22 w23 e12 e13 e23 : ℝ}
    (hp0 : -1 ≤ p) (hq0 : -1 ≤ q) (hp1 : 1 + p ≤ 1 / 600) (hq1 : 1 + q ≤ 1 / 600) (bx11 : |x11| ≤ 1 / 24)
    (bx12 : |x12| ≤ 1 / 24) (bx21 : |x21| ≤ 1 / 24) (bx22 : |x22| ≤ 1 / 24) (by11 : |y11| ≤ 1 / 24)
    (by12 : |y12| ≤ 1 / 24) (by13 : |y13| ≤ 1 / 24) (by21 : |y21| ≤ 1 / 24) (by22 : |y22| ≤ 1 / 24)
    (by23 : |y23| ≤ 1 / 24) (bw11 : |w11| ≤ 1 / 24) (bw12 : |w12| ≤ 1 / 24) (bw13 : |w13| ≤ 1 / 24)
    (bw21 : |w21| ≤ 1 / 24) (bw22 : |w22| ≤ 1 / 24) (bw23 : |w23| ≤ 1 / 24) (be12 : |e12 + 1 / 2| ≤ 1 / 24)
    (be13 : |e13 + 1 / 2| ≤ 1 / 24) (be23 : |e23 + 1 / 2| ≤ 1 / 24)
    (F1 : 4 / 5 * (4 + 2 * p + 2 * q - 2 * (x11 + x12 + x21 + x22)) ≤ (1 / 2 * (-x11 - x12 + x21 + x22)) ^ 2
      + (1 / 2 * (x11 + x21 - x12 - x22)) ^ 2 + (2 / 3 * ((y11 + y21 - w11 - w21) - 1 / 2 * (y12 + y22 - w12
      - w22) - 1 / 2 * (y13 + y23 - w13 - w23))) ^ 2 + 1 / 3 * ((y12 + y22 - w12 - w22) - (y13 + y23 - w13 -
      w23)) ^ 2)
    (F2 : 4 / 5 * (4 + 2 * p + 2 * q + 2 * (x11 + x12 + x21 + x22) + 2 * (-(15 / 8)) * ((y11 + y12 + y13 +
      y21 + y22 + y23) + (w11 + w12 + w13 + w21 + w22 + w23)) + (-(15 / 8)) ^ 2 * (3 + 2 * (e12 + e13 +
      e23))) ≤ (1 / 2 * (x11 + x12 - x21 - x22 + (-(15 / 8)) * (y11 + y12 + y13 - y21 - y22 - y23))) ^ 2 +
      (1 / 2 * (x11 + x21 - x12 - x22 + (-(15 / 8)) * (w11 + w12 + w13 - w21 - w22 - w23))) ^ 2 + (2 / 3 *
      ((y11 + y21 + w11 + w21 + (-(15 / 8)) * (1 + e12 + e13)) - 1 / 2 * (y12 + y22 + w12 + w22 + (-(15 /
      8)) * (e12 + 1 + e23)) - 1 / 2 * (y13 + y23 + w13 + w23 + (-(15 / 8)) * (e13 + e23 + 1)))) ^ 2 + 1 / 3
      * ((y12 + y22 + w12 + w22 + (-(15 / 8)) * (e12 + 1 + e23)) - (y13 + y23 + w13 + w23 + (-(15 / 8)) *
      (e13 + e23 + 1))) ^ 2)
    (hv : 0 ≤ 4 + 2 * p + 2 * q + 2 * (x11 + x12 + x21 + x22) + 2 * (220 / 207) * ((y11 + y12 + y13 + y21 +
      y22 + y23) + (w11 + w12 + w13 + w21 + w22 + w23)) + (220 / 207) ^ 2 * (3 + 2 * (e12 + e13 + e23)))
    (hc : 0 ≤ 3 + 2 * (e12 + e13 + e23)) :
    1 / 100 * ((1 + p) ^ 2 + (1 + q) ^ 2 + x11 ^ 2 + x12 ^ 2 + x21 ^ 2 + x22 ^ 2 + y11 ^ 2 + y12 ^ 2 +
        y13 ^ 2 + y21 ^ 2 + y22 ^ 2 + y23 ^ 2 + w11 ^ 2 + w12 ^ 2 + w13 ^ 2 + w21 ^ 2 + w22 ^ 2 + w23 ^ 2 +
        (e12 + 1 / 2) ^ 2 + (e13 + 1 / 2) ^ 2 + (e23 + 1 / 2) ^ 2)
      ≤ 1 / (2 - 2 * p) + 1 / (2 - 2 * q) + 1 / (2 - 2 * x11) + 1 / (2 - 2 * x12) + 1 / (2 - 2 * x21) +
        1 / (2 - 2 * x22) + 1 / (2 - 2 * y11) + 1 / (2 - 2 * y12) + 1 / (2 - 2 * y13) + 1 / (2 - 2 * y21) +
        1 / (2 - 2 * y22) + 1 / (2 - 2 * y23) + 1 / (2 - 2 * w11) + 1 / (2 - 2 * w12) + 1 / (2 - 2 * w13) +
        1 / (2 - 2 * w21) + 1 / (2 - 2 * w22) + 1 / (2 - 2 * w23) + 1 / (2 - 2 * e12) + 1 / (2 - 2 * e13) +
        1 / (2 - 2 * e23) - 19 / 2 := by
  have tp := taylor_pair (t := p) hp0 (by linarith only [hp1])
  have tq := taylor_pair (t := q) hq0 (by linarith only [hq1])
  have tx11 := taylor_zero bx11
  have tx12 := taylor_zero bx12
  have tx21 := taylor_zero bx21
  have tx22 := taylor_zero bx22
  have ty11 := taylor_zero by11
  have ty12 := taylor_zero by12
  have ty13 := taylor_zero by13
  have ty21 := taylor_zero by21
  have ty22 := taylor_zero by22
  have ty23 := taylor_zero by23
  have tw11 := taylor_zero bw11
  have tw12 := taylor_zero bw12
  have tw13 := taylor_zero bw13
  have tw21 := taylor_zero bw21
  have tw22 := taylor_zero bw22
  have tw23 := taylor_zero bw23
  have te12 := taylor_half be12
  have te13 := taylor_half be13
  have te23 := taylor_half be23
  have Q := quad_form x11 x12 x21 x22 y11 y12 y13 y21 y22 y23 w11 w12 w13 w21 w22 w23 (e12 + 1 / 2) (e13 + 1 / 2)
    (e23 + 1 / 2)
  have zp := sq_nonneg (1 + p)
  have zq := sq_nonneg (1 + q)
  linarith only [tp, tq, tx11, tx12, tx21, tx22, ty11, ty12, ty13, ty21, ty22, ty23, tw11, tw12, tw13, tw21,
    tw22, tw23, te12, te13, te23, F1, F2, Q, hv, hc, zp, zq]

/-! ### The local theorem -/

/-- **The local theorem.** Seven unit vectors of a four-dimensional space whose penalty `locBracket` is at most
`1 / 600` have an energy of at least `19 / 2` plus one hundredth of the sum of the squares of the deviations of
their inner products from those of the minimizer. -/
theorem local_core [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 4) {a1 a2 b1 b2 c1 c2 c3 : V}
    (ha1 : ‖a1‖ = 1) (ha2 : ‖a2‖ = 1) (hb1 : ‖b1‖ = 1) (hb2 : ‖b2‖ = 1) (hc1 : ‖c1‖ = 1) (hc2 : ‖c2‖ = 1)
    (hc3 : ‖c3‖ = 1) (hbr : locBracket a1 a2 b1 b2 c1 c2 c3 ≤ 1 / 600) :
    1 / 100 * locSq a1 a2 b1 b2 c1 c2 c3 ≤ locEnergy a1 a2 b1 b2 c1 c2 c3 - 19 / 2 := by
  unfold locBracket at hbr
  unfold locSq locEnergy
  have hp0 : -1 ≤ ⟪a1, a2⟫ := by
    have := abs_real_inner_le_norm a1 a2
    rw [ha1, ha2, mul_one] at this
    exact (abs_le.1 this).1
  have hq0 : -1 ≤ ⟪b1, b2⟫ := by
    have := abs_real_inner_le_norm b1 b2
    rw [hb1, hb2, mul_one] at this
    exact (abs_le.1 this).1
  -- every deviation is small
  obtain ⟨hp1, hq1, bx11, bx12, bx21, bx22, by11, by12, by13, by21, by22, by23, bw11, bw12, bw13, bw21, bw22,
    bw23, be12, be13, be23⟩ :=
    small_of_bracket hp0 hq0 hbr
  -- the vectors of the frame and of the linear part, in terms of the inner products
  obtain ⟨n1, n2, n4⟩ := expand_norms ha1 ha2 hb1 hb2 hc1 hc2 hc3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (-(15 / 8))
  obtain ⟨_, n3, _⟩ := expand_norms ha1 ha2 hb1 hb2 hc1 hc2 hc3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (220 / 207)
  obtain ⟨g11, g22, g33, g44, g12, g13, g23, g14, g24, g34⟩ := expand_gram ha1 ha2 hb1 hb2 hc1 hc2 hc3 rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨q11, q21, q31, q41, q12, q22, q32, q42⟩ := expand_frame ha1 ha2 hb1 hb2 hc1 hc2 hc3 rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (-(15 / 8))
  -- the Gram matrix of the frame is close to the diagonal matrix with the entries `1, 1, 1, 3`
  obtain ⟨b11, b22, b33, b44, b12, b13, b23, b14, b24, b34⟩ :=
    gram_small hp0 hq0 hp1 hq1 bx11 bx12 bx21 bx22 by11 by12 by13 by21 by22 by23 bw11 bw12 bw13 bw21 bw22 bw23
      be12 be13 be23
  rw [← g11] at b11
  rw [← g22] at b22
  rw [← g33] at b33
  rw [← g44] at b44
  rw [← g12] at b12
  rw [← g13] at b13
  rw [← g23] at b23
  rw [← g14] at b14
  rw [← g24] at b24
  rw [← g34] at b34
  have F1 := frame_lower hdim b11 b22 b33 b44 b12 b13 b23 b14 b24 b34 (linM a1 a2 b1 b2)
  have F2 := frame_lower hdim b11 b22 b33 b44 b12 b13 b23 b14 b24 b34 (linP (-(15 / 8)) a1 a2 b1 b2 c1 c2 c3)
  rw [← real_inner_self_eq_norm_sq, n1, q11, q21, q31, q41] at F1
  rw [← real_inner_self_eq_norm_sq, n2, q12, q22, q32, q42] at F2
  have hv := real_inner_self_nonneg (x := linP (220 / 207) a1 a2 b1 b2 c1 c2 c3)
  rw [n3] at hv
  have hc := real_inner_self_nonneg (x := c1 + c2 + c3)
  rw [n4] at hc
  exact local_real hp0 hq0 hp1 hq1 bx11 bx12 bx21 bx22 by11 by12 by13 by21 by22 by23 bw11 bw12 bw13 bw21 bw22
    bw23 be12 be13 be23 F1 F2 hv hc

/-- info: 'S3N7.local_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms local_core

end S3N7
