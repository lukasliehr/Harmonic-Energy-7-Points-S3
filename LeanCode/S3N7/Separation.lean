module

public import CAP.Schema.LP.Sphere3

/-!
# Separation: a configuration with two close points has an energy above `19 / 2`

The certificate of the linear programming bound (the file `LP_N7.json` of the computer-assisted proof): with the
Chebyshev polynomials `U k` of the second kind, let

  `g = g0 U 0 + g1 U 1 + g2 U 2`,
  `g0 = 4777083519081033 / 8589934592000000`, `g1 = 523592819989 / 2 ^ 41`, `g2 = 5843852299 / (3 * 2 ^ 35)`,
  `χ = 17 / 200`,   `T = 37 / 100`.

* `sep_h_nonneg`: `h (t) = 1 - (2 - 2 t) g (t) ≥ 0` on `[-1, 1]`. The polynomial has degree three and the minimum
  `1.9 · 10⁻⁶` on this interval. The proof writes it as `(1 + t) A (t) + (1 - t) B (t)` with two positive definite
  quadratic forms `A`, `B` in `(1, t)` with rational coefficients; `ring` verifies the identity.
* `sep_hchi_nonneg`: `h_χ (t) = 1 - (2 - 2 t) (g (t) + χ) ≥ 0` on `[T, 1]`: its four Bernstein coefficients on this
  interval are positive.
* `separation_bound`: seven distinct points of the unit sphere of `ℝ⁴` with a pair of inner product at least `T`
  have the energy at least `326474145631289897 / 34359738368000000 = 9.5016…`.
* `separation`: if the energy is at most `19 / 2`, then all inner products of distinct points are below `T`.

The schema theorem is `CAP.LP.lp_marked`.
-/

@[expose] public section

namespace S3N7

open Finset

/-- The polynomial `g` of the separation certificate. -/
noncomputable def sepG (t : ℝ) : ℝ :=
  CAP.LP.gpoly (4777083519081033 / 8589934592000000) (523592819989 / 2199023255552) (5843852299 / 103079215104) 0 t

/-- The number `χ` of the separation certificate. -/
noncomputable def sepChi : ℝ := 17 / 200

/-- `h ≥ 0` on `[-1, 1]`. -/
theorem sep_h_nonneg {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : 0 ≤ 1 - (2 - 2 * t) * sepG t := by
  have key : 1 - (2 - 2 * t) * sepG t
      = (1 + t) * (113327 / 100000000 * (1 + 2266157 / 113327 * t) ^ 2 + 275368359 / 708293750000 * t ^ 2)
        + (1 - t) * (308318607181 / 322122547200000000 * (1 + 340591324833 / 1233274428724 * t) ^ 2
          + 1408334769615950322467519 / 1589062001508798903091200000000 * t ^ 2) := by
    unfold sepG CAP.LP.gpoly
    ring
  rw [key]
  have ha : (0 : ℝ) ≤ 1 + t := by linarith
  have hb : (0 : ℝ) ≤ 1 - t := by linarith
  positivity

/-- A polynomial of degree three with nonnegative Bernstein coefficients is nonnegative. -/
theorem bernstein3_nonneg {b0 b1 b2 b3 a b : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ b0 * b ^ 3 + 3 * b1 * a * b ^ 2 + 3 * b2 * a ^ 2 * b + b3 * a ^ 3 := by
  positivity

/-- `h_χ ≥ 0` on `[T, 1]`. -/
theorem sep_hchi_nonneg {t : ℝ} (h1 : 37 / 100 ≤ t) (h2 : t ≤ 1) : 0 ≤ 1 - (2 - 2 * t) * (sepG t + sepChi) := by
  have ha : (0 : ℝ) ≤ 100 * t - 37 := by linarith
  have hb : (0 : ℝ) ≤ 100 - 100 * t := by linarith
  have key : 3435973836800000000 * 63 ^ 3 * (1 - (2 - 2 * t) * (sepG t + sepChi))
      = 8559524403244193 * (100 - 100 * t) ^ 3
        + 3 * 565518528099972287 * (100 * t - 37) * (100 - 100 * t) ^ 2
        + 3 * 1578102166827063956 * (100 * t - 37) ^ 2 * (100 - 100 * t)
        + 3435973836800000000 * (100 * t - 37) ^ 3 := by
    unfold sepG sepChi CAP.LP.gpoly
    ring
  have h : 0 ≤ 3435973836800000000 * 63 ^ 3 * (1 - (2 - 2 * t) * (sepG t + sepChi)) := by
    rw [key]
    exact bernstein3_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb
  exact nonneg_of_mul_nonneg_right h (by norm_num)

/-- **The bound of the separation certificate.** -/
theorem separation_bound {x : Fin 7 → EuclideanSpace ℝ (Fin 4)} (hu : ∀ i, ‖x i‖ = 1) (hx : Function.Injective x)
    {i j : Fin 7} (hij : i ≠ j) (h : (37 : ℝ) / 100 ≤ inner ℝ (x i) (x j)) :
    (326474145631289897 : ℝ) / 34359738368000000 ≤ ∑ i, ∑ j ∈ univ.filter (fun j => i < j), 1 / ‖x i - x j‖ ^ 2 := by
  have hb := CAP.LP.lp_marked x hu hx (g0 := 4777083519081033 / 8589934592000000)
    (g1 := 523592819989 / 2199023255552) (g2 := 5843852299 / 103079215104) (g3 := 0) (χ := sepChi) (T := 37 / 100)
    (by norm_num) (by norm_num) (by norm_num) (fun t h1 h2 => sep_h_nonneg h1 h2)
    (fun t h1 h2 => sep_hchi_nonneg h1 h2) hij h
  have e : (((7 : ℕ) : ℝ) ^ 2 * (4777083519081033 / 8589934592000000)
      - ((7 : ℕ) : ℝ) * CAP.LP.gpoly (4777083519081033 / 8589934592000000) (523592819989 / 2199023255552)
          (5843852299 / 103079215104) 0 1) / 2 + sepChi = 326474145631289897 / 34359738368000000 := by
    rw [CAP.LP.gpoly_one]
    unfold sepChi
    norm_num
  rw [e] at hb
  exact hb

/-- **Separation.** If the energy of seven distinct points of the unit sphere of `ℝ⁴` is at most `19 / 2`,
then the inner product of every two distinct points is below `37 / 100`. -/
theorem separation {x : Fin 7 → EuclideanSpace ℝ (Fin 4)} (hu : ∀ i, ‖x i‖ = 1) (hx : Function.Injective x)
    (hE : ∑ i, ∑ j ∈ univ.filter (fun j => i < j), 1 / ‖x i - x j‖ ^ 2 ≤ (19 : ℝ) / 2) {i j : Fin 7} (hij : i ≠ j) :
    inner ℝ (x i) (x j) < (37 : ℝ) / 100 := by
  by_contra hcon
  have h := separation_bound hu hx hij (not_lt.mp hcon)
  have hlt : (19 : ℝ) / 2 < 326474145631289897 / 34359738368000000 := by norm_num
  linarith

/-- info: 'S3N7.separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms S3N7.separation

end S3N7
