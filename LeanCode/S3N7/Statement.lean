module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The harmonic energy of seven points on the three-sphere: the statement

This file contains the statement of the theorem and nothing else. It uses the real numbers, finite
sums, the cosine and the orthogonal group of Mathlib, and no file of the library `CAP`.

**The configuration.** The configuration `Cstar` consists of the four points `(±1, 0, 0, 0)` and
`(0, ±1, 0, 0)`, a square on a great circle, and of the three points
`(0, 0, cos (2 π k / 3), sin (2 π k / 3))`, `k = 0, 1, 2`, an equilateral triangle on the great circle of
the orthogonal plane.

**The theorem** (`Harmonic7`). The seven points of `Cstar` are distinct points of the unit sphere of
`ℝ⁴`, and `energy Cstar = 19 / 2`. Every configuration `x` of seven distinct points of the unit sphere
satisfies `19 / 2 ≤ energy x`, and if equality holds, then `x` arises from `Cstar` by an orthogonal map
and a relabelling of the points. Here `energy x = ∑_{i < j} 1 / |x i - x j|²` is the harmonic energy.

The hypothesis that the points of `x` are distinct is needed in this form: for two equal points
Lean evaluates `1 / 0` to `0`, whereas the energy of such a configuration is infinite.
-/

@[expose] public section

namespace S3N7

open Finset

/-- The harmonic energy of `N` points of `ℝ⁴` that are given by their coordinates. -/
noncomputable def energy {N : ℕ} (x : Fin N → Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j with i < j, 1 / ∑ k, (x i k - x j k) ^ 2

/-- All points lie on the unit sphere. -/
def OnSphere {N : ℕ} (x : Fin N → Fin 4 → ℝ) : Prop := ∀ i, ∑ k, x i k ^ 2 = 1

/-- The configuration `y` arises from `x` by an orthogonal map and a relabelling of the points. -/
def Congruent {N : ℕ} (x y : Fin N → Fin 4 → ℝ) : Prop :=
  ∃ U ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∃ σ : Equiv.Perm (Fin N), ∀ i, y i = U.mulVec (x (σ i))

/-- **The square with the orthogonal equilateral triangle.** The points `0, …, 3` are `e₁`, `-e₁`, `e₂`,
`-e₂`, the points `4, 5, 6` are the vertices of the triangle in the plane of `e₃`, `e₄`. -/
noncomputable def Cstar (n : Fin 7) : Fin 4 → ℝ :=
  if n.val = 0 then ![1, 0, 0, 0]
  else if n.val = 1 then ![-1, 0, 0, 0]
  else if n.val = 2 then ![0, 1, 0, 0]
  else if n.val = 3 then ![0, -1, 0, 0]
  else ![0, 0, Real.cos (2 * Real.pi * (n.val - 4 : ℕ) / 3), Real.sin (2 * Real.pi * (n.val - 4 : ℕ) / 3)]

/-- **The theorem for seven points on the three-sphere**, as a proposition: the square with the
orthogonal equilateral triangle is the unique minimizer of the harmonic energy of seven points on the
unit sphere of `ℝ⁴`, up to orthogonal maps and relabelling, and the minimum is `19 / 2`. -/
def Harmonic7 : Prop :=
  OnSphere Cstar ∧ Function.Injective Cstar ∧ energy Cstar = 19 / 2 ∧
    ∀ x : Fin 7 → Fin 4 → ℝ, OnSphere x → Function.Injective x →
      19 / 2 ≤ energy x ∧ (energy x = 19 / 2 → Congruent Cstar x)

end S3N7
