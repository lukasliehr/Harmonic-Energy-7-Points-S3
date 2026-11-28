module

public import S3N7.Basic

/-!
# The theorem for seven points: the configuration `Cstar`

`Cstar` consists of the points `±e₁`, `±e₂` and of the vertices of an equilateral triangle in the plane of the
last two coordinates. This file proves the first statement of the theorem:

* `Cstar_eq`: the coordinates with the values `cos 120° = cos 240° = -1 / 2`, `sin 120° = √3 / 2`,
  `sin 240° = -√3 / 2` (`CstarN`);
* `onSphere_Cstar`: the points lie on the unit sphere;
* `dist_CstarN`: the squared distance of two points: `4` for the two antipodal pairs, `3` for two vertices of the
  triangle, and `2` otherwise;
* `injective_Cstar`: the points are distinct;
* `energy_Cstar`: the energy is `2 / 4 + 3 / 3 + 16 / 2 = 19 / 2`.
-/

@[expose] public section

namespace S3N7

open Real

theorem sqrt3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem cos_120 : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

theorem sin_120 : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem cos_240 : cos (2 * π * 2 / 3) = -1 / 2 := by
  rw [show 2 * π * 2 / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  norm_num

theorem sin_240 : sin (2 * π * 2 / 3) = -(√3 / 2) := by
  rw [show 2 * π * 2 / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]

/-- The coordinates of the points of `Cstar`, for a natural index. -/
noncomputable def CstarN (n : ℕ) : Fin 4 → ℝ :=
  if n = 0 then ![1, 0, 0, 0]
  else if n = 1 then ![-1, 0, 0, 0]
  else if n = 2 then ![0, 1, 0, 0]
  else if n = 3 then ![0, -1, 0, 0]
  else if n = 4 then ![0, 0, 1, 0]
  else if n = 5 then ![0, 0, -1 / 2, √3 / 2]
  else ![0, 0, -1 / 2, -(√3 / 2)]

theorem Cstar_eq (n : Fin 7) : Cstar n = CstarN n.val := by
  obtain ⟨n, hn⟩ := n
  unfold Cstar CstarN
  interval_cases n <;> simp [cos_120, sin_120, cos_240, sin_240]

/-- The squared distances of the points of `Cstar`. -/
noncomputable def dC (i j : ℕ) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 4 else if 4 ≤ i then 3 else 2

theorem dist_CstarN : ∀ i j : ℕ, i < j → j < 7 → ∑ k, (CstarN i k - CstarN j k) ^ 2 = dC i j := by
  intro i j hij hj
  have h3 := sqrt3_sq
  interval_cases j <;> interval_cases i <;>
    first
    | omega
    | (simp [CstarN, dC, Fin.sum_univ_four] <;> (try norm_num [h3]) <;> nlinarith [h3])

theorem dC_pos : ∀ i j : ℕ, 0 < dC i j := by
  intro i j
  unfold dC
  split_ifs <;> norm_num

/-- **The points of `Cstar` lie on the unit sphere.** -/
theorem onSphere_Cstar : OnSphere Cstar := by
  intro i
  rw [Cstar_eq]
  have hi := i.isLt
  have h3 := sqrt3_sq
  obtain ⟨n, hn⟩ : ∃ n, n = i.val := ⟨_, rfl⟩
  rw [← hn] at hi ⊢
  interval_cases n <;> simp [CstarN, Fin.sum_univ_four] <;> (try norm_num [h3]) <;> nlinarith [h3]

/-- **The points of `Cstar` are distinct.** -/
theorem injective_Cstar : Function.Injective Cstar := by
  intro i j hij
  by_contra hne
  have key : ∀ a b : Fin 7, a < b → Cstar a ≠ Cstar b := by
    intro a b hab e
    have h1 := dist_CstarN a.val b.val hab b.isLt
    rw [← Cstar_eq, ← Cstar_eq, e] at h1
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at h1
    linarith [dC_pos a.val b.val]
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i j h hij
  · exact key j i h hij.symm

/-- **The energy of `Cstar` is `19 / 2`.** -/
theorem energy_Cstar : energy Cstar = 19 / 2 := by
  unfold energy
  have e2 : ∑ i : Fin 7, ∑ j with i < j, 1 / ∑ k, (Cstar i k - Cstar j k) ^ 2
      = ∑ i : Fin 7, ∑ j ∈ Finset.univ.filter (fun j : Fin 7 => i < j), 1 / dC i.val j.val :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
      rw [Cstar_eq, Cstar_eq, dist_CstarN i.val j.val (Finset.mem_filter.1 hj).2 j.isLt]
  rw [e2, sum_pairs7_nat (fun i j => 1 / dC i j)]
  norm_num [dC]

/-- info: 'S3N7.energy_Cstar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms energy_Cstar

end S3N7
