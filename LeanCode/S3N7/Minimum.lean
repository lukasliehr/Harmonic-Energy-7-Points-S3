module

public import S3N7.Cover
public import S3N7.Local

/-!
# The theorem for seven points: the lower bound

`lower_and_contacts`: for seven distinct points of the unit sphere of `ℝ⁴`, given by their coordinates, the energy
is at least `19 / 2`; if it is at most `19 / 2`, a relabelling of the points has the inner products of the
minimizer (`Contacts`). The hypotheses are the statements of the seven certificates:

* `Excl specA`, `Excl specB1`, `Excl specB2`, `Excl specC2`, `Excl specC3`, `Excl specD`: every configuration of
  one of these six cells has an energy above `19 / 2`;
* `CoreBound`: in the cell c₁ the penalty is at most `50 (E - 19 / 2) + 1 / 600`.

The proof: a configuration with energy at most `19 / 2` is separated (`separation`), has a chain labelling
(`exists_chain`), and this labelling lies in one of the seven cells (`cover`). Six cells are excluded. In the
cell c₁ the penalty is at most `1 / 600`, so the local theorem applies (`local_core`): the energy is at least
`19 / 2` plus one hundredth of `dev`, the sum of the squares of the deviations of the inner products from those of
the minimizer. Hence the energy is `19 / 2` and all deviations vanish.
-/

@[expose] public section

namespace S3N7

open Finset

/-- The inner product of two points of the minimizer with the classes `a`, `b`: the classes `0` and `1` are the
two antipodal pairs, the class `2` is the triangle. -/
noncomputable def gC (a b : ℕ) : ℝ := if a = b then (if a = 2 then -1 / 2 else -1) else 0

theorem gC_comm (a b : ℕ) : gC a b = gC b a := by
  unfold gC
  by_cases h : a = b
  · rw [h]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- The sum of the squares of the deviations of the inner products from those of the minimizer. -/
noncomputable def dev (z : Fin 7 → E4) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
    (inner ℝ (z i) (z j) - gC (clOf specC1.cls i) (clOf specC1.cls j)) ^ 2

/-- The labelled configuration has the inner products of the minimizer: `-1` for the pairs `(0, 1)` and
`(2, 3)`, `-1 / 2` for the pairs of the points `4, 5, 6`, and `0` for all other pairs. -/
def Contacts (z : Fin 7 → E4) : Prop :=
  ∀ i j : Fin 7, i ≠ j → inner ℝ (z i) (z j) = gC (clOf specC1.cls i) (clOf specC1.cls j)

theorem Contacts.val {z : Fin 7 → E4} (h : Contacts z) (i j : Fin 7) (hij : i ≠ j) {a b : ℕ}
    (ha : clOf specC1.cls i = a) (hb : clOf specC1.cls j = b) : inner ℝ (z i) (z j) = gC a b := by
  rw [← ha, ← hb]
  exact h i j hij

/-! ## The sums over the pairs, written out -/

theorem cl_vals : clOf specC1.cls (0 : Fin 7) = 0 ∧ clOf specC1.cls (1 : Fin 7) = 0
    ∧ clOf specC1.cls (2 : Fin 7) = 1 ∧ clOf specC1.cls (3 : Fin 7) = 1 ∧ clOf specC1.cls (4 : Fin 7) = 2
    ∧ clOf specC1.cls (5 : Fin 7) = 2 ∧ clOf specC1.cls (6 : Fin 7) = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem energyE_eq_loc (z : Fin 7 → E4) (hu : ∀ i, ‖z i‖ = 1) :
    energyE z = locEnergy (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) := by
  rw [energyE_eq_pot z hu, sum_pairs7]
  unfold locEnergy pot
  ring

theorem bracket_eq_loc (z : Fin 7 → E4) : bracket z = locBracket (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := cl_vals
  unfold bracket
  rw [sum_pairs7, c0, c1, c2, c3, c4, c5, c6]
  have e00 : ∀ w : ℝ, penC1 0 0 w = 1 + w := fun w => by simp [penC1]
  have e11 : ∀ w : ℝ, penC1 1 1 w = 1 + w := fun w => by simp [penC1]
  have e22 : ∀ w : ℝ, penC1 2 2 w = (w + 1 / 2) ^ 2 := fun w => by simp [penC1]
  have e01 : ∀ w : ℝ, penC1 0 1 w = w ^ 2 := fun w => by simp [penC1]
  have e02 : ∀ w : ℝ, penC1 0 2 w = w ^ 2 := fun w => by simp [penC1]
  have e12 : ∀ w : ℝ, penC1 1 2 w = w ^ 2 := fun w => by simp [penC1]
  rw [e00, e11]
  simp only [e22, e01, e02, e12]
  unfold locBracket
  ring

theorem dev_eq_loc (z : Fin 7 → E4) : dev z = locSq (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := cl_vals
  unfold dev
  rw [sum_pairs7, c0, c1, c2, c3, c4, c5, c6]
  have e00 : gC 0 0 = -1 := by simp [gC]
  have e11 : gC 1 1 = -1 := by simp [gC]
  have e22 : gC 2 2 = -1 / 2 := by simp [gC]
  have e01 : gC 0 1 = 0 := by simp [gC]
  have e02 : gC 0 2 = 0 := by simp [gC]
  have e12 : gC 1 2 = 0 := by simp [gC]
  rw [e00, e11, e22, e01, e02, e12]
  unfold locSq
  ring

/-! ## The local theorem for a labelled configuration -/

/-- **The local theorem.** If the penalty of the cell c₁ is at most `1 / 600`, the energy is at least `19 / 2`
plus one hundredth of the sum of the squares of the deviations. -/
theorem local_bound {z : Fin 7 → E4} (hu : ∀ i, ‖z i‖ = 1) (hbr : bracket z ≤ 1 / 600) :
    1 / 100 * dev z ≤ energyE z - 19 / 2 := by
  rw [dev_eq_loc, energyE_eq_loc z hu]
  rw [bracket_eq_loc] at hbr
  exact local_core finrank_euclideanSpace_fin (hu 0) (hu 1) (hu 2) (hu 3) (hu 4) (hu 5) (hu 6) hbr

theorem dev_nonneg (z : Fin 7 → E4) : 0 ≤ dev z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- If the deviations vanish, the configuration has the inner products of the minimizer. -/
theorem contacts_of_dev {z : Fin 7 → E4} (h : dev z ≤ 0) : Contacts z := by
  have key : ∀ i j : Fin 7, i < j →
      inner ℝ (z i) (z j) = gC (clOf specC1.cls i) (clOf specC1.cls j) := by
    intro i j hij
    have h1 : (inner ℝ (z i) (z j) - gC (clOf specC1.cls i) (clOf specC1.cls j)) ^ 2
        ≤ ∑ j' ∈ univ.filter (fun j' => i < j'),
          (inner ℝ (z i) (z j') - gC (clOf specC1.cls i) (clOf specC1.cls j')) ^ 2 :=
      Finset.single_le_sum
        (f := fun j' => (inner ℝ (z i) (z j') - gC (clOf specC1.cls i) (clOf specC1.cls j')) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_filter.2 ⟨mem_univ j, hij⟩)
    have h2 : ∑ j' ∈ univ.filter (fun j' => i < j'),
        (inner ℝ (z i) (z j') - gC (clOf specC1.cls i) (clOf specC1.cls j')) ^ 2 ≤ dev z :=
      Finset.single_le_sum
        (f := fun i' => ∑ j' ∈ univ.filter (fun j' => i' < j'),
          (inner ℝ (z i') (z j') - gC (clOf specC1.cls i') (clOf specC1.cls j')) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
    have h3 : (inner ℝ (z i) (z j) - gC (clOf specC1.cls i) (clOf specC1.cls j)) ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have h4 := (pow_eq_zero_iff two_ne_zero).1 h3
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact key i j h'
  · rw [real_inner_comm, gC_comm]
    exact key j i h'

/-! ## The lower bound -/

/-- **The lower bound, with the inner products of the minimizer in the case of equality.** -/
theorem lower_and_contacts (hA : Excl specA) (hB1 : Excl specB1) (hB2 : Excl specB2) (hC2 : Excl specC2)
    (hC3 : Excl specC3) (hD : Excl specD) (hC1 : CoreBound) {x : Fin 7 → Fin 4 → ℝ} (hx : OnSphere x)
    (hinj : Function.Injective x) :
    19 / 2 ≤ energy x ∧ (energy x ≤ 19 / 2 → ∃ μ : Equiv.Perm (Fin 7), Contacts (pt x ∘ μ)) := by
  rw [energy_eq]
  have hu := (onSphere_iff x).1 hx
  have hi := (injective_pt x).2 hinj
  by_cases hE : energyE (pt x) ≤ 19 / 2
  · have hs := separated_of_energy hu hi hE
    obtain ⟨σ, hc⟩ := exists_chain (pt x) 3 le_rfl
    have huy : ∀ i, ‖(pt x ∘ σ) i‖ = 1 := fun i => hu (σ i)
    have hsy : Separated (pt x ∘ σ) := fun i j hij => hs (σ i) (σ j) (σ.injective.ne hij)
    have ey : energyE (pt x ∘ σ) = energyE (pt x) := energyE_comp_perm (pt x) σ
    have excl : ∀ S, Excl S → InSpec S (pt x ∘ σ) → False := by
      intro S hS hin
      have := hS (pt x ∘ σ) huy hin
      rw [ey] at this
      linarith
    rcases cover huy hsy hc with h | h | h | h | h | h | h
    · exact (excl specA hA h).elim
    · exact (excl specB1 hB1 h).elim
    · exact (excl specB2 hB2 h).elim
    · have hb := hC1 (pt x ∘ σ) huy h
      rw [ey] at hb
      have hl := local_bound huy (by linarith)
      rw [ey] at hl
      have hd := dev_nonneg (pt x ∘ σ)
      exact ⟨by linarith, fun _ => ⟨σ, contacts_of_dev (by linarith)⟩⟩
    · exact (excl specC2 hC2 h).elim
    · exact (excl specC3 hC3 h).elim
    · exact (excl specD hD h).elim
  · rw [not_le] at hE
    exact ⟨le_of_lt hE, fun hle => absurd hle (not_le.2 hE)⟩

/-- info: 'S3N7.lower_and_contacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lower_and_contacts

end S3N7
