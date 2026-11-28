module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import S3N7.Statement
public import S3N7.Separation

/-!
# The theorem for seven points: configurations in Euclidean space

The statement of the theorem (`S3N7/Statement.lean`) uses coordinates. The theorems of the certificates use
seven points of `EuclideanSpace ℝ (Fin 4)` and the energy `∑ i < j, 1 / ‖x i - x j‖ ^ 2`. This file relates the
two.

* `energy_eq`, `onSphere_iff`, `injective_pt`: the bridge;
* `energyE_comp_perm`: the energy does not depend on the labelling of the points;
* `sum_pairs7`, `forall_fin7`: a sum over the pairs `i < j` of seven labels, and a statement on seven labels,
  written out;
* `exists_min_pair`: a pair of a set of labels with the smallest inner product;
* `Separated`, `separated_of_energy`: in a configuration with energy at most `19 / 2` all inner products are
  below `37 / 100` (from the certificate of the separation).
-/

@[expose] public section

namespace S3N7

open Finset

/-- The harmonic energy of seven points of `ℝ⁴`, in the form of the theorems of the certificates. -/
noncomputable def energyE (x : Fin 7 → EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ i, ∑ j ∈ univ.filter (fun j => i < j), 1 / ‖x i - x j‖ ^ 2

/-- The points of Euclidean space with the coordinates of a configuration. -/
noncomputable def pt (x : Fin 7 → Fin 4 → ℝ) (i : Fin 7) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (x i)

theorem norm_pt_sub_sq (x : Fin 7 → Fin 4 → ℝ) (i j : Fin 7) :
    ‖pt x i - pt x j‖ ^ 2 = ∑ k, (x i k - x j k) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem norm_pt_sq (x : Fin 7 → Fin 4 → ℝ) (i : Fin 7) : ‖pt x i‖ ^ 2 = ∑ k, x i k ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- The energy of the statement is the energy of the points of Euclidean space. -/
theorem energy_eq (x : Fin 7 → Fin 4 → ℝ) : energy x = energyE (pt x) := by
  unfold energy energyE
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [norm_pt_sub_sq]

theorem norm_eq_one_iff_sq {E : Type*} [SeminormedAddCommGroup E] (v : E) : ‖v‖ = 1 ↔ ‖v‖ ^ 2 = 1 := by
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have h0 := norm_nonneg v
    nlinarith [sq_nonneg (‖v‖ - 1)]

theorem onSphere_iff (x : Fin 7 → Fin 4 → ℝ) : OnSphere x ↔ ∀ i, ‖pt x i‖ = 1 := by
  unfold OnSphere
  refine forall_congr' fun i => ?_
  rw [norm_eq_one_iff_sq, norm_pt_sq]

theorem injective_pt (x : Fin 7 → Fin 4 → ℝ) : Function.Injective (pt x) ↔ Function.Injective x := by
  constructor
  · intro h i j hij
    exact h (by unfold pt; rw [hij])
  · intro h i j hij
    exact h (WithLp.toLp_injective 2 hij)

/-! ## The energy does not depend on the labelling -/

/-- A symmetric function of two labels that vanishes on the diagonal: the sum over all ordered pairs is twice the
sum over the pairs `i < j`. -/
theorem sum_all_eq (F : Fin 7 → Fin 7 → ℝ) (hsym : ∀ i j, F i j = F j i) (hd : ∀ i, F i i = 0) :
    ∑ i, ∑ j, F i j = 2 * ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j := by
  have split : ∀ i : Fin 7, ∑ j, F i j
      = ∑ j ∈ univ.filter (fun j => i < j), F i j + ∑ j ∈ univ.filter (fun j => j < i), F i j := by
    intro i
    have h1 := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin 7)) (fun j => i < j) (fun j => F i j)
    have hset : univ.filter (fun j => ¬ i < j) = insert i (univ.filter (fun j => j < i)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, not_lt]
      constructor
      · intro h
        rcases lt_or_eq_of_le h with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact le_of_eq h
        · exact le_of_lt h
    have h2 : ∑ j ∈ univ.filter (fun j => ¬ i < j), F i j = ∑ j ∈ univ.filter (fun j => j < i), F i j := by
      rw [hset, Finset.sum_insert (by simp), hd, zero_add]
    rw [← h1, h2]
  have swap : ∑ i, ∑ j ∈ univ.filter (fun j => j < i), F i j
      = ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j := by
    rw [Finset.sum_comm' (s' := fun j => univ.filter (fun i => j < i)) (t' := univ)]
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsym b a
    · intro a b
      simp
  rw [Finset.sum_congr rfl fun i _ => split i, Finset.sum_add_distrib, swap]
  ring

theorem energyE_eq_half (x : Fin 7 → EuclideanSpace ℝ (Fin 4)) :
    energyE x = 1 / 2 * ∑ i, ∑ j, 1 / ‖x i - x j‖ ^ 2 := by
  rw [sum_all_eq (fun i j => 1 / ‖x i - x j‖ ^ 2) (fun i j => by rw [norm_sub_rev]) (fun i => by simp)]
  unfold energyE
  ring

/-- **The energy does not depend on the labelling of the points.** -/
theorem energyE_comp_perm (x : Fin 7 → EuclideanSpace ℝ (Fin 4)) (σ : Equiv.Perm (Fin 7)) :
    energyE (x ∘ σ) = energyE x := by
  rw [energyE_eq_half, energyE_eq_half]
  congr 1
  calc ∑ i, ∑ j, 1 / ‖x (σ i) - x (σ j)‖ ^ 2
      = ∑ i, ∑ j, 1 / ‖x (σ i) - x j‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => 1 / ‖x (σ i) - x j‖ ^ 2)
    _ = ∑ i, ∑ j, 1 / ‖x i - x j‖ ^ 2 := Equiv.sum_comp σ (fun i => ∑ j, 1 / ‖x i - x j‖ ^ 2)

/-! ## Seven labels -/

/-- The sum over the pairs `i < j` of seven labels, written out. -/
theorem sum_pairs7 (F : Fin 7 → Fin 7 → ℝ) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), F i j
      = F 0 1 + F 0 2 + F 0 3 + F 0 4 + F 0 5 + F 0 6 + F 1 2 + F 1 3 + F 1 4 + F 1 5 + F 1 6 + F 2 3 + F 2 4
        + F 2 5 + F 2 6 + F 3 4 + F 3 5 + F 3 6 + F 4 5 + F 4 6 + F 5 6 := by
  simp only [Finset.sum_filter, Fin.sum_univ_seven]
  simp +decide only [if_true, if_false, add_zero, zero_add]
  ring

/-- The same for a function of the natural numbers. -/
theorem sum_pairs7_nat (g : ℕ → ℕ → ℝ) :
    ∑ i : Fin 7, ∑ j ∈ univ.filter (fun j => i < j), g i.val j.val
      = g 0 1 + g 0 2 + g 0 3 + g 0 4 + g 0 5 + g 0 6 + g 1 2 + g 1 3 + g 1 4 + g 1 5 + g 1 6 + g 2 3 + g 2 4
        + g 2 5 + g 2 6 + g 3 4 + g 3 5 + g 3 6 + g 4 5 + g 4 6 + g 5 6 :=
  sum_pairs7 (fun i j => g i.val j.val)

/-- A statement on seven labels. -/
theorem forall_fin7 {P : Fin 7 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
    (h6 : P 6) : ∀ p, P p := by
  intro p
  fin_cases p
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-! ## Separated configurations -/

/-- A pair of distinct labels of a set with at least two elements whose inner product is minimal among the pairs
of the set. -/
theorem exists_min_pair (x : Fin 7 → EuclideanSpace ℝ (Fin 4)) (S : Finset (Fin 7)) (hS : 1 < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
      ∀ i' ∈ S, ∀ j' ∈ S, i' ≠ j' → inner ℝ (x i) (x j) ≤ inner ℝ (x i') (x j') := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hS
  have hne : ((S ×ˢ S).filter fun p : Fin 7 × Fin 7 => p.1 ≠ p.2).Nonempty :=
    ⟨(a, b), by simp [ha, hb, hab]⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun p : Fin 7 × Fin 7 => inner ℝ (x p.1) (x p.2)) hne
  simp only [mem_filter, mem_product] at hp
  refine ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2, fun i' hi' j' hj' hij' => ?_⟩
  exact hmin (i', j') (by simp [hi', hj', hij'])

/-- A configuration is separated if all inner products of distinct points are below `37 / 100`. -/
def Separated (x : Fin 7 → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∀ i j, i ≠ j → inner ℝ (x i) (x j) < (37 : ℝ) / 100

/-- **A configuration with energy at most `19 / 2` is separated.** -/
theorem separated_of_energy {x : Fin 7 → EuclideanSpace ℝ (Fin 4)} (hu : ∀ i, ‖x i‖ = 1)
    (hx : Function.Injective x) (hE : energyE x ≤ 19 / 2) : Separated x :=
  fun _ _ hij => separation hu hx hE hij

/-- info: 'S3N7.energyE_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms energyE_comp_perm

end S3N7
