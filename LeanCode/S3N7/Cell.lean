module

public import S3N7.Typed

/-!
# The bound of a certificate for labelled configurations of seven points

`CellBound C cls`: for seven unit vectors of `ℝ⁴` whose labels `0, …, 6` have the classes `cls` and whose inner
products lie in the intervals of their pair classes,

  `tripZ C cls 7 / 2 ^ 40 ≤ 6 * ∑ i < j, (pot ⟪x i, x j⟫ - penalty)`.

The number `tripZ C cls 7` is the sum of the constants of the patterns over the triples of distinct labels; the
kernel computes it. `cellBound_of` derives the statement from the general tests of the certificate and from the
inequalities of its patterns (`S3N7.cell_bound`).
-/

@[expose] public section

namespace S3N7

open Finset

/-- The class of a label. -/
def clOf (cls : List ℕ) (i : Fin 7) : ℕ := nthD 0 cls i.val

/-- The bound of a certificate for the labelled configurations of its cell. -/
def CellBound (C : Cert) (cls : List ℕ) : Prop :=
  ∀ x : Fin 7 → E4, (∀ i, ‖x i‖ = 1) →
    (∀ i j, i ≠ j → InIv C (clOf cls i) (clOf cls j) (inner ℝ (x i) (x j))) →
    (tripZ C cls 7 : ℝ) / 2 ^ 40 ≤ 6 * ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
      (pot (inner ℝ (x i) (x j)) - penR C (clOf cls i) (clOf cls j) (inner ℝ (x i) (x j)))

theorem cellBound_of (C : Cert) (cls : List ℕ) (hC : certOk C = true) (hlt : ∀ k : Fin 7, clOf cls k < C.nc)
    (hmono : ∀ i j : Fin 7, i ≤ j → clOf cls i ≤ clOf cls j)
    (hsz : ∀ c, c < C.nc → C.size c = (univ.filter (fun k : Fin 7 => clOf cls k = c)).card)
    (hS : ∀ i j k : Fin 7, i < j → j < k → SlackHolds C (clOf cls i) (clOf cls j) (clOf cls k)) :
    CellBound C cls := by
  intro x hx hI
  rw [← tripZ_eq C cls 7 (clOf cls) (fun _ => rfl)]
  exact cell_bound C hC (clOf cls) hlt hmono hsz hS x hx hI

/-- info: 'S3N7.cellBound_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cellBound_of

end S3N7
