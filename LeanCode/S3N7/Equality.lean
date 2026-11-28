module

public import S3N7.Minimum
public import S3N7.Cstar

/-!
# The theorem for seven points: the case of equality and the theorem

`congruent_of_contacts` (rigidity): a configuration of seven points of the unit sphere whose relabelling has the
inner products of the minimizer (`S3N7.Contacts`) arises from `Cstar` by an orthogonal map and a relabelling.
The proof: the pairs `(0, 1)` and `(2, 3)` are antipodal; the points `0`, `2`, `4` are orthonormal, and with
`f = (2 √3 / 3) (z₅ + z₄ / 2)` they form an orthonormal basis `b`. In this basis `z₅ = -z₄ / 2 + (√3 / 2) f`, and
`z₆ = -z₄ - z₅` because `|z₄ + z₅ + z₆|² = 3 + 2 (-3 / 2) = 0`. So the coordinates of the points in the basis `b`
are those of `Cstar`, and the matrix of `b` in the standard basis is orthogonal and maps the points of `Cstar` to
the points of the configuration.

`harmonic7_of`: the theorem `S3N7.Harmonic7`, given the seven statements of the certificates.
-/

@[expose] public section

namespace S3N7

open Real

theorem Cstar_zero : Cstar 0 = ![1, 0, 0, 0] := Cstar_eq 0
theorem Cstar_one : Cstar 1 = ![-1, 0, 0, 0] := Cstar_eq 1
theorem Cstar_two : Cstar 2 = ![0, 1, 0, 0] := Cstar_eq 2
theorem Cstar_three : Cstar 3 = ![0, -1, 0, 0] := Cstar_eq 3
theorem Cstar_four : Cstar 4 = ![0, 0, 1, 0] := Cstar_eq 4
theorem Cstar_five : Cstar 5 = ![0, 0, -1 / 2, √3 / 2] := Cstar_eq 5
theorem Cstar_six : Cstar 6 = ![0, 0, -1 / 2, -(√3 / 2)] := Cstar_eq 6

/-- **Rigidity.** A configuration of seven points of the unit sphere with a relabelling that has the inner
products of the minimizer arises from `Cstar` by an orthogonal map and a relabelling. -/
theorem congruent_of_contacts {x : Fin 7 → Fin 4 → ℝ} (hx : OnSphere x) {μ : Equiv.Perm (Fin 7)}
    (hK : Contacts (pt x ∘ μ)) : Congruent Cstar x := by
  obtain ⟨z, hz⟩ : ∃ z : Fin 7 → E4, z = pt x ∘ μ := ⟨_, rfl⟩
  rw [← hz] at hK
  have hu : ∀ p, ‖z p‖ = 1 := fun p => by
    rw [hz]
    exact (onSphere_iff x).1 hx (μ p)
  have hself : ∀ p, inner ℝ (z p) (z p) = 1 := fun p => by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  -- the inner products
  have t01 : inner ℝ (z 0) (z 1) = -1 := by
    rw [hK.val 0 1 (by decide) (a := 0) (b := 0) rfl rfl]
    simp [gC]
  have t23 : inner ℝ (z 2) (z 3) = -1 := by
    rw [hK.val 2 3 (by decide) (a := 1) (b := 1) rfl rfl]
    simp [gC]
  have t02 : inner ℝ (z 0) (z 2) = 0 := by
    rw [hK.val 0 2 (by decide) (a := 0) (b := 1) rfl rfl]
    simp [gC]
  have t04 : inner ℝ (z 0) (z 4) = 0 := by
    rw [hK.val 0 4 (by decide) (a := 0) (b := 2) rfl rfl]
    simp [gC]
  have t05 : inner ℝ (z 0) (z 5) = 0 := by
    rw [hK.val 0 5 (by decide) (a := 0) (b := 2) rfl rfl]
    simp [gC]
  have t24 : inner ℝ (z 2) (z 4) = 0 := by
    rw [hK.val 2 4 (by decide) (a := 1) (b := 2) rfl rfl]
    simp [gC]
  have t25 : inner ℝ (z 2) (z 5) = 0 := by
    rw [hK.val 2 5 (by decide) (a := 1) (b := 2) rfl rfl]
    simp [gC]
  have t45 : inner ℝ (z 4) (z 5) = -1 / 2 := by
    rw [hK.val 4 5 (by decide) (a := 2) (b := 2) rfl rfl]
    simp [gC]
  have t46 : inner ℝ (z 4) (z 6) = -1 / 2 := by
    rw [hK.val 4 6 (by decide) (a := 2) (b := 2) rfl rfl]
    simp [gC]
  have t56 : inner ℝ (z 5) (z 6) = -1 / 2 := by
    rw [hK.val 5 6 (by decide) (a := 2) (b := 2) rfl rfl]
    simp [gC]
  have t20 : inner ℝ (z 2) (z 0) = 0 := by rw [real_inner_comm, t02]
  have t40 : inner ℝ (z 4) (z 0) = 0 := by rw [real_inner_comm, t04]
  have t42 : inner ℝ (z 4) (z 2) = 0 := by rw [real_inner_comm, t24]
  have t54 : inner ℝ (z 5) (z 4) = -1 / 2 := by rw [real_inner_comm, t45]
  have t64 : inner ℝ (z 6) (z 4) = -1 / 2 := by rw [real_inner_comm, t46]
  have t65 : inner ℝ (z 6) (z 5) = -1 / 2 := by rw [real_inner_comm, t56]
  -- the antipodal pairs, and the third vertex of the triangle
  have neg_of : ∀ p q : Fin 7, inner ℝ (z p) (z q) = -1 → z q = -z p := by
    intro p q h
    have h1 : ‖z p + z q‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hu, hu, h]
      ring
    have h0 : z p + z q = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
    exact eq_neg_of_add_eq_zero_right h0
  have e1 : z 1 = -z 0 := neg_of 0 1 t01
  have e3 : z 3 = -z 2 := neg_of 2 3 t23
  have e6 : z 6 = -z 4 - z 5 := by
    have h1 : inner ℝ (z 4 + z 5 + z 6) (z 4 + z 5 + z 6) = 0 := by
      simp only [inner_add_left, inner_add_right, hself, t45, t46, t56, t54, t64, t65]
      ring
    have h0 : z 4 + z 5 + z 6 = 0 := inner_self_eq_zero.1 h1
    rw [← sub_eq_zero]
    rw [← h0]
    abel
  -- the fourth vector of the basis
  have h3 := sqrt3_sq
  obtain ⟨f, hf⟩ : ∃ f : E4, f = (2 * √3 / 3) • (z 5 + (1 / 2 : ℝ) • z 4) := ⟨_, rfl⟩
  have f0 : inner ℝ (z 0) f = 0 := by
    rw [hf, real_inner_smul_right, inner_add_right, real_inner_smul_right, t05, t04]
    ring
  have f2 : inner ℝ (z 2) f = 0 := by
    rw [hf, real_inner_smul_right, inner_add_right, real_inner_smul_right, t25, t24]
    ring
  have f4 : inner ℝ (z 4) f = 0 := by
    rw [hf, real_inner_smul_right, inner_add_right, real_inner_smul_right, t45, hself]
    ring
  have ff : inner ℝ f f = 1 := by
    rw [hf, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hself, hself, t54,
      t45]
    linear_combination (1 / 3) * h3
  have hfn : ‖f‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at ff
    have h0 : 0 ≤ ‖f‖ := norm_nonneg _
    nlinarith
  have f0' : inner ℝ f (z 0) = 0 := by rw [real_inner_comm, f0]
  have f2' : inner ℝ f (z 2) = 0 := by rw [real_inner_comm, f2]
  have f4' : inner ℝ f (z 4) = 0 := by rw [real_inner_comm, f4]
  have hfs : (√3 / 2) • f = z 5 + (1 / 2 : ℝ) • z 4 := by
    have e : √3 / 2 * (2 * √3 / 3) = 1 := by linear_combination (1 / 3) * h3
    rw [hf, smul_smul, e, one_smul]
  -- the orthonormal basis
  have hv : Orthonormal ℝ (({0, 1, 2, 3} : Set (Fin 4)).domRestrict ![z 0, z 2, z 4, f]) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      simp [Set.domRestrict, hu, hfn, t02, t20, t04, t40, t24, t42, f0, f2, f4, f0', f2', f4']
  obtain ⟨b, hb'⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have b0 : b 0 = z 0 := hb' 0 (by simp)
  have b1 : b 1 = z 2 := hb' 1 (by simp)
  have b2 : b 2 = z 4 := hb' 2 (by simp)
  have b3 : b 3 = f := hb' 3 (by simp)
  -- the points of the configuration in the basis
  have k0 : z 0 = ∑ j, Cstar 0 j • b j := by
    rw [Fin.sum_univ_four, Cstar_zero]
    show z 0 = (1 : ℝ) • b 0 + (0 : ℝ) • b 1 + (0 : ℝ) • b 2 + (0 : ℝ) • b 3
    rw [b0]
    module
  have k1 : z 1 = ∑ j, Cstar 1 j • b j := by
    rw [Fin.sum_univ_four, Cstar_one]
    show z 1 = (-1 : ℝ) • b 0 + (0 : ℝ) • b 1 + (0 : ℝ) • b 2 + (0 : ℝ) • b 3
    rw [b0, e1]
    module
  have k2 : z 2 = ∑ j, Cstar 2 j • b j := by
    rw [Fin.sum_univ_four, Cstar_two]
    show z 2 = (0 : ℝ) • b 0 + (1 : ℝ) • b 1 + (0 : ℝ) • b 2 + (0 : ℝ) • b 3
    rw [b1]
    module
  have k3 : z 3 = ∑ j, Cstar 3 j • b j := by
    rw [Fin.sum_univ_four, Cstar_three]
    show z 3 = (0 : ℝ) • b 0 + (-1 : ℝ) • b 1 + (0 : ℝ) • b 2 + (0 : ℝ) • b 3
    rw [b1, e3]
    module
  have k4 : z 4 = ∑ j, Cstar 4 j • b j := by
    rw [Fin.sum_univ_four, Cstar_four]
    show z 4 = (0 : ℝ) • b 0 + (0 : ℝ) • b 1 + (1 : ℝ) • b 2 + (0 : ℝ) • b 3
    rw [b2]
    module
  have k5 : z 5 = ∑ j, Cstar 5 j • b j := by
    rw [Fin.sum_univ_four, Cstar_five]
    show z 5 = (0 : ℝ) • b 0 + (0 : ℝ) • b 1 + (-1 / 2 : ℝ) • b 2 + (√3 / 2) • b 3
    rw [b2, b3, hfs]
    module
  have k6 : z 6 = ∑ j, Cstar 6 j • b j := by
    rw [Fin.sum_univ_four, Cstar_six]
    show z 6 = (0 : ℝ) • b 0 + (0 : ℝ) • b 1 + (-1 / 2 : ℝ) • b 2 + (-(√3 / 2)) • b 3
    rw [b2, b3, neg_smul, hfs, e6]
    module
  have key : ∀ p : Fin 7, z p = ∑ j, Cstar p j • b j := forall_fin7 k0 k1 k2 k3 k4 k5 k6
  -- the orthogonal matrix and the permutation
  refine ⟨(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix b,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary (EuclideanSpace.basisFun (Fin 4) ℝ) b, μ.symm,
    fun i => ?_⟩
  have hzi : z (μ.symm i) = pt x i := by
    rw [hz]
    simp
  have hk := key (μ.symm i)
  rw [hzi] at hk
  funext c
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v c) hk
  simp only [Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  have hpt : (pt x i) c = x i c := rfl
  rw [hpt] at hc
  rw [hc]
  simp [mul_comm]

/-- **The theorem for seven points on the three-sphere**, given the seven statements of the certificates. -/
theorem harmonic7_of (hA : Excl specA) (hB1 : Excl specB1) (hB2 : Excl specB2) (hC2 : Excl specC2)
    (hC3 : Excl specC3) (hD : Excl specD) (hC1 : CoreBound) : Harmonic7 := by
  refine ⟨onSphere_Cstar, injective_Cstar, energy_Cstar, fun x hx hinj => ?_⟩
  obtain ⟨a, b⟩ := lower_and_contacts hA hB1 hB2 hC2 hC3 hD hC1 hx hinj
  refine ⟨a, fun he => ?_⟩
  obtain ⟨μ, hK⟩ := b (le_of_eq he)
  exact congruent_of_contacts hx hK

/-- info: 'S3N7.harmonic7_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms harmonic7_of

end S3N7
