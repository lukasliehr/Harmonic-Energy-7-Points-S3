module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import CAP.Wsos.Legendre
public import CAP.Wsos.Sphere3
public import CAP.Wsos.TypedSum
public import S3N7.Slack

/-!
# The typed three-point bound of a certificate

`cell_bound`: let `C` be a certificate whose general tests are accepted (`certOk`), let the labels `0, …, N - 1`
have classes `cl` in increasing order with the numbers of points of the certificate, and let the inequality of
every pattern hold (`SlackHolds`). Then every family `x` of unit vectors of `ℝ⁴` whose inner products lie in the
intervals of their pair classes satisfies

  `∑ triples of distinct labels, c ≤ 6 * ∑ i < j, (pot ⟪x i, x j⟫ - penalty)`,

where `c` is the constant of the pattern of the classes of the triple. The left-hand side is the number
`tripZ C cls N / 2 ^ 40`, which the kernel computes (`tripZ_eq`).

The proof is the theorem `CAP.Wsos.typed_sum` on indices. Its three hypotheses are: the sums of the rooted forms
of a root are nonnegative (`sform_sum_nonneg`, from the sums of squares of the kernels,
`CAP.Wsos.qV_quad_nonneg`, in a frame at the root); the equation of the shares (`share_eq`, which holds by the
definition of the share of the residual class, with `sum_third` for the number of the third points of a class);
and the inequalities of the patterns.
-/

@[expose] public section

namespace S3N7

open Finset CAP.Wsos CAP.ThreePoint

/-- Four-dimensional Euclidean space. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-! ## The kernels -/

theorem qGo_nth (Ah Wh : ℝ) : ∀ (n k j : ℕ), j < n →
    nthD (0 : ℝ) (qGo (algR ℝ) Ah Wh n (k + 1) (qV Ah Wh k) (qV Ah Wh (k + 1))) j = qV Ah Wh (k + 1 + j) := by
  intro n
  induction n with
  | zero => intro k j hj; omega
  | succ n ih =>
    intro k j hj
    have hnext : (algR ℝ).sub ((algR ℝ).mul ((algR ℝ).nat (2 * (k + 1) + 1)) ((algR ℝ).mul Ah (qV Ah Wh (k + 1))))
        ((algR ℝ).mul ((algR ℝ).nat ((k + 1) * (k + 1))) ((algR ℝ).mul Wh (qV Ah Wh k))) = qV Ah Wh (k + 1 + 1) := by
      show ((2 * (k + 1) + 1 : ℕ) : ℝ) * (Ah * qV Ah Wh (k + 1)) - (((k + 1) * (k + 1) : ℕ) : ℝ) * (Wh * qV Ah Wh k)
        = ((2 * (k + 1) + 1 : ℕ) : ℝ) * Ah * qV Ah Wh (k + 1) - (((k + 1) * (k + 1) : ℕ) : ℝ) * Wh * qV Ah Wh k
      ring
    cases j with
    | zero => rfl
    | succ j =>
      show nthD (0 : ℝ) (qGo (algR ℝ) Ah Wh n (k + 1 + 1) (qV Ah Wh (k + 1))
        ((algR ℝ).sub ((algR ℝ).mul ((algR ℝ).nat (2 * (k + 1) + 1)) ((algR ℝ).mul Ah (qV Ah Wh (k + 1))))
          ((algR ℝ).mul ((algR ℝ).nat ((k + 1) * (k + 1))) ((algR ℝ).mul Wh (qV Ah Wh k))))) j = _
      rw [hnext, ih (k + 1) j (by omega)]
      congr 1
      omega

/-- The kernels of the generic program over the real numbers are the kernels `qV` of the library. -/
theorem qlist_nth (q0 : ℕ) (p q w : ℝ) (K m : ℕ) (hm : m ≤ K) :
    nthD (0 : ℝ) (qlist (algR ℝ) q0 p q w K) m
      = qV ((q0 : ℝ) * w - p * q) ((((q0 * q0 : ℕ) : ℝ) - p * p) * (((q0 * q0 : ℕ) : ℝ) - q * q)) m := by
  have h0 : qV ((q0 : ℝ) * w - p * q) ((((q0 * q0 : ℕ) : ℝ) - p * p) * (((q0 * q0 : ℕ) : ℝ) - q * q)) 0 = 1 := rfl
  have h1 : qV ((q0 : ℝ) * w - p * q) ((((q0 * q0 : ℕ) : ℝ) - p * p) * (((q0 * q0 : ℕ) : ℝ) - q * q)) 1
      = (q0 : ℝ) * w - p * q := by
    simp [qV, qPair]
  cases m with
  | zero =>
    show ((1 : ℕ) : ℝ) = _
    rw [h0, Nat.cast_one]
  | succ j =>
    show nthD (0 : ℝ) (qGo (algR ℝ) ((q0 : ℝ) * w - p * q)
        ((((q0 * q0 : ℕ) : ℝ) - p * p) * (((q0 * q0 : ℕ) : ℝ) - q * q)) K 1 ((1 : ℕ) : ℝ) ((q0 : ℝ) * w - p * q)) j = _
    have := qGo_nth ((q0 : ℝ) * w - p * q) ((((q0 * q0 : ℕ) : ℝ) - p * p) * (((q0 * q0 : ℕ) : ℝ) - q * q)) K 0 j
      (by omega)
    rw [h0, h1, Nat.zero_add] at this
    rw [Nat.cast_one, this]
    congr 1
    omega

theorem qlist_comm (q0 : ℕ) (p q w : ℝ) (K : ℕ) : qlist (algR ℝ) q0 p q w K = qlist (algR ℝ) q0 q p w K := by
  have e1 : (q0 : ℝ) * w - p * q = (q0 : ℝ) * w - q * p := by ring
  have e2 : (((q0 * q0 : ℕ) : ℝ) - p * p) * (((q0 * q0 : ℕ) : ℝ) - q * q)
      = (((q0 * q0 : ℕ) : ℝ) - q * q) * (((q0 * q0 : ℕ) : ℝ) - p * p) := by ring
  show ((1 : ℕ) : ℝ) :: qGo (algR ℝ) ((q0 : ℝ) * w - p * q)
      ((((q0 * q0 : ℕ) : ℝ) - p * p) * (((q0 * q0 : ℕ) : ℝ) - q * q)) K 1 ((1 : ℕ) : ℝ) ((q0 : ℝ) * w - p * q)
    = ((1 : ℕ) : ℝ) :: qGo (algR ℝ) ((q0 : ℝ) * w - q * p)
      ((((q0 * q0 : ℕ) : ℝ) - q * q) * (((q0 * q0 : ℕ) : ℝ) - p * p)) K 1 ((1 : ℕ) : ℝ) ((q0 : ℝ) * w - q * p)
  rw [e1, e2]

theorem bil_comm (b g : ℕ) (Tp Tq : List ℝ) : ∀ cols : List (List (List ℤ)),
    bil (algR ℝ) b g Tp Tq cols = bil (algR ℝ) g b Tq Tp cols
  | [] => rfl
  | col :: cols => by
    show lincomb (algR ℝ) (nthD [] col b) Tp * lincomb (algR ℝ) (nthD [] col g) Tq + bil (algR ℝ) b g Tp Tq cols
      = lincomb (algR ℝ) (nthD [] col g) Tq * lincomb (algR ℝ) (nthD [] col b) Tp + bil (algR ℝ) g b Tq Tp cols
    rw [bil_comm b g Tp Tq cols]
    ring

theorem rootedGo_comm (C : Cert) (b g : ℕ) (Tp Tq Rs : List ℝ) : ∀ (blks : List (List (List (List ℤ)))) (k : ℕ),
    rootedGo (algR ℝ) C b g Tp Tq Rs blks k = rootedGo (algR ℝ) C g b Tq Tp Rs blks k
  | [], _ => rfl
  | blk :: blks, k => by
    show ((C.fk k : ℕ) : ℝ) * nthD ((0 : ℕ) : ℝ) Rs k * bil (algR ℝ) b g Tp Tq blk
        + rootedGo (algR ℝ) C b g Tp Tq Rs blks (k + 1)
      = ((C.fk k : ℕ) : ℝ) * nthD ((0 : ℕ) : ℝ) Rs k * bil (algR ℝ) g b Tq Tp blk
        + rootedGo (algR ℝ) C g b Tq Tp Rs blks (k + 1)
    rw [bil_comm, rootedGo_comm C b g Tp Tq Rs blks (k + 1)]

/-- The rooted form is symmetric in its two points. -/
theorem sform_comm (C : Cert) (r b g : ℕ) (p q w : ℝ) : sform C r b g p q w = sform C r g b q p w := by
  unfold sform
  show rootedGo (algR ℝ) C b g (varR C r b p).T (varR C r g q).T
      (qlist (algR ℝ) C.q0 (varR C r b p).P (varR C r g q).P (C.q0 * w) C.K) (nthD [] C.blocks r) 0 / C.c2
    = rootedGo (algR ℝ) C g b (varR C r g q).T (varR C r b p).T
      (qlist (algR ℝ) C.q0 (varR C r g q).P (varR C r b p).P (C.q0 * w) C.K) (nthD [] C.blocks r) 0 / C.c2
  rw [rootedGo_comm, qlist_comm]

/-! ## The sums of the rooted forms of a root -/

section Rooted

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bil_sum_nonneg (i : ι) (β : ι → ℕ) (T : ι → List ℝ) (a b c : ι → ℝ) (m : ℕ) (hm : m ≤ 8) :
    ∀ cols : List (List (List ℤ)),
      0 ≤ ∑ j, ∑ k, (if j = i ∨ k = i then (0 : ℝ) else
        qV (a j * a k + b j * b k + c j * c k) ((a j ^ 2 + b j ^ 2 + c j ^ 2) * (a k ^ 2 + b k ^ 2 + c k ^ 2)) m
          * bil (algR ℝ) (β j) (β k) (T j) (T k) cols)
  | [] => by
    refine sum_nonneg fun j _ => sum_nonneg fun k _ => ?_
    split_ifs
    · exact le_rfl
    · show (0 : ℝ) ≤ _ * ((0 : ℕ) : ℝ)
      simp
  | col :: cols => by
    have ih := bil_sum_nonneg i β T a b c m hm cols
    have key := qV_quad_nonneg m hm (fun j => if j = i then 0 else lincomb (algR ℝ) (nthD [] col (β j)) (T j)) a b c
    have e : ∀ j k, (if j = i ∨ k = i then (0 : ℝ) else
          qV (a j * a k + b j * b k + c j * c k) ((a j ^ 2 + b j ^ 2 + c j ^ 2) * (a k ^ 2 + b k ^ 2 + c k ^ 2)) m
            * bil (algR ℝ) (β j) (β k) (T j) (T k) (col :: cols))
        = (if j = i then 0 else lincomb (algR ℝ) (nthD [] col (β j)) (T j))
            * (if k = i then 0 else lincomb (algR ℝ) (nthD [] col (β k)) (T k))
            * qV (a j * a k + b j * b k + c j * c k) ((a j ^ 2 + b j ^ 2 + c j ^ 2) * (a k ^ 2 + b k ^ 2 + c k ^ 2)) m
          + (if j = i ∨ k = i then (0 : ℝ) else
            qV (a j * a k + b j * b k + c j * c k) ((a j ^ 2 + b j ^ 2 + c j ^ 2) * (a k ^ 2 + b k ^ 2 + c k ^ 2)) m
              * bil (algR ℝ) (β j) (β k) (T j) (T k) cols) := by
      intro j k
      show (if j = i ∨ k = i then (0 : ℝ) else
          qV (a j * a k + b j * b k + c j * c k) ((a j ^ 2 + b j ^ 2 + c j ^ 2) * (a k ^ 2 + b k ^ 2 + c k ^ 2)) m
            * (lincomb (algR ℝ) (nthD [] col (β j)) (T j) * lincomb (algR ℝ) (nthD [] col (β k)) (T k)
              + bil (algR ℝ) (β j) (β k) (T j) (T k) cols)) = _
      by_cases hj : j = i
      · rw [if_pos (Or.inl hj), if_pos hj, if_pos (Or.inl hj)]
        ring
      · by_cases hk : k = i
        · rw [if_pos (Or.inr hk), if_pos hk, if_pos (Or.inr hk)]
          ring
        · rw [if_neg (not_or.mpr ⟨hj, hk⟩), if_neg hj, if_neg hk, if_neg (not_or.mpr ⟨hj, hk⟩)]
          ring
    simp only [e, sum_add_distrib]
    exact add_nonneg key ih

theorem rootedGo_sum_nonneg (C : Cert) (i : ι) (β : ι → ℕ) (T : ι → List ℝ) (R : ι → ι → List ℝ) (a b c : ι → ℝ)
    (K : ℕ) (hK : K ≤ 8)
    (hR : ∀ j k, j ≠ i → k ≠ i → ∀ m, m ≤ K → nthD (0 : ℝ) (R j k) m
      = qV (a j * a k + b j * b k + c j * c k) ((a j ^ 2 + b j ^ 2 + c j ^ 2) * (a k ^ 2 + b k ^ 2 + c k ^ 2)) m) :
    ∀ (blks : List (List (List (List ℤ)))) (m : ℕ), m + blks.length ≤ K + 1 →
      0 ≤ ∑ j, ∑ k, (if j = i ∨ k = i then (0 : ℝ) else
        rootedGo (algR ℝ) C (β j) (β k) (T j) (T k) (R j k) blks m)
  | [], m, _ => by
    refine sum_nonneg fun j _ => sum_nonneg fun k _ => ?_
    split_ifs
    · exact le_rfl
    · show (0 : ℝ) ≤ ((0 : ℕ) : ℝ)
      simp
  | blk :: blks, m, hlen => by
    have hlen' : m + 1 + blks.length ≤ K + 1 := by
      rw [List.length_cons] at hlen
      omega
    have ih := rootedGo_sum_nonneg C i β T R a b c K hK hR blks (m + 1) hlen'
    have hmK : m ≤ K := by
      rw [List.length_cons] at hlen
      omega
    have hb := bil_sum_nonneg i β T a b c m (by omega) blk
    have e : ∀ j k, (if j = i ∨ k = i then (0 : ℝ) else
          rootedGo (algR ℝ) C (β j) (β k) (T j) (T k) (R j k) (blk :: blks) m)
        = (C.fk m : ℝ) * (if j = i ∨ k = i then (0 : ℝ) else
            qV (a j * a k + b j * b k + c j * c k) ((a j ^ 2 + b j ^ 2 + c j ^ 2) * (a k ^ 2 + b k ^ 2 + c k ^ 2)) m
              * bil (algR ℝ) (β j) (β k) (T j) (T k) blk)
          + (if j = i ∨ k = i then (0 : ℝ) else
            rootedGo (algR ℝ) C (β j) (β k) (T j) (T k) (R j k) blks (m + 1)) := by
      intro j k
      show (if j = i ∨ k = i then (0 : ℝ) else
          ((C.fk m : ℕ) : ℝ) * nthD ((0 : ℕ) : ℝ) (R j k) m * bil (algR ℝ) (β j) (β k) (T j) (T k) blk
            + rootedGo (algR ℝ) C (β j) (β k) (T j) (T k) (R j k) blks (m + 1)) = _
      by_cases h : j = i ∨ k = i
      · rw [if_pos h, if_pos h, if_pos h]
        ring
      · rw [if_neg h, if_neg h, if_neg h]
        obtain ⟨hj, hk⟩ := not_or.mp h
        rw [Nat.cast_zero, hR j k hj hk m hmK]
        ring
    simp only [e, sum_add_distrib, ← mul_sum]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hb) ih

end Rooted

theorem lensOk_spec {α : Type} (n : ℕ) : ∀ (l : List (List α)), lensOk n l = true → ∀ r, (nthD [] l r).length ≤ n
  | [], _, _ => Nat.zero_le n
  | b :: bs, h, r => by
    have h' : (Nat.ble b.length n && lensOk n bs) = true := h
    rw [Bool.and_eq_true] at h'
    cases r with
    | zero => exact Nat.le_of_ble_eq_true h'.1
    | succ r => exact lensOk_spec n bs h'.2 r

/-- **The sum of the rooted forms of a root over the pairs of the other points is nonnegative.** -/
theorem sform_sum_nonneg (C : Cert) (hK : C.K ≤ 8)
    (hlen : ∀ r, (nthD [] C.blocks r).length ≤ C.K + 1) {ι : Type*} [Fintype ι] [DecidableEq ι] (cl : ι → ℕ)
    (x : ι → E4) (hx : ∀ j, ‖x j‖ = 1) (i : ι) (hwid : ∀ j, j ≠ i → 1 ≤ (C.iv (cl i) (cl j)).2) :
    0 ≤ ∑ j, ∑ k, (if j = i ∨ k = i then (0 : ℝ) else
      sform C (cl i) (cl j) (cl k) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k))) := by
  obtain ⟨p, q, s, hfr⟩ := frame_coords4 (x i) (hx i)
  have hsq : ∀ j, p (x j) ^ 2 + q (x j) ^ 2 + s (x j) ^ 2 = 1 - inner ℝ (x i) (x j) ^ 2 := by
    intro j
    have e := hfr (x j) (x j)
    rw [real_inner_self_eq_norm_sq, hx j, one_pow] at e
    linarith
  have hR : ∀ j k, j ≠ i → k ≠ i → ∀ m, m ≤ C.K →
      nthD (0 : ℝ) (qlist (algR ℝ) C.q0 (varR C (cl i) (cl j) (inner ℝ (x i) (x j))).P
          (varR C (cl i) (cl k) (inner ℝ (x i) (x k))).P (C.q0 * inner ℝ (x j) (x k)) C.K) m
        = qV ((C.q0 * p (x j)) * (C.q0 * p (x k)) + (C.q0 * q (x j)) * (C.q0 * q (x k))
              + (C.q0 * s (x j)) * (C.q0 * s (x k)))
            (((C.q0 * p (x j)) ^ 2 + (C.q0 * q (x j)) ^ 2 + (C.q0 * s (x j)) ^ 2)
              * ((C.q0 * p (x k)) ^ 2 + (C.q0 * q (x k)) ^ 2 + (C.q0 * s (x k)) ^ 2)) m := by
    intro j k hj hk m hm
    rw [qlist_nth _ _ _ _ _ _ hm, varR_P C _ _ _ (hwid j hj), varR_P C _ _ _ (hwid k hk)]
    have eA : (C.q0 : ℝ) * (C.q0 * inner ℝ (x j) (x k)) - C.q0 * inner ℝ (x i) (x j) * (C.q0 * inner ℝ (x i) (x k))
        = (C.q0 * p (x j)) * (C.q0 * p (x k)) + (C.q0 * q (x j)) * (C.q0 * q (x k))
          + (C.q0 * s (x j)) * (C.q0 * s (x k)) := by
      rw [hfr (x j) (x k)]
      ring
    have eW : ∀ l, ((C.q0 * C.q0 : ℕ) : ℝ) - C.q0 * inner ℝ (x i) (x l) * (C.q0 * inner ℝ (x i) (x l))
        = (C.q0 * p (x l)) ^ 2 + (C.q0 * q (x l)) ^ 2 + (C.q0 * s (x l)) ^ 2 := by
      intro l
      push_cast
      linear_combination (-(C.q0 : ℝ) ^ 2) * hsq l
    rw [eA, eW j, eW k]
  have key := rootedGo_sum_nonneg C i cl (fun j => (varR C (cl i) (cl j) (inner ℝ (x i) (x j))).T)
    (fun j k => qlist (algR ℝ) C.q0 (varR C (cl i) (cl j) (inner ℝ (x i) (x j))).P
      (varR C (cl i) (cl k) (inner ℝ (x i) (x k))).P (C.q0 * inner ℝ (x j) (x k)) C.K)
    (fun j => C.q0 * p (x j)) (fun j => C.q0 * q (x j)) (fun j => C.q0 * s (x j)) C.K hK hR
    (nthD [] C.blocks (cl i)) 0 (by have := hlen (cl i); omega)
  have hc2 : (0 : ℝ) ≤ (C.c2 : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have e : ∀ j k, (if j = i ∨ k = i then (0 : ℝ) else
        sform C (cl i) (cl j) (cl k) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k)))
      = (if j = i ∨ k = i then (0 : ℝ) else
        rootedGo (algR ℝ) C (cl j) (cl k) (varR C (cl i) (cl j) (inner ℝ (x i) (x j))).T
          (varR C (cl i) (cl k) (inner ℝ (x i) (x k))).T
          (qlist (algR ℝ) C.q0 (varR C (cl i) (cl j) (inner ℝ (x i) (x j))).P
            (varR C (cl i) (cl k) (inner ℝ (x i) (x k))).P (C.q0 * inner ℝ (x j) (x k)) C.K)
          (nthD [] C.blocks (cl i)) 0) * (C.c2 : ℝ)⁻¹ := by
    intro j k
    split_ifs
    · ring
    · rw [← div_eq_mul_inv]
      rfl
  simp only [e, ← sum_mul]
  exact mul_nonneg key hc2

/-! ## The equation of the shares -/

theorem freeR_comm (C : Cert) (a b c : ℕ) (w : ℝ) : freeR C a b c w = freeR C b a c w := by
  unfold freeR
  rw [C.share_comm a b c, varR_comm C a b w]

theorem penR_comm (C : Cert) (a b : ℕ) (w : ℝ) : penR C a b w = penR C b a w := by
  unfold penR penA
  rw [C.penc_comm a b]

/-- The share does not depend on the order of the two classes of the pair. -/
theorem psi_comm (C : Cert) (a b c : ℕ) (w : ℝ) : psi C a b c w = psi C b a c w := by
  unfold psi
  rw [C.resc_comm a b, penR_comm C a b w, C.mult_comm a b c]
  have e : ∀ c', (C.mult a b c' : ℝ) * freeR C a b c' w = (C.mult b a c' : ℝ) * freeR C b a c' w := by
    intro c'
    rw [C.mult_comm a b c', freeR_comm C a b c' w]
  simp only [e]
  have e2 : pot w - penR C b a w - sform C a b b w w 1 - sform C b a a w w 1
      = pot w - penR C b a w - sform C b a a w w 1 - sform C a b b w w 1 := by ring
  rw [e2, freeR_comm C a b c w]

/-- **The equation of the shares.** -/
theorem share_eq (C : Cert) (a b : ℕ) (w : ℝ) (hres : C.resc a b < C.nc) (hm : 1 ≤ C.mult a b (C.resc a b)) :
    ∑ c ∈ range C.nc, (C.mult a b c : ℝ) * psi C a b c w
      = pot w - penR C a b w - sform C a b b w w 1 - sform C b a a w w 1 := by
  have hmr : (C.mult a b (C.resc a b) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e : ∀ c, (C.mult a b c : ℝ) * psi C a b c w
      = (if c = C.resc a b then (C.mult a b (C.resc a b) : ℝ) * psi C a b (C.resc a b) w else 0)
        + (if c = C.resc a b then 0 else (C.mult a b c : ℝ) * freeR C a b c w) := by
    intro c
    by_cases hc : c = C.resc a b
    · rw [if_pos hc, if_pos hc, hc]
      ring
    · rw [if_neg hc, if_neg hc, zero_add]
      unfold psi
      rw [if_neg hc]
  rw [sum_congr rfl (fun c _ => e c), sum_add_distrib, sum_ite_eq' (range C.nc) (C.resc a b),
    if_pos (mem_range.mpr hres)]
  have hp : (C.mult a b (C.resc a b) : ℝ) * psi C a b (C.resc a b) w
      = pot w - penR C a b w - sform C a b b w w 1 - sform C b a a w w 1
        - ∑ c' ∈ range C.nc, (if c' = C.resc a b then 0 else (C.mult a b c' : ℝ) * freeR C a b c' w) := by
    unfold psi
    rw [if_pos rfl]
    field_simp
  rw [hp]
  ring

/-- The number of the points of a class besides two given points. -/
theorem sum_third (C : Cert) {N : ℕ} (cl : Fin N → ℕ) (hlt : ∀ k, cl k < C.nc)
    (hsz : ∀ c, c < C.nc → C.size c = (univ.filter (fun k => cl k = c)).card) (i j : Fin N) (hij : i ≠ j)
    (φ : ℕ → ℝ) :
    ∑ k, (if i ≠ k ∧ j ≠ k then φ (cl k) else 0) = ∑ c ∈ range C.nc, (C.mult (cl i) (cl j) c : ℝ) * φ c := by
  -- the left-hand side: all points but two
  have e1 : ∑ k, φ (cl k) = ∑ k, (if i ≠ k ∧ j ≠ k then φ (cl k) else 0) + φ (cl i) + φ (cl j) := by
    have hset : (univ.filter fun k => i ≠ k ∧ j ≠ k) = (univ.erase i).erase j := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h2 h.symm, fun h => h1 h.symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h2 h.symm, fun h => h1 h.symm⟩
    rw [← sum_filter, hset]
    have a1 := add_sum_erase univ (fun k => φ (cl k)) (mem_univ i)
    have a2 := add_sum_erase (univ.erase i) (fun k => φ (cl k)) (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
    linarith
  -- the sum over the points, class by class
  have e2 : ∑ k, φ (cl k) = ∑ c ∈ range C.nc, (C.size c : ℝ) * φ c := by
    rw [← sum_fiberwise_of_maps_to (g := cl) (t := range C.nc) (fun k _ => mem_range.mpr (hlt k))]
    refine sum_congr rfl fun c hc => ?_
    rw [hsz c (mem_range.mp hc)]
    rw [sum_congr rfl (fun k hk => by rw [(mem_filter.mp hk).2] : ∀ k ∈ univ.filter (fun k => cl k = c), φ (cl k) = φ c),
      sum_const, nsmul_eq_mul]
  -- the multiplicities
  have hci : 1 ≤ C.size (cl i) := by
    rw [hsz _ (hlt i)]
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
  have hcj : 1 ≤ C.size (cl j) := by
    rw [hsz _ (hlt j)]
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, rfl⟩⟩
  have hcij : cl i = cl j → 2 ≤ C.size (cl i) := by
    intro h
    rw [hsz _ (hlt i)]
    have hsub : ({i, j} : Finset (Fin N)) ⊆ univ.filter (fun k => cl k = cl i) := by
      intro k hk
      rw [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · exact mem_filter.mpr ⟨mem_univ _, h.symm⟩
    have := card_le_card hsub
    rw [card_pair hij] at this
    exact this
  have e3 : ∀ c, (C.mult (cl i) (cl j) c : ℝ)
      = (C.size c : ℝ) - (if c = cl i then 1 else 0) - (if c = cl j then 1 else 0) := by
    intro c
    have hle : (if c = cl i then 1 else 0) + (if c = cl j then 1 else 0) ≤ C.size c := by
      by_cases h1 : c = cl i
      · by_cases h2 : c = cl j
        · rw [if_pos h1, if_pos h2, h1]
          exact hcij (h1.symm.trans h2)
        · rw [if_pos h1, if_neg h2, h1]
          exact hci
      · by_cases h2 : c = cl j
        · rw [if_neg h1, if_pos h2, h2]
          exact hcj
        · rw [if_neg h1, if_neg h2]
          exact Nat.zero_le _
    show ((C.size c - (if c = cl i then 1 else 0) - (if c = cl j then 1 else 0) : ℕ) : ℝ) = _
    rw [Nat.sub_sub, Nat.cast_sub hle]
    push_cast
    ring
  have e4 : ∑ c ∈ range C.nc, (C.mult (cl i) (cl j) c : ℝ) * φ c
      = ∑ c ∈ range C.nc, (C.size c : ℝ) * φ c - φ (cl i) - φ (cl j) := by
    have a1 : ∑ c ∈ range C.nc, (if c = cl i then (1 : ℝ) else 0) * φ c = φ (cl i) := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq' (range C.nc) (cl i), if_pos (mem_range.mpr (hlt i))]
    have a2 : ∑ c ∈ range C.nc, (if c = cl j then (1 : ℝ) else 0) * φ c = φ (cl j) := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [sum_ite_eq' (range C.nc) (cl j), if_pos (mem_range.mpr (hlt j))]
    rw [← a1, ← a2, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [e3 c]
    ring
  rw [e4, ← e2, e1]
  ring

/-! ## The general tests of a certificate -/

theorem pairsRow_spec (C : Cert) (a : ℕ) : ∀ n, pairsRow C a n = true → ∀ b, b < n → present C a b = true →
    pairOk C a b = true
  | 0, _, b, hb, _ => absurd hb (Nat.not_lt_zero b)
  | n + 1, h, b, hb, hp => by
    have h' : ((!present C a n || pairOk C a n) && pairsRow C a n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact pairsRow_spec C a n h'.2 b hlt hp
    · have h1 := h'.1
      rw [hp] at h1
      simpa using h1

theorem pairsAll_spec (C : Cert) : ∀ n, pairsAll C n = true → ∀ a, a < n → ∀ b, b < C.nc → present C a b = true →
    pairOk C a b = true
  | 0, _, a, ha, _, _, _ => absurd ha (Nat.not_lt_zero a)
  | n + 1, h, a, ha, b, hb, hp => by
    have h' : (pairsRow C n C.nc && pairsAll C n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
    · exact pairsAll_spec C n h'.2 a hlt b hb hp
    · exact pairsRow_spec C a C.nc h'.1 b hb hp

theorem certOk_eq (C : Cert) (h : certOk C = true) :
    C.K ≤ 8 ∧ 1 ≤ C.q0 ∧ 1 ≤ C.dq ∧ pairsAll C C.nc = true ∧ lensOk (C.K + 1) C.blocks = true := by
  unfold certOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3, h4, h5⟩

/-! ## The constants -/

theorem Cert.csts_swap12 (C : Cert) (a b c : ℕ) : C.csts b a c = C.csts a b c := by
  unfold Cert.csts
  have e1 : minN b (minN a c) = minN a (minN b c) := by
    unfold minN
    split_ifs <;> omega
  have e2 : maxN (minN b a) (minN (maxN b a) c) = maxN (minN a b) (minN (maxN a b) c) := by
    unfold minN maxN
    split_ifs <;> omega
  have e3 : maxN b (maxN a c) = maxN a (maxN b c) := by
    unfold maxN
    split_ifs <;> omega
  rw [e1, e2, e3]

theorem Cert.csts_swap23 (C : Cert) (a b c : ℕ) : C.csts a c b = C.csts a b c := by
  unfold Cert.csts
  have e1 : minN a (minN c b) = minN a (minN b c) := by
    unfold minN
    split_ifs <;> omega
  have e2 : maxN (minN a c) (minN (maxN a c) b) = maxN (minN a b) (minN (maxN a b) c) := by
    unfold minN maxN
    split_ifs <;> omega
  have e3 : maxN a (maxN c b) = maxN a (maxN b c) := by
    unfold maxN
    split_ifs <;> omega
  rw [e1, e2, e3]

theorem Cert.csts_sorted (C : Cert) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) : C.csts a b c = C.cstc a b c := by
  unfold Cert.csts
  have e1 : minN a (minN b c) = a := by
    unfold minN
    split_ifs
    all_goals omega
  have e2 : maxN (minN a b) (minN (maxN a b) c) = b := by
    unfold minN maxN
    split_ifs
    all_goals omega
  have e3 : maxN a (maxN b c) = c := by
    unfold maxN
    split_ifs
    all_goals omega
  rw [e1, e2, e3]

/-- A symmetric inequality for triples of distinct labels follows from the inequality for increasing triples. -/
theorem sym_le {N : ℕ} (F c : Fin N → Fin N → Fin N → ℝ) (hF12 : ∀ i j k, F j i k = F i j k)
    (hF23 : ∀ i j k, F i k j = F i j k) (hc12 : ∀ i j k, c j i k = c i j k) (hc23 : ∀ i j k, c i k j = c i j k)
    (h : ∀ i j k, i < j → j < k → c i j k ≤ F i j k) : ∀ i j k, Distinct3 i j k → c i j k ≤ F i j k := by
  intro i j k ⟨hij, hik, hjk⟩
  rcases lt_or_gt_of_ne hij with h1 | h1
  · rcases lt_or_gt_of_ne hjk with h2 | h2
    · exact h i j k h1 h2
    · rcases lt_or_gt_of_ne hik with h3 | h3
      · rw [hF23 i k j, hc23 i k j]
        exact h i k j h3 h2
      · rw [hF23 i k j, hc23 i k j, hF12 k i j, hc12 k i j]
        exact h k i j h3 h1
  · rcases lt_or_gt_of_ne hjk with h2 | h2
    · rcases lt_or_gt_of_ne hik with h3 | h3
      · rw [hF12 j i k, hc12 j i k]
        exact h j i k h1 h3
      · rw [hF12 j i k, hc12 j i k, hF23 j k i, hc23 j k i]
        exact h j k i h2 h3
    · rw [hF12 j i k, hc12 j i k, hF23 j k i, hc23 j k i, hF12 k j i, hc12 k j i]
      exact h k j i h2 h1

/-- The Gram determinant of three unit vectors is nonnegative. -/
theorem gram3_nonneg {x y z : E4} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    0 ≤ 1 + 2 * inner ℝ x y * inner ℝ x z * inner ℝ y z - inner ℝ x y ^ 2 - inner ℝ x z ^ 2 - inner ℝ y z ^ 2 := by
  obtain ⟨p, q, s, hfr⟩ := frame_coords4 x hx
  have h1 : 1 - inner ℝ x y ^ 2 = p y ^ 2 + q y ^ 2 + s y ^ 2 := by
    have e := hfr y y
    rw [real_inner_self_eq_norm_sq, hy, one_pow] at e
    linarith
  have h2 : 1 - inner ℝ x z ^ 2 = p z ^ 2 + q z ^ 2 + s z ^ 2 := by
    have e := hfr z z
    rw [real_inner_self_eq_norm_sq, hz, one_pow] at e
    linarith
  have h3 : inner ℝ y z - inner ℝ x y * inner ℝ x z = p y * p z + q y * q z + s y * s z := by
    rw [hfr y z]
    ring
  calc (0 : ℝ) ≤ (p y * q z - q y * p z) ^ 2 + (p y * s z - s y * p z) ^ 2 + (q y * s z - s y * q z) ^ 2 := by
        positivity
    _ = (p y ^ 2 + q y ^ 2 + s y ^ 2) * (p z ^ 2 + q z ^ 2 + s z ^ 2) - (p y * p z + q y * q z + s y * s z) ^ 2 := by
        ring
    _ = (1 - inner ℝ x y ^ 2) * (1 - inner ℝ x z ^ 2) - (inner ℝ y z - inner ℝ x y * inner ℝ x z) ^ 2 := by
        rw [h1, h2, h3]
    _ = _ := by ring

/-! ## The bound of a certificate -/

/-- **The typed three-point bound of a certificate.** -/
theorem cell_bound (C : Cert) (hC : certOk C = true) {N : ℕ} (cl : Fin N → ℕ) (hlt : ∀ k, cl k < C.nc)
    (hmono : ∀ i j : Fin N, i ≤ j → cl i ≤ cl j)
    (hsz : ∀ c, c < C.nc → C.size c = (univ.filter (fun k => cl k = c)).card)
    (hS : ∀ i j k : Fin N, i < j → j < k → SlackHolds C (cl i) (cl j) (cl k))
    (x : Fin N → E4) (hx : ∀ i, ‖x i‖ = 1)
    (hI : ∀ i j, i ≠ j → InIv C (cl i) (cl j) (inner ℝ (x i) (x j))) :
    dsum3 (fun i j k => (C.csts (cl i) (cl j) (cl k) : ℝ) / 2 ^ 40)
      ≤ 6 * ∑ i, ∑ j ∈ univ.filter (fun j => i < j),
        (pot (inner ℝ (x i) (x j)) - penR C (cl i) (cl j) (inner ℝ (x i) (x j))) := by
  obtain ⟨hK, hq0, hdq, hpairs, hlens⟩ := certOk_eq C hC
  have hlen := lensOk_spec (C.K + 1) C.blocks hlens
  -- the pair classes of two points
  have hpres : ∀ i j : Fin N, i ≠ j → present C (cl i) (cl j) = true := by
    intro i j hij
    have hci : 1 ≤ C.size (cl i) := by
      rw [hsz _ (hlt i)]
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
    have hcj : 1 ≤ C.size (cl j) := by
      rw [hsz _ (hlt j)]
      exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, rfl⟩⟩
    unfold present
    by_cases h : cl i = cl j
    · rw [if_pos h]
      rw [hsz _ (hlt i)]
      have hsub : ({i, j} : Finset (Fin N)) ⊆ univ.filter (fun k => cl k = cl i) := by
        intro k hk
        rw [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
        · exact mem_filter.mpr ⟨mem_univ _, h.symm⟩
      have := card_le_card hsub
      rw [card_pair hij] at this
      exact Nat.ble_eq_true_of_le this
    · rw [if_neg h, Bool.and_eq_true]
      exact ⟨Nat.ble_eq_true_of_le hci, Nat.ble_eq_true_of_le hcj⟩
  have hpair : ∀ i j : Fin N, i ≠ j → pairOk C (cl i) (cl j) = true := fun i j hij =>
    pairsAll_spec C C.nc hpairs _ (hlt i) _ (hlt j) (hpres i j hij)
  have hsymm : ∀ i j : Fin N, inner ℝ (x j) (x i) = inner ℝ (x i) (x j) := fun i j => real_inner_comm _ _
  have hself : ∀ i : Fin N, inner ℝ (x i) (x i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, hx i, one_pow]
  -- the three families of `typed_sum`
  obtain ⟨S, hSdef⟩ : ∃ S : Fin N → Fin N → Fin N → ℝ, S = fun i j k =>
      if j = i ∨ k = i then 0 else
        sform C (cl i) (cl j) (cl k) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k)) := ⟨_, rfl⟩
  obtain ⟨Pp, hPdef⟩ : ∃ Pp : Fin N → Fin N → Fin N → ℝ, Pp = fun i j k =>
      psi C (cl i) (cl j) (cl k) (inner ℝ (x i) (x j)) := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : Fin N → Fin N → ℝ, H = fun i j =>
      pot (inner ℝ (x i) (x j)) - penR C (cl i) (cl j) (inner ℝ (x i) (x j)) := ⟨_, rfl⟩
  have hS0 : ∀ i j k, (j = i ∨ k = i) → S i j k = 0 := by
    intro i j k h
    rw [hSdef]
    exact if_pos h
  have hS1 : ∀ i j k, j ≠ i → k ≠ i → S i j k
      = sform C (cl i) (cl j) (cl k) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k)) := by
    intro i j k hj hk
    rw [hSdef]
    exact if_neg (not_or.mpr ⟨hj, hk⟩)
  have hSsym : ∀ i j k, S i k j = S i j k := by
    intro i j k
    by_cases h : j = i ∨ k = i
    · rw [hS0 i j k h, hS0 i k j h.symm]
    · obtain ⟨hj, hk⟩ := not_or.mp h
      rw [hS1 i j k hj hk, hS1 i k j hk hj, sform_comm, hsymm j k]
  have hPsym : ∀ i j k, Pp j i k = Pp i j k := by
    intro i j k
    rw [hPdef]
    show psi C (cl j) (cl i) (cl k) (inner ℝ (x j) (x i)) = psi C (cl i) (cl j) (cl k) (inner ℝ (x i) (x j))
    rw [psi_comm, hsymm]
  -- positivity
  have hpos : ∀ i, 0 ≤ ∑ j, ∑ k, S i j k := by
    intro i
    rw [hSdef]
    exact sform_sum_nonneg C hK hlen cl x hx i (fun j hj => (pairOk_eq C _ _ (hpair i j (Ne.symm hj))).1)
  -- the equation of the shares
  have hshare : ∀ i j, i ≠ j → (∑ k, if i ≠ k ∧ j ≠ k then Pp i j k else 0)
      = H i j - (S i i j + S i j i + S i j j + S j j i + S j i j + S j i i) := by
    intro i j hij
    obtain ⟨-, -, hres, hm, -⟩ := pairOk_eq C _ _ (hpair i j hij)
    rw [hS0 i i j (Or.inl rfl), hS0 i j i (Or.inr rfl), hS0 j j i (Or.inl rfl), hS0 j i j (Or.inr rfl),
      hS1 i j j (Ne.symm hij) (Ne.symm hij), hS1 j i i hij hij, hself, hself, hsymm i j, hPdef, hHdef]
    show (∑ k, if i ≠ k ∧ j ≠ k then psi C (cl i) (cl j) (cl k) (inner ℝ (x i) (x j)) else 0) = _
    rw [sum_third C cl hlt hsz i j hij (fun c => psi C (cl i) (cl j) c (inner ℝ (x i) (x j))),
      share_eq C _ _ _ hres hm]
    ring
  -- the inequalities of the patterns
  have hlam : ∀ i j k, Distinct3 i j k → (C.csts (cl i) (cl j) (cl k) : ℝ) / 2 ^ 40
      ≤ Pp i j k + Pp i k j + Pp j k i - 2 * (S i j k + S j i k + S k i j) := by
    refine sym_le (fun i j k => Pp i j k + Pp i k j + Pp j k i - 2 * (S i j k + S j i k + S k i j))
      (fun i j k => (C.csts (cl i) (cl j) (cl k) : ℝ) / 2 ^ 40) ?_ ?_ ?_ ?_ ?_
    · intro i j k
      show Pp j i k + Pp j k i + Pp i k j - 2 * (S j i k + S i j k + S k j i)
        = Pp i j k + Pp i k j + Pp j k i - 2 * (S i j k + S j i k + S k i j)
      rw [hPsym i j k, hSsym k i j]
      ring
    · intro i j k
      show Pp i k j + Pp i j k + Pp k j i - 2 * (S i k j + S k i j + S j i k)
        = Pp i j k + Pp i k j + Pp j k i - 2 * (S i j k + S j i k + S k i j)
      rw [hPsym j k i, hSsym i j k]
      ring
    · intro i j k
      show (C.csts (cl j) (cl i) (cl k) : ℝ) / 2 ^ 40 = (C.csts (cl i) (cl j) (cl k) : ℝ) / 2 ^ 40
      rw [C.csts_swap12]
    · intro i j k
      show (C.csts (cl i) (cl k) (cl j) : ℝ) / 2 ^ 40 = (C.csts (cl i) (cl j) (cl k) : ℝ) / 2 ^ 40
      rw [C.csts_swap23]
    · intro i j k hij hjk
      have hik : i < k := lt_trans hij hjk
      show (C.csts (cl i) (cl j) (cl k) : ℝ) / 2 ^ 40
        ≤ Pp i j k + Pp i k j + Pp j k i - 2 * (S i j k + S j i k + S k i j)
      rw [C.csts_sorted _ _ _ (hmono i j hij.le) (hmono j k hjk.le),
        hS1 i j k (ne_of_gt hij) (ne_of_gt hik), hS1 j i k (ne_of_lt hij) (ne_of_gt hjk),
        hS1 k i j (ne_of_lt hik) (ne_of_lt hjk), hPdef]
      have key := hS i j k hij hjk (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k))
        (hI i j (ne_of_lt hij)) (hI i k (ne_of_lt hik)) (hI j k (ne_of_lt hjk))
        (gram3_nonneg (hx i) (hx j) (hx k))
      unfold lam at key
      show _ ≤ psi C (cl i) (cl j) (cl k) (inner ℝ (x i) (x j)) + psi C (cl i) (cl k) (cl j) (inner ℝ (x i) (x k))
          + psi C (cl j) (cl k) (cl i) (inner ℝ (x j) (x k))
          - 2 * (sform C (cl i) (cl j) (cl k) (inner ℝ (x i) (x j)) (inner ℝ (x i) (x k)) (inner ℝ (x j) (x k))
            + sform C (cl j) (cl i) (cl k) (inner ℝ (x j) (x i)) (inner ℝ (x j) (x k)) (inner ℝ (x i) (x k))
            + sform C (cl k) (cl i) (cl j) (inner ℝ (x k) (x i)) (inner ℝ (x k) (x j)) (inner ℝ (x i) (x j)))
      rw [hsymm i j, hsymm i k, hsymm j k]
      exact key
  have main := typed_sum S Pp (fun i j k => (C.csts (cl i) (cl j) (cl k) : ℝ) / 2 ^ 40) H hpos hshare hlam
  have hdiag : ∑ i, S i i i = 0 := sum_eq_zero fun i _ => hS0 i i i (Or.inl rfl)
  have hHsym : ∀ i j, H i j = H j i := by
    intro i j
    rw [hHdef]
    show pot (inner ℝ (x i) (x j)) - penR C (cl i) (cl j) (inner ℝ (x i) (x j))
      = pot (inner ℝ (x j) (x i)) - penR C (cl j) (cl i) (inner ℝ (x j) (x i))
    rw [hsymm i j, penR_comm]
  rw [hdiag, sum_ne_eq_two_mul_sum_lt H hHsym, hHdef] at main
  linarith

/-! ## The sum of the constants as a number of the kernel -/

theorem sumTo_eq (f : ℕ → ℤ) : ∀ n, sumTo f n = ∑ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [sum_range_succ, ← sumTo_eq f n]
    rfl

/-- The sum of the constants over the triples of distinct labels is the number `tripZ` of the kernel. -/
theorem tripZ_eq (C : Cert) (cls : List ℕ) (N : ℕ) (cl : Fin N → ℕ) (hcl : ∀ i, cl i = nthD 0 cls i.val) :
    dsum3 (fun i j k => (C.csts (cl i) (cl j) (cl k) : ℝ) / 2 ^ 40) = (tripZ C cls N : ℝ) / 2 ^ 40 := by
  unfold tripZ dsum3 sum3
  rw [sumTo_eq, Int.cast_sum, ← Fin.sum_univ_eq_sum_range, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sumTo_eq, Int.cast_sum, ← Fin.sum_univ_eq_sum_range, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [sumTo_eq, Int.cast_sum, ← Fin.sum_univ_eq_sum_range, sum_div]
  refine sum_congr rfl fun k _ => ?_
  show (if Distinct3 i j k then (C.csts (cl i) (cl j) (cl k) : ℝ) / 2 ^ 40 else 0)
    = ((if (i : ℕ) ≠ j ∧ (i : ℕ) ≠ k ∧ (j : ℕ) ≠ k then C.csts (nthD 0 cls i) (nthD 0 cls j) (nthD 0 cls k)
      else 0 : ℤ) : ℝ) / 2 ^ 40
  rw [hcl i, hcl j, hcl k]
  by_cases h : Distinct3 i j k
  · have h' : (i : ℕ) ≠ j ∧ (i : ℕ) ≠ k ∧ (j : ℕ) ≠ k :=
      ⟨fun e => h.1 (Fin.ext e), fun e => h.2.1 (Fin.ext e), fun e => h.2.2 (Fin.ext e)⟩
    rw [if_pos h, if_pos h']
  · have h' : ¬ ((i : ℕ) ≠ j ∧ (i : ℕ) ≠ k ∧ (j : ℕ) ≠ k) := by
      rintro ⟨h1, h2, h3⟩
      exact h ⟨fun e => h1 (congrArg Fin.val e), fun e => h2 (congrArg Fin.val e), fun e => h3 (congrArg Fin.val e)⟩
    rw [if_neg h, if_neg h']
    simp

/-- info: 'S3N7.cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cell_bound

end S3N7
