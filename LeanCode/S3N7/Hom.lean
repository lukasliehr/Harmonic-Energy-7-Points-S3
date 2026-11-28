module

public import Mathlib.Data.List.Forall2
public import S3N7.Kernel

/-!
# The generic program respects relations between algebras

The functions of `S3N7/Kernel.lean` that compute the polynomial of a pattern are written once, for an algebra
`Alg α`. A relation `R : α → β → Prop` between two algebras that is respected by the sum, the difference, the
product and the natural constants (`Hom A B R`) is respected by all of these functions. The theorems of this
file state this, function by function, up to `Hom.slackA` and `Hom.gramA`.

They are applied to four relations (`S3N7/Reading.lean`): a number stands for a polynomial; a polynomial with
natural coefficients dominates a polynomial; the value of a polynomial at a point; the degree of a polynomial is
at most a number.
-/

@[expose] public section

namespace S3N7

/-- The relation `R` is respected by the operations of the algebras `A` and `B`. -/
structure Hom {α β : Type} (A : Alg α) (B : Alg β) (R : α → β → Prop) : Prop where
  add : ∀ {a a' : α} {b b' : β}, R a b → R a' b' → R (A.add a a') (B.add b b')
  sub : ∀ {a a' : α} {b b' : β}, R a b → R a' b' → R (A.sub a a') (B.sub b b')
  mul : ∀ {a a' : α} {b b' : β}, R a b → R a' b' → R (A.mul a a') (B.mul b b')
  nat : ∀ k : Nat, R (A.nat k) (B.nat k)

/-- Two variables are related. -/
structure VRel {α β : Type} (R : α → β → Prop) (X : VarA α) (Y : VarA β) : Prop where
  P : R X.P Y.P
  d : R X.d Y.d
  T : List.Forall₂ R X.T Y.T

namespace Hom

variable {α β : Type} {A : Alg α} {B : Alg β} {R : α → β → Prop}

theorem int (h : Hom A B R) (z : Int) : R (A.int z) (B.int z) := by
  cases z with
  | ofNat k => exact h.nat k
  | negSucc k => exact h.sub (h.nat 0) (h.nat (k + 1))

theorem imul (h : Hom A B R) (z : Int) {x : α} {y : β} (hx : R x y) : R (A.imul z x) (B.imul z y) := by
  cases z with
  | ofNat k => exact h.mul (h.nat k) hx
  | negSucc k => exact h.sub (h.nat 0) (h.mul (h.nat (k + 1)) hx)

theorem lincombGo (h : Hom A B R) (cs : List Int) : ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs →
    ∀ {p n : α} {p' n' : β}, R p p' → R n n' →
      R (S3N7.lincombGo A cs as p n) (S3N7.lincombGo B cs bs p' n') := by
  induction cs with
  | nil =>
    intro as bs _ p n p' n' hp hn
    exact h.sub hp hn
  | cons c cs ih =>
    intro as bs hab p n p' n' hp hn
    cases hab with
    | nil => exact h.sub hp hn
    | cons hx hrest =>
      cases c with
      | ofNat k => exact ih hrest (h.add hp (h.mul (h.nat k) hx)) hn
      | negSucc k => exact ih hrest hp (h.add hn (h.mul (h.nat (k + 1)) hx))

theorem lincomb (h : Hom A B R) (cs : List Int) {as : List α} {bs : List β} (hab : List.Forall₂ R as bs) :
    R (S3N7.lincomb A cs as) (S3N7.lincomb B cs bs) :=
  h.lincombGo cs hab (h.nat 0) (h.nat 0)

theorem chebGo (h : Hom A B R) {x : α} {y : β} (hx : R x y) : ∀ (n : Nat) {p c : α} {p' c' : β}, R p p' → R c c' →
    List.Forall₂ R (S3N7.chebGo A x n p c) (S3N7.chebGo B y n p' c')
  | 0, _, _, _, _, _, _ => List.Forall₂.nil
  | n + 1, _, _, _, _, hp, hc => List.Forall₂.cons hp (chebGo h hx n hc (h.sub (h.mul hx hc) hp))

theorem cheb (h : Hom A B R) {s : α} {s' : β} (hs : R s s') (n : Nat) :
    List.Forall₂ R (S3N7.cheb A s n) (S3N7.cheb B s' n) :=
  h.chebGo (h.sub (h.mul (h.nat 4) hs) (h.nat 2)) n (h.nat 1) (h.sub (h.mul (h.nat 2) hs) (h.nat 1))

theorem qGo (h : Hom A B R) {Ah Wh : α} {Ah' Wh' : β} (hA : R Ah Ah') (hW : R Wh Wh') :
    ∀ (n k : Nat) {p c : α} {p' c' : β}, R p p' → R c c' →
      List.Forall₂ R (S3N7.qGo A Ah Wh n k p c) (S3N7.qGo B Ah' Wh' n k p' c')
  | 0, _, _, _, _, _, _, _ => List.Forall₂.nil
  | n + 1, k, _, _, _, _, hp, hc =>
    List.Forall₂.cons hc (qGo h hA hW n (k + 1) hc
      (h.sub (h.mul (h.nat (2 * k + 1)) (h.mul hA hc)) (h.mul (h.nat (k * k)) (h.mul hW hp))))

theorem qlist (h : Hom A B R) (q0 : Nat) {p q w : α} {p' q' w' : β} (hp : R p p') (hq : R q q') (hw : R w w')
    (K : Nat) : List.Forall₂ R (S3N7.qlist A q0 p q w K) (S3N7.qlist B q0 p' q' w' K) :=
  List.Forall₂.cons (h.nat 1)
    (h.qGo (h.sub (h.mul (h.nat q0) hw) (h.mul hp hq))
      (h.mul (h.sub (h.nat (q0 * q0)) (h.mul hp hp)) (h.sub (h.nat (q0 * q0)) (h.mul hq hq))) K 1 (h.nat 1)
      (h.sub (h.mul (h.nat q0) hw) (h.mul hp hq)))

theorem nthD {d : α} {d' : β} (hd : R d d') : ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → ∀ k : Nat,
    R (S3N7.nthD d as k) (S3N7.nthD d' bs k)
  | _, _, List.Forall₂.nil, _ => hd
  | _, _, List.Forall₂.cons hx _, 0 => hx
  | _, _, List.Forall₂.cons _ hrest, k + 1 => nthD hd hrest k

theorem tl {as : List α} {bs : List β} (hab : List.Forall₂ R as bs) : List.Forall₂ R (S3N7.tl as) (S3N7.tl bs) := by
  cases hab with
  | nil => exact List.Forall₂.nil
  | cons _ hrest => exact hrest

theorem bil (h : Hom A B R) (b g : Nat) {Tp Tq : List α} {Tp' Tq' : List β} (hp : List.Forall₂ R Tp Tp')
    (hq : List.Forall₂ R Tq Tq') : ∀ cols : List (List (List Int)),
      R (S3N7.bil A b g Tp Tq cols) (S3N7.bil B b g Tp' Tq' cols)
  | [] => h.nat 0
  | _ :: cols => h.add (h.mul (h.lincomb _ hp) (h.lincomb _ hq)) (bil h b g hp hq cols)

theorem rootedGo (h : Hom A B R) (C : Cert) (b g : Nat) {Tp Tq Rs : List α} {Tp' Tq' Rs' : List β}
    (hp : List.Forall₂ R Tp Tp') (hq : List.Forall₂ R Tq Tq') (hR : List.Forall₂ R Rs Rs') :
    ∀ (blks : List (List (List (List Int)))) (k : Nat),
      R (S3N7.rootedGo A C b g Tp Tq Rs blks k) (S3N7.rootedGo B C b g Tp' Tq' Rs' blks k)
  | [], _ => h.nat 0
  | blk :: blks, k =>
    h.add (h.mul (h.mul (h.nat _) (Hom.nthD (h.nat 0) hR k)) (h.bil b g hp hq blk)) (rootedGo h C b g hp hq hR blks (k + 1))

theorem mkVar (h : Hom A B R) (C : Cert) (a b : Nat) {s : α} {s' : β} (hs : R s s') :
    VRel R (S3N7.mkVar A C a b s) (S3N7.mkVar B C a b s') :=
  ⟨h.add (h.int _) (h.mul (h.nat _) hs), h.sub (h.nat _) (h.add (h.int _) (h.mul (h.nat _) hs)), h.cheb hs _⟩

theorem rootedA (h : Hom A B R) (C : Cert) (r b g : Nat) {X Y : VarA α} {X' Y' : VarA β} (hX : VRel R X X')
    (hY : VRel R Y Y') {w : α} {w' : β} (hw : R w w') :
    R (S3N7.rootedA A C r b g X Y w) (S3N7.rootedA B C r b g X' Y' w') :=
  h.rootedGo C b g hX.T hY.T (h.qlist C.q0 hX.P hY.P hw C.K) _ 0

theorem penGo (h : Hom A B R) (q0 : Nat) {P : α} {P' : β} (hP : R P P') : ∀ (cs : List Int) (d : Nat) {Pp : α}
    {Pp' : β}, R Pp Pp' → R (S3N7.penGo A q0 P cs d Pp) (S3N7.penGo B q0 P' cs d Pp')
  | [], _, _, _, _ => h.nat 0
  | c :: cs, d, _, _, hPp => h.add (h.mul (h.mul (h.int c) (h.nat _)) hPp) (penGo h q0 hP cs (d - 1) (h.mul hPp hP))

theorem penA (h : Hom A B R) (C : Cert) (a b : Nat) {P : α} {P' : β} (hP : R P P') :
    R (S3N7.penA A C a b P) (S3N7.penA B C a b P') :=
  h.penGo C.q0 hP _ _ (h.nat 1)

theorem othersGo (h : Hom A B R) (C : Cert) (a b c0 : Nat) {Tt : List α} {Tt' : List β}
    (hT : List.Forall₂ R Tt Tt') : ∀ n : Nat,
      R (S3N7.othersGo A C a b c0 Tt n) (S3N7.othersGo B C a b c0 Tt' n)
  | 0 => h.nat 0
  | c + 1 => by
    refine h.add ?_ (othersGo h C a b c0 hT c)
    by_cases hc : c = c0
    · rw [if_pos hc, if_pos hc]
      exact h.nat 0
    · rw [if_neg hc, if_neg hc]
      exact h.mul (h.nat _) (h.lincomb _ hT)

theorem shareA (h : Hom A B R) (C : Cert) (a b c : Nat) {X : VarA α} {X' : VarA β} (hX : VRel R X X')
    {Do D : α} {Do' D' : β} (hDo : R Do Do') (hD : R D D') :
    R (S3N7.shareA A C a b c X Do D) (S3N7.shareA B C a b c X' Do' D') := by
  unfold S3N7.shareA
  by_cases hc : c = C.resc a b
  · rw [if_pos hc, if_pos hc]
    exact h.mul (h.nat _) (h.sub (h.mul (h.nat _) hDo)
      (h.mul (h.mul (h.nat 2) hD)
        (h.add (h.add (h.mul (h.nat _) (h.penA C a b hX.P))
          (h.mul (h.nat _) (h.add (h.rootedA C a b b hX hX (h.nat _)) (h.rootedA C b a a hX hX (h.nat _)))))
          (h.mul (h.nat _) (h.othersGo C a b c (Hom.tl hX.T) _)))))
  · rw [if_neg hc, if_neg hc]
    exact h.mul (h.mul (h.nat 2) hD) (h.mul (h.nat _) (h.lincomb _ (Hom.tl hX.T)))

theorem slackA (h : Hom A B R) (C : Cert) (a b c : Nat) {s1 s2 s3 : α} {t1 t2 t3 : β} (h1 : R s1 t1)
    (h2 : R s2 t2) (h3 : R s3 t3) : R (S3N7.slackA A C a b c s1 s2 s3) (S3N7.slackA B C a b c t1 t2 t3) := by
  have hU := h.mkVar C a b h1
  have hV := h.mkVar C a c h2
  have hT := h.mkVar C b c h3
  have hD := h.mul (h.mul hU.d hV.d) hT.d
  exact h.sub
    (h.sub
      (h.add (h.add (h.shareA C a b c hU (h.mul hV.d hT.d) hD) (h.shareA C a c b hV (h.mul hU.d hT.d) hD))
        (h.shareA C b c a hT (h.mul hU.d hV.d) hD))
      (h.mul (h.mul (h.nat _) hD)
        (h.add (h.add (h.rootedA C a b c hU hV hT.P) (h.rootedA C b a c hU hT hV.P)) (h.rootedA C c a b hV hT hU.P))))
    (h.imul _ (h.mul (h.mul (h.nat 2) hD) (h.nat _)))

theorem gramA (h : Hom A B R) (C : Cert) (a b c : Nat) {s1 s2 s3 : α} {t1 t2 t3 : β} (h1 : R s1 t1)
    (h2 : R s2 t2) (h3 : R s3 t3) : R (S3N7.gramA A C a b c s1 s2 s3) (S3N7.gramA B C a b c t1 t2 t3) := by
  have hU := h.mkVar C a b h1
  have hV := h.mkVar C a c h2
  have hT := h.mkVar C b c h3
  exact h.mul
    (h.sub (h.mul (h.nat _) (h.add (h.add (h.mul hU.P hU.P) (h.mul hV.P hV.P)) (h.mul hT.P hT.P)))
      (h.add (h.nat _) (h.mul (h.nat 2) (h.mul (h.mul hU.P hV.P) hT.P))))
    (h.mul (h.mul hU.d hV.d) hT.d)

end Hom

/-- info: 'S3N7.Hom.slackA' does not depend on any axioms -/
#guard_msgs in
#print axioms Hom.slackA

end S3N7
