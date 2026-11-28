module

public import N14.Box.Kernel
public import CAP.Wsos.Kernel

/-!
# The typed three-point certificates for seven points on `S³`: the checker (`Init` only)

**Certificate.** A certificate (`Cert`) of a cell consists of integers: the sizes of the classes of points, the
degree `K`, for every pair class `(a, b)` an interval `[lo / q0, (lo + wid) / q0]` of inner products and a penalty
polynomial, for every root class `r` and every `k ≤ K` the columns of an integer factor of a positive semidefinite
block, the coefficients of the free shares, and one constant for every pattern `a ≤ b ≤ c` of classes.

**The slack of a pattern.** Let `u, v, t` be the inner products of a triple of points with the classes `a, b, c`,
in the intervals of the pair classes `(a, b)`, `(a, c)`, `(b, c)`, and let `s₁, s₂, s₃ ∈ [0, 1]` be their local
coordinates: `q0 * u = lo + wid * s₁`. The data of the certificate define the slack `λ (u, v, t)` of the pattern
(shares minus rooted forms). With `d_w = q0 - q0 * w` and `D = d_u * d_v * d_t`, the function

  `H = 2 * S * D * (λ - c)`

is a polynomial in `s₁, s₂, s₃` with integer coefficients (`S` is a natural number that clears all
denominators). The function `slackA` computes it over an *algebra* `Alg α`: a type with sums, differences,
products and natural constants. The same function is used

* with numbers modulo `2 ^ M` that stand for polynomials (Kronecker substitution, `algK`): this is what the kernel
  evaluates, and the result is the packed array of the coefficients of `H`;
* with natural numbers and sums in the place of differences (`algMaj`): a bound for the coefficients;
* with `max` and `+` (`algDeg`): bounds for the degrees;
* with real numbers and with polynomials, in the proofs.

**The check of a pattern** (`rootChk`). The coefficients of `H`, divided by `2 ^ r` and rounded down, are the
data of the checker of `CAP.Bernstein` on the box `[0, 1]³`; the same holds for the constraint
`- q0³ * G * D`, where `G` is the Gram determinant of `u, v, t`. The check compares the arrays of the two roots
with the numbers `X0` and `Y0` of the certificate.

**Trees** (`partOk`). A subdivision tree of `N14.Box.go` with the one constraint `G ≥ 0`, for the arrays that
arise from `X0`, `Y0` along a path of bisections.
-/

@[expose] public section

namespace S3N7

open CAP CAP.Bernstein

/-! ## Algebras -/

/-- A type with sums, differences, products and natural constants. -/
structure Alg (α : Type) where
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  nat : Nat → α

/-- An integer constant. -/
def Alg.int {α : Type} (A : Alg α) : Int → α
  | Int.ofNat k => A.nat k
  | Int.negSucc k => A.sub (A.nat 0) (A.nat (k + 1))

/-- The product of an integer constant and an element. -/
def Alg.imul {α : Type} (A : Alg α) : Int → α → α
  | Int.ofNat k, x => A.mul (A.nat k) x
  | Int.negSucc k, x => A.sub (A.nat 0) (A.mul (A.nat (k + 1)) x)

/-- Numbers modulo `2 ^ M`, for `pM = 2 ^ M` and `mM = 2 ^ M - 1`. -/
def algK (pM mM : Nat) : Alg Nat where
  add := Nat.add
  sub := fun a b => Nat.land (CAP.Wsos.subM pM mM a b) mM
  mul := fun a b => Nat.land (Nat.mul a b) mM
  nat := fun k => k

/-- Natural numbers, with sums in the place of differences. -/
def algMaj : Alg Nat where
  add := Nat.add
  sub := Nat.add
  mul := Nat.mul
  nat := fun k => k

/-- The larger one of two numbers. -/
def maxN (a b : Nat) : Nat := if a ≤ b then b else a

/-- The smaller one of two numbers. -/
def minN (a b : Nat) : Nat := if a ≤ b then a else b

/-- Bounds for degrees. -/
def algDeg : Alg Nat where
  add := maxN
  sub := maxN
  mul := Nat.add
  nat := fun _ => 0

/-! ## Lists -/

/-- Entry `i` of a list, or `d`. -/
def nthD {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nthD d xs i

/-- The list without its first entry. -/
def tl {α : Type} : List α → List α
  | [] => []
  | _ :: xs => xs

/-! ## The certificate -/

/-- A certificate of a cell. -/
structure Cert where
  /-- the number of classes -/
  nc : Nat
  /-- the numbers of points of the classes -/
  sizes : List Nat
  /-- the largest degree `k` of the kernels -/
  K : Nat
  /-- the denominator of the ends of the intervals -/
  q0 : Nat
  /-- `(lo, wid)` for the pair class `(a, b)`, `a ≤ b`: the interval `[lo / q0, (lo + wid) / q0]` -/
  ivs : List (List (Int × Nat))
  /-- the penalty of the pair class `(a, b)`, `a ≤ b`: the polynomial `(∑ i, pen i * t ^ i) / dq` -/
  pen : List (List (List Int))
  dq : Nat
  /-- a bound for the degrees of the penalties -/
  dp : Nat
  /-- for the root class `r` and for `k`: the columns of the factor of the block; a column is the list, over the
  classes `β`, of its coefficients in the basis of the pair class `{r, β}` -/
  blocks : List (List (List (List (List Int))))
  /-- for the pair class `(a, b)`, `a ≤ b`, and the class `c`: the coefficients of the free share -/
  shares : List (List (List (List Int)))
  /-- the class of the residual share of the pair class `(a, b)`, `a ≤ b` -/
  res : List (List Nat)
  /-- for the pattern `a ≤ b ≤ c`: its constant, times `2 ^ 40` -/
  cst : List (List (List Int))

namespace Cert

def iv (C : Cert) (a b : Nat) : Int × Nat := nthD (0, 1) (nthD [] C.ivs (minN a b)) (maxN a b)

def penc (C : Cert) (a b : Nat) : List Int := nthD [] (nthD [] C.pen (minN a b)) (maxN a b)

def share (C : Cert) (a b c : Nat) : List Int :=
  nthD [] (nthD [] (nthD [] C.shares (minN a b)) (maxN a b)) c

def resc (C : Cert) (a b : Nat) : Nat := nthD 0 (nthD [] C.res (minN a b)) (maxN a b)

def cstc (C : Cert) (a b c : Nat) : Int := nthD 0 (nthD [] (nthD [] C.cst a) b) c

/-- The constant of the pattern of three classes in any order. -/
def csts (C : Cert) (a b c : Nat) : Int :=
  C.cstc (minN a (minN b c)) (maxN (minN a b) (minN (maxN a b) c)) (maxN a (maxN b c))

def size (C : Cert) (c : Nat) : Nat := nthD 0 C.sizes c

/-- The number of the points of the class `c` besides a point of the class `a` and a point of the class `b`. -/
def mult (C : Cert) (a b c : Nat) : Nat :=
  Nat.sub (Nat.sub (C.size c) (if c = a then 1 else 0)) (if c = b then 1 else 0)

/-- `(k + 1) * (k + 2) * ⋯ * (k + d)` -/
def rise : Nat → Nat → Nat
  | 0, _ => 1
  | d + 1, k => Nat.mul (k + 1) (rise d (k + 1))

/-- The factor of the kernel `k` in a rooted form: `(K! / k!) * q0 ^ (2 * (K - k))`. -/
def fk (C : Cert) (k : Nat) : Nat := Nat.mul (rise (C.K - k) k) (Nat.pow C.q0 (2 * (C.K - k)))

/-- `K! * q0 ^ (2 * K)` -/
def kf (C : Cert) : Nat := Nat.mul (rise C.K 0) (Nat.pow C.q0 (2 * C.K))

def c3 (C : Cert) : Nat := Nat.mul C.dq (Nat.pow C.q0 C.dp)

def c2 (C : Cert) : Nat := Nat.mul C.kf (Nat.pow 2 80)

def c1 (C : Cert) : Nat := Nat.mul (Nat.mul C.c2 C.c3) C.q0

def c4 (C : Cert) : Nat := Nat.mul (Nat.mul C.kf (Nat.pow 2 40)) C.c3

def fs (C : Cert) : Nat := Nat.mul (Nat.mul (Nat.mul C.kf (Nat.pow 2 40)) 60) C.c3

end Cert

/-! ## The generic program -/

section Generic

variable {α : Type} (A : Alg α)

/-- `p - n + ∑ i, cs i * bs i`, with the positive and the negative coefficients collected apart. -/
def lincombGo : List Int → List α → α → α → α
  | [], _, p, n => A.sub p n
  | _ :: _, [], p, n => A.sub p n
  | c :: cs, b :: bs, p, n =>
    match c with
    | Int.ofNat k => lincombGo cs bs (A.add p (A.mul (A.nat k) b)) n
    | Int.negSucc k => lincombGo cs bs p (A.add n (A.mul (A.nat (k + 1)) b))

/-- `∑ i, cs i * bs i` -/
def lincomb (cs : List Int) (bs : List α) : α := lincombGo A cs bs (A.nat 0) (A.nat 0)

/-- `[prev, cur, x2 * cur - prev, …]` with `n` entries. -/
def chebGo (x2 : α) : Nat → α → α → List α
  | 0, _, _ => []
  | n + 1, prev, cur => prev :: chebGo x2 n cur (A.sub (A.mul x2 cur) prev)

/-- The Chebyshev polynomials `T 0, …, T (n - 1)` at `2 * s - 1`. -/
def cheb (s : α) (n : Nat) : List α :=
  chebGo A (A.sub (A.mul (A.nat 4) s) (A.nat 2)) n (A.nat 1) (A.sub (A.mul (A.nat 2) s) (A.nat 1))

/-- `[cur, (2 k + 1) * Ah * cur - k² * Wh * prev, …]` with `n` entries. -/
def qGo (Ah Wh : α) : Nat → Nat → α → α → List α
  | 0, _, _, _ => []
  | n + 1, k, prev, cur =>
    cur :: qGo Ah Wh n (k + 1) cur
      (A.sub (A.mul (A.nat (2 * k + 1)) (A.mul Ah cur)) (A.mul (A.nat (k * k)) (A.mul Wh prev)))

/-- The kernels `k! * q0 ^ (2 * k) * Q k` for `k ≤ K` at the inner products `p / q0`, `q / q0`, `w / q0`. -/
def qlist (q0 : Nat) (p q w : α) (K : Nat) : List α :=
  (fun Ah => A.nat 1 :: qGo A Ah
      (A.mul (A.sub (A.nat (q0 * q0)) (A.mul p p)) (A.sub (A.nat (q0 * q0)) (A.mul q q))) K 1 (A.nat 1) Ah)
    (A.sub (A.mul (A.nat q0) w) (A.mul p q))

/-- The sum, over the columns of a block, of the products of the two polynomials of a column. -/
def bil (β γ : Nat) (Tp Tq : List α) : List (List (List Int)) → α
  | [] => A.nat 0
  | col :: cols => A.add (A.mul (lincomb A (nthD [] col β) Tp) (lincomb A (nthD [] col γ) Tq)) (bil β γ Tp Tq cols)

/-- The sum over `k` of the factor, the kernel and the form of the block of `k`. -/
def rootedGo (C : Cert) (β γ : Nat) (Tp Tq Rs : List α) : List (List (List (List Int))) → Nat → α
  | [], _ => A.nat 0
  | blk :: blks, k =>
    A.add (A.mul (A.mul (A.nat (C.fk k)) (nthD (A.nat 0) Rs k)) (bil A β γ Tp Tq blk))
      (rootedGo C β γ Tp Tq Rs blks (k + 1))

/-- A variable: `P = q0 * w` for the inner product `w`, `d = q0 - P`, and the Chebyshev polynomials of its local
coordinate. -/
structure VarA (α : Type) where
  P : α
  d : α
  T : List α

/-- The variable of the pair class `(a, b)` with the local coordinate `s`. -/
def mkVar (C : Cert) (a b : Nat) (s : α) : VarA α :=
  (fun P => ⟨P, A.sub (A.nat C.q0) P, cheb A s (2 * C.K + 1)⟩)
    (A.add (A.int (C.iv a b).1) (A.mul (A.nat (C.iv a b).2) s))

/-- The rooted form of the root class `r` for the classes `β`, `γ`, times `K! * q0 ^ (2 * K) * 2 ^ 80`. -/
def rootedA (C : Cert) (r β γ : Nat) (X Y : VarA α) (w : α) : α :=
  rootedGo A C β γ X.T Y.T (qlist A C.q0 X.P Y.P w C.K) (nthD [] C.blocks r) 0

/-- `∑ i, cs i * q0 ^ (d - i) * P ^ i`, for the power `Pp` of `P` that belongs to the first coefficient. -/
def penGo (q0 : Nat) (P : α) : List Int → Nat → α → α
  | [], _, _ => A.nat 0
  | c :: cs, d, Pp => A.add (A.mul (A.mul (A.int c) (A.nat (Nat.pow q0 d))) Pp) (penGo q0 P cs (d - 1) (A.mul Pp P))

/-- The penalty of the pair class `(a, b)`, times `dq * q0 ^ dp`. -/
def penA (C : Cert) (a b : Nat) (P : α) : α := penGo A C.q0 P (C.penc a b) C.dp (A.nat 1)

/-- The sum of the free shares of the classes `c < n` other than `c0`, with their multiplicities. -/
def othersGo (C : Cert) (a b c0 : Nat) (Tt : List α) : Nat → α
  | 0 => A.nat 0
  | c + 1 =>
    A.add (if c = c0 then A.nat 0 else A.mul (A.nat (C.mult a b c)) (lincomb A (C.share a b c) Tt))
      (othersGo C a b c0 Tt c)

/-- The share of the pair class `(a, b)` for the class `c`, times `2 * S * D`; `Doth` is the product of the two
other factors of `D`. -/
def shareA (C : Cert) (a b c : Nat) (X : VarA α) (Doth D : α) : α :=
  if c = C.resc a b then
    A.mul (A.nat (60 / C.mult a b c))
      (A.sub (A.mul (A.nat C.c1) Doth)
        (A.mul (A.mul (A.nat 2) D)
          (A.add
            (A.add (A.mul (A.nat C.c2) (penA A C a b X.P))
              (A.mul (A.nat C.c3) (A.add (rootedA A C a b b X X (A.nat C.q0)) (rootedA A C b a a X X (A.nat C.q0)))))
            (A.mul (A.nat C.c4) (othersGo A C a b c (tl X.T) C.nc)))))
  else A.mul (A.mul (A.nat 2) D) (A.mul (A.nat C.fs) (lincomb A (C.share a b c) (tl X.T)))

/-- `2 * S * D * (λ - c)` for the pattern `(a, b, c)` at the local coordinates `s1, s2, s3`. -/
def slackA (C : Cert) (a b c : Nat) (s1 s2 s3 : α) : α :=
  (fun (U V T : VarA α) =>
    (fun (D : α) =>
      A.sub
        (A.sub
          (A.add (A.add (shareA A C a b c U (A.mul V.d T.d) D) (shareA A C a c b V (A.mul U.d T.d) D))
            (shareA A C b c a T (A.mul U.d V.d) D))
          (A.mul (A.mul (A.nat (240 * C.c3)) D)
            (A.add (A.add (rootedA A C a b c U V T.P) (rootedA A C b a c U T V.P)) (rootedA A C c a b V T U.P))))
        (A.imul (C.cstc a b c) (A.mul (A.mul (A.nat 2) D) (A.nat C.fs))))
      (A.mul (A.mul U.d V.d) T.d))
    (mkVar A C a b s1) (mkVar A C a c s2) (mkVar A C b c s3)

/-- The constraint of the pattern: `- q0³ * G * D`, where `G` is the Gram determinant. -/
def gramA (C : Cert) (a b c : Nat) (s1 s2 s3 : α) : α :=
  (fun (U V T : VarA α) =>
    A.mul
      (A.sub (A.mul (A.nat C.q0) (A.add (A.add (A.mul U.P U.P) (A.mul V.P V.P)) (A.mul T.P T.P)))
        (A.add (A.nat (Nat.pow C.q0 3)) (A.mul (A.nat 2) (A.mul (A.mul U.P V.P) T.P))))
      (A.mul (A.mul U.d V.d) T.d))
    (mkVar A C a b s1) (mkVar A C a c s2) (mkVar A C b c s3)

end Generic

/-! ## The check of a pattern -/

/-- The parameters of the check of a pattern. -/
structure PatP where
  /-- the degree in each variable -/
  n : Nat
  /-- slot width of the arrays of the trees -/
  V : Nat
  /-- slot width of the numbers that stand for polynomials -/
  W : Nat
  /-- the coefficients of `H` are below `2 ^ (aW - 1)` in absolute value -/
  aW : Nat
  /-- the coefficients of `H` are divided by `2 ^ r` -/
  r : Nat
  /-- the bound of the arrays of the root of `H`, in units of the binomial array -/
  A : Nat
  /-- the same three numbers for the constraint -/
  aWG : Nat
  rG : Nat
  AG : Nat
  /-- bits of a multiplier -/
  mb : Nat
  /-- a bound for the depth of the trees -/
  fuel : Nat

/-- The parameters of `CAP.Bernstein` for the box `[0, 1]³`. -/
def bP (n V aH A : Nat) : Params :=
  { n := n, V := V, aH := aH, th := 0, A := A,
    c1 := 0, w1 := 1, o1 := 0, q1 := 1, c2 := 0, w2 := 1, o2 := 0, q2 := 1, c3 := 0, w3 := 1, o3 := 0, q3 := 1 }

/-- The parameters of `CAP.Bernstein` for `H` and for the constraint. -/
def PatP.pH (Q : PatP) : Params := bP Q.n Q.V (Q.aW - Q.r) Q.A

def PatP.pG (Q : PatP) : Params := bP Q.n Q.V (Q.aWG - Q.rG) Q.AG

/-- The entries of width `W` of `T`, divided by `2 ^ r`, as entries of width `V`. -/
def reslot (W V r : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, acc, _ => acc
  | cnt + 1, T, acc, sh =>
    reslot W V r cnt (Nat.shiftRight T W)
      (Nat.add acc (Nat.shiftLeft (Nat.shiftRight (Nat.land T (mask W)) r) sh)) (Nat.add sh V)

/-- The data of `CAP.Bernstein` from the number `N` of a polynomial whose coefficients are below `2 ^ (a - 1)` in
absolute value: the coefficients plus `2 ^ (a - 1)`, divided by `2 ^ r`. -/
def narrow (Q : PatP) (a r N : Nat) : Nat :=
  reslot Q.W Q.V r (cube Q.n)
    (Nat.land (Nat.add N (Nat.mul (Nat.shiftLeft 1 (a - 1)) (ones Q.W (cube Q.n))))
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul Q.W (cube Q.n))) 1)) 0 0

/-- The number of `H`. -/
def kronH (C : Cert) (Q : PatP) (a b c : Nat) : Nat :=
  (fun pM => slackA (algK pM (pM - 1)) C a b c (Nat.shiftLeft 1 Q.W) (Nat.shiftLeft 1 (Nat.mul Q.W (Q.n + 1)))
      (Nat.shiftLeft 1 (Nat.mul Q.W (Nat.mul (Q.n + 1) (Q.n + 1)))))
    (Nat.shiftLeft 1 (Nat.mul Q.W (cube Q.n)))

/-- The number of the constraint. -/
def kronG (C : Cert) (Q : PatP) (a b c : Nat) : Nat :=
  (fun pM => gramA (algK pM (pM - 1)) C a b c (Nat.shiftLeft 1 Q.W) (Nat.shiftLeft 1 (Nat.mul Q.W (Q.n + 1)))
      (Nat.shiftLeft 1 (Nat.mul Q.W (Nat.mul (Q.n + 1) (Q.n + 1)))))
    (Nat.shiftLeft 1 (Nat.mul Q.W (cube Q.n)))

/-- The tests of the sizes: degrees, coefficients, widths. -/
def sizesOk (C : Cert) (Q : PatP) (a b c : Nat) : Bool :=
  Nat.ble (slackA algDeg C a b c 1 0 0) Q.n && Nat.ble (slackA algDeg C a b c 0 1 0) Q.n &&
  Nat.ble (slackA algDeg C a b c 0 0 1) Q.n &&
  Nat.ble (gramA algDeg C a b c 1 0 0) Q.n && Nat.ble (gramA algDeg C a b c 0 1 0) Q.n &&
  Nat.ble (gramA algDeg C a b c 0 0 1) Q.n &&
  Nat.blt (slackA algMaj C a b c 1 1 1) (Nat.shiftLeft 1 (Q.aW - 1)) &&
  Nat.blt (gramA algMaj C a b c 1 1 1) (Nat.shiftLeft 1 (Q.aWG - 1)) &&
  Nat.ble 1 Q.aW && Nat.blt Q.aW Q.W && Nat.ble Q.r (Q.aW - 1) &&
  Nat.ble 1 Q.aWG && Nat.blt Q.aWG Q.W && Nat.ble Q.rG (Q.aWG - 1) &&
  Nat.ble (Q.aW - Q.r) Q.V && Nat.ble (Q.aWG - Q.rG) Q.V

/-- The check of the roots of a pattern: `X0` and `Y0` are the arrays of `H / 2 ^ r` and of the constraint on
the box `[0, 1]³`. -/
noncomputable def rootChk (C : Cert) (Q : PatP) (a b c X0 Y0 : Nat) : Bool :=
  sizesOk C Q a b c &&
  rootIs Q.pH (narrow Q Q.aW Q.r (kronH C Q a b c)) X0 &&
  rootIs Q.pG (narrow Q Q.aWG Q.rG (kronG C Q a b c)) Y0

/-! ## Trees -/

/-- The parameters of `N14.Box.go` that the trees use: the bits of a multiplier and the bound of the constraint. -/
def PatP.run (Q : PatP) : N14.Box.Run :=
  { n := Q.n, V := Q.V, aH := Q.aW - Q.r, A := Q.A, PpM := 0, W := 0, t1 := [], t2 := [], t3 := [], sg := 0,
    aG := Q.aWG - Q.rG, AG := Q.AG, cuts := [], polys := [], mb := Q.mb, fuel := Q.fuel }

/-- The array of a node: the bisections of a path, the last one first. -/
noncomputable def walk (P : Params) : List (Nat × Nat) → Nat → Nat
  | [], X => X
  | (a, s) :: path, X => child P a s (walk P path X)

/-- The same for a list of arrays. -/
noncomputable def walks (P : Params) : List (Nat × Nat) → List Nat → List Nat
  | [], Ys => Ys
  | (a, s) :: path, Ys => N14.Box.childs P a s (walks P path Ys)

/-- The check of a part of a tree: the tree `s` is accepted for the arrays of the node of the path. -/
noncomputable def partOk (Q : PatP) (path : List (Nat × Nat)) (s X0 Y0 : Nat) : Bool :=
  N14.Box.go Q.run Q.pH (binomJ Q.pH) Q.fuel s (walk Q.pH path X0) (walks Q.pH path [Y0]) (fun _ => true)

/-- The condition on the slot width that the trees need. -/
def treeFit (Q : PatP) : Bool :=
  Nat.ble 1 Q.V && Nat.ble Q.n Q.V &&
  Nat.blt (Nat.mul (Nat.mul 2 (Nat.add Q.A (Nat.mul (Nat.shiftLeft 1 Q.mb) (Nat.succ Q.AG)))) (Nat.pow 2 (Nat.mul 3 Q.n)))
    (Nat.shiftLeft 1 (Q.V - 1))

/-! ## The certificate as a whole -/

/-- The tests of a pair class `(a, b)`: the interval lies below `1`, and the residual share exists. -/
def pairOk (C : Cert) (a b : Nat) : Bool :=
  Nat.ble 1 (C.iv a b).2 && decide ((C.iv a b).1 + Int.ofNat (C.iv a b).2 < Int.ofNat C.q0) &&
  Nat.blt (C.resc a b) C.nc && Nat.ble 1 (C.mult a b (C.resc a b)) &&
  Nat.beq (Nat.mul (60 / C.mult a b (C.resc a b)) (C.mult a b (C.resc a b))) 60

/-- There are two points with the classes `a` and `b`. -/
def present (C : Cert) (a b : Nat) : Bool :=
  if a = b then Nat.ble 2 (C.size a) else Nat.ble 1 (C.size a) && Nat.ble 1 (C.size b)

/-- The tests of the pair classes `(a, b)` for `b < n`. -/
def pairsRow (C : Cert) (a : Nat) : Nat → Bool
  | 0 => true
  | b + 1 => (!present C a b || pairOk C a b) && pairsRow C a b

/-- The tests of all pair classes `(a, b)` with `a < n`. -/
def pairsAll (C : Cert) : Nat → Bool
  | 0 => true
  | a + 1 => pairsRow C a C.nc && pairsAll C a

/-- Every list of a list has at most `n` entries. -/
def lensOk {α : Type} (n : Nat) : List (List α) → Bool
  | [] => true
  | b :: bs => Nat.ble b.length n && lensOk n bs

/-- The tests of a certificate that do not concern a pattern. -/
def certOk (C : Cert) : Bool :=
  Nat.ble C.K 8 && Nat.ble 1 C.q0 && Nat.ble 1 C.dq && pairsAll C C.nc && lensOk (C.K + 1) C.blocks

/-! ## The sum of the constants -/

/-- `f 0 + ⋯ + f (n - 1)` -/
def sumTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- The sum of the constants of the patterns over the triples of distinct labels `i, j, k < N`, for the classes
`cls` of the labels: six times the sum over the triples of points. -/
def tripZ (C : Cert) (cls : List Nat) (N : Nat) : Int :=
  sumTo (fun i => sumTo (fun j => sumTo (fun k =>
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then C.csts (nthD 0 cls i) (nthD 0 cls j) (nthD 0 cls k) else 0) N) N) N

end S3N7
