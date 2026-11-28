module

public import S3N7
public import Certificates.CellA.Bound
public import Certificates.CellB1.Bound
public import Certificates.CellB2.Bound
public import Certificates.CellC1.Bound
public import Certificates.CellC2.Bound
public import Certificates.CellC3.Bound
public import Certificates.CellD.Bound

/-!
# The theorem for seven points from its certificates

The library `S3N7` proves the theorem from seven statements about the cells of the proof
(`S3N7.harmonic7_of`). This file derives these statements from the bounds of the seven certificates
(`N7Cert.A.bound`, …, `N7Cert.D.bound`). For every cell the kernel compares the certificate with the cell
(`S3N7.fitsExcl`, `S3N7.fitsCore`): the same classes and intervals, the penalty of the cell, and the sum of the
constants of the certificate over the 35 triples of points, which is the bound for the energy.

* `exclA`, `exclB1`, `exclB2`, `exclC2`, `exclC3`, `exclD`: every configuration of one of these six cells has an
  energy above `19 / 2`;
* `core`: in the cell c₁ the penalty is at most `50 (E - 19 / 2) + 1 / 600`;
* `harmonic7`: the theorem.
-/

@[expose] public section

namespace N7Cert

/-- **Cell a** (no inner product below `-19 / 20`): the energy exceeds `19 / 2`. -/
theorem exclA : S3N7.Excl S3N7.specA :=
  S3N7.excl_of_cert A.cert A.cls S3N7.specA A.bound (by decide +kernel)

/-- **Cell b₁** (one near pair, at most `-99 / 100`): the energy exceeds `19 / 2`. -/
theorem exclB1 : S3N7.Excl S3N7.specB1 :=
  S3N7.excl_of_cert B1.cert B1.cls S3N7.specB1 B1.bound (by decide +kernel)

/-- **Cell b₂** (one near pair, in `[-99 / 100, -19 / 20]`): the energy exceeds `19 / 2`. -/
theorem exclB2 : S3N7.Excl S3N7.specB2 :=
  S3N7.excl_of_cert B2.cert B2.cls S3N7.specB2 B2.bound (by decide +kernel)

/-- **Cell c₂** (two near pairs, one of them at most `-99 / 100`): the energy exceeds `19 / 2`. -/
theorem exclC2 : S3N7.Excl S3N7.specC2 :=
  S3N7.excl_of_cert C2.cert C2.cls S3N7.specC2 C2.bound (by decide +kernel)

/-- **Cell c₃** (two near pairs, none of them below `-99 / 100`): the energy exceeds `19 / 2`. -/
theorem exclC3 : S3N7.Excl S3N7.specC3 :=
  S3N7.excl_of_cert C3.cert C3.cls S3N7.specC3 C3.bound (by decide +kernel)

/-- **Cell d** (three near pairs): the energy exceeds `19 / 2`. -/
theorem exclD : S3N7.Excl S3N7.specD :=
  S3N7.excl_of_cert D.cert D.cls S3N7.specD D.bound (by decide +kernel)

/-- **Cell c₁** (two near pairs, both at most `-99 / 100`): the penalty is at most
`50 (E - 19 / 2) + 1 / 600`. -/
theorem core : S3N7.CoreBound :=
  S3N7.core_of_cert C1.cert C1.cls C1.bound (by decide +kernel)

/-- **The theorem for seven points on the three-sphere** (`S3N7.Harmonic7` of `S3N7/Statement.lean`): the square
with the orthogonal equilateral triangle consists of seven distinct points of the unit sphere of `ℝ⁴` and has
the harmonic energy `19 / 2`; every configuration of seven distinct points of the sphere has an energy of at
least `19 / 2`; and a configuration with the energy `19 / 2` arises from it by an orthogonal map and a
relabelling of the points. -/
theorem harmonic7 : S3N7.Harmonic7 :=
  S3N7.harmonic7_of exclA exclB1 exclB2 exclC2 exclC3 exclD core

/-- info: 'N7Cert.exclA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N7Cert.exclA
/-- info: 'N7Cert.exclB1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N7Cert.exclB1
/-- info: 'N7Cert.exclB2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N7Cert.exclB2
/-- info: 'N7Cert.exclC2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N7Cert.exclC2
/-- info: 'N7Cert.exclC3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N7Cert.exclC3
/-- info: 'N7Cert.exclD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N7Cert.exclD
/-- info: 'N7Cert.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N7Cert.core
/-- info: 'N7Cert.harmonic7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms N7Cert.harmonic7

end N7Cert
