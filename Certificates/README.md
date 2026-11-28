# Certificates

The computational part of the proof consists of three statements, (C1) to (C3); they are stated in
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf), Section 2.
The statements (C2) and (C3) are established by certificates: exact data on which the Lean kernel
evaluates a checker. The checkers and the theorems that derive a mathematical statement from an
accepted check are in [LeanCode](../LeanCode). This folder holds the data: 634 Lean modules with
11.5 MB of source.

| Folder | Cell | Classes of points | Patterns | Nodes of the trees | Modules | Bound $-\,19/2$ | Main theorem |
| --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| [CellA](CellA) | a: no inner product below $-19/20$ | 7 | 1 | 1,375 | 29 | $5.763\cdot10^{-3}$ | `N7Cert.A.bound` |
| [CellB1](CellB1) | b₁: one near pair, at most $-99/100$ | 2, 5 | 3 | 2,137 | 14 | $1.397\cdot10^{-2}$ | `N7Cert.B1.bound` |
| [CellB2](CellB2) | b₂: one near pair, in $[-99/100,-19/20]$ | 2, 5 | 3 | 921 | 8 | $2.861\cdot10^{-3}$ | `N7Cert.B2.bound` |
| [CellC1](CellC1) | c₁: two near pairs, both at most $-99/100$; with a penalty | 2, 2, 3 | 8 | 3,436 | 39 | $-3.249\cdot10^{-5}$ | `N7Cert.C1.bound` |
| [CellC2](CellC2) | c₂: two near pairs, one of them at most $-99/100$ | 2, 2, 3 | 8 | 62,452 | 348 | $1.989\cdot10^{-3}$ | `N7Cert.C2.bound` |
| [CellC3](CellC3) | c₃: two near pairs, none of them below $-99/100$ | 2, 2, 3 | 8 | 26,024 | 153 | $3.691\cdot10^{-3}$ | `N7Cert.C3.bound` |
| [CellD](CellD) | d: three near pairs | 2, 2, 2, 1 | 13 | 5,507 | 42 | $5.151\cdot10^{-3}$ | `N7Cert.D.bound` |
| [Theorem](Theorem) | the statements (C2) and (C3), and the theorem in coordinates | | | | 1 | | `N7Cert.harmonic7` |

A pair of points with an inner product of at most $-17/20$ is *near*. The cells with their
intervals are those of Table 2 of the note; in Lean they are `S3N7.specA`, …, `S3N7.specD`
([LeanCode/S3N7/Spec.lean](../LeanCode/S3N7/Spec.lean)). The bound of a certificate is the sum of
its constants over the 35 triples of points. For six cells it exceeds $19/2$, which excludes the
cell. The certificate of the cell c₁, which contains the minimizer, bounds the energy minus a
penalty; its bound is the hypothesis of the local theorem.

The certificate of the statement (C1) consists of a few numbers: a polynomial of degree 2, a sum of
squares for a polynomial of degree 3, and four Bernstein coefficients. It is contained, with its
proof, in the library file [LeanCode/S3N7/Separation.lean](../LeanCode/S3N7/Separation.lean).

## The modules of a cell

A *pattern* is a triple of classes `a ≤ b ≤ c` for which three points with these classes exist; its
modules carry the digits `abc` in their names.

| Module | Contents |
| --- | --- |
| `Cert` | The certificate as a term of `S3N7.Cert`: the sizes of the classes, the degree `K`, the intervals and the penalties of the pair classes, the integer factors of the positive semidefinite blocks, the coefficients of the shares and the constants of the patterns. The classes `cls` of the seven labels, and the general tests of the certificate (`cert_ok`). |
| `R<abc>` | The parameters of the check of the pattern (`Q<abc>`), the arrays of its polynomial and of its constraint on the box `[0, 1]³` (`X<abc>`, `Y<abc>`), the test of the slot widths (`fit<abc>`), and the check that the two arrays are those that the checker computes from the certificate (`root<abc>`). |
| `T<abc>_<i>` | One part of the subdivision tree of the pattern, a tree of bisections with multipliers as one natural number, and the theorem that the checker accepts it for the arrays of a node of the tree (`p<abc>_n…`). The node is given by the path of bisections that leads to it from the root. |
| `Bound` | The statement module of the cell. For every pattern it combines the parts to the tree of the root (`g<abc>_n…`) and derives the inequality of the pattern (`slack<abc>`). Then the bound of the certificate: `bound : S3N7.CellBound cert cls`. |

The modules `Cert`, `R<abc>` and `T<abc>_<i>` are **data modules**: natural numbers in hexadecimal
notation (`hex% "…"`), a few definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating the checker on
the data. A data module imports the checker and the reader of the numerals only, and no file of
Mathlib. The modules `Bound` and [Theorem/Harmonic7.lean](Theorem/Harmonic7.lean) are **statement
modules**: they apply the soundness theorems of the library to the checks of the data modules.
Comparisons of small data, such as the classes of the triples of points, are evaluated by the kernel
there as well. The folder contains 779 evaluations by the kernel.

[Theorem/Harmonic7.lean](Theorem/Harmonic7.lean) is the file to read. For every cell it compares
the certificate with the cell (the same classes and intervals, the penalty of the cell, the sum of
the constants) and states the result: `N7Cert.exclA`, `exclB1`, `exclB2`, `exclC2`, `exclC3`,
`exclD` (the energy of every configuration of the cell exceeds $19/2$) and `N7Cert.core` (the
penalty of a configuration of the cell c₁ is at most $50\,(E-19/2)+1/600$). Then it applies the
analytic part: `N7Cert.harmonic7 : S3N7.Harmonic7`. The statement modules end with a test of the
axioms of their theorems (`#guard_msgs in #print axioms`), which fails the build if a theorem
depends on anything but `propext`, `Classical.choice` and `Quot.sound`.

## What the kernel evaluates for a pattern

The inequality of a pattern says that a function $\lambda$ of three inner products is at least a
constant $c$ on a box, at the points where the Gram determinant is nonnegative. After a change of
variables to the cube $[0,1]^3$ and a multiplication by a positive polynomial, $\lambda - c$
becomes a polynomial $H$ with integer coefficients of degree at most 13 or 17 in each variable, and the
Gram condition becomes a polynomial inequality $\Gamma \le 0$.

* `root<abc>` computes the coefficients of $H$ and of $\Gamma$ from the data of the certificate.
  The checker contains one program for this, which it runs with numbers that stand for polynomials
  (one natural number with a slot of 256 to 288 bits for every coefficient), with bounds for the
  sizes of the coefficients, and with bounds for the degrees. From the coefficients it forms the
  arrays of the Bernstein coefficients on the cube and compares them with `X<abc>` and `Y<abc>`.
* `p<abc>_n…` checks a part of the tree. At a bisection the checker passes from the arrays of a box
  to those of its two halves. At a leaf it tests one of three conditions: the Bernstein
  coefficients of $H$ are nonnegative; those of $H + \mu\,\Gamma$ are nonnegative for a multiplier
  $\mu \ge 0$ of the certificate; or those of $\Gamma$ are positive, so that the box contains no
  point of the domain.

All arithmetic is exact arithmetic with natural numbers, and every rounding is a rounding down of a
lower bound. The kernel keeps all intermediate arrays of an evaluation, so a tree is cut into parts
of at most a few hundred nodes, one part in a module. The trees of the 44 patterns have 101,852
nodes in 575 parts; 50,948 of the nodes are leaves, 32,921 of them with a multiplier.

## How the modules were generated

The certificates are those of a computer-assisted proof of the theorem. That proof checks the
inequality of a pattern by a subdivision in floating-point arithmetic with outward rounding, and
its certificates contain no trees: its checker searches while it verifies. Programs of the
development read those certificates, compute the arrays of the roots with the integer arithmetic of
the Lean checker, search the trees and the multipliers in the same arithmetic, replay every part,
and write the modules; the header of a module names the program. The trees that they found have
the same numbers of nodes as those of the floating-point checker. Nothing of this conversion is
trusted: the Lean kernel checks every module as it is, and the identity between the arrays of a
pattern and the data of its certificate is one of the kernel checks. The programs are not part of
this repository.

Every definition of data is marked `noncomputable`, so that Lean generates no code for it. The
mark does not change the definitions or the proofs.

## Table

| File | Contents |
| --- | --- |
| [patterns.tsv](patterns.tsv) | One line for each of the 44 patterns: its cell and folder, the number of triples of points with this pattern, its constant (as a multiple of $2^{-40}$ and as a decimal number), the degree of its polynomial, the widths of the slots, the units in which the coefficients are rounded down (in bits), and the numbers of nodes, of leaves of the three kinds and of parts of its tree, with its depth. |

The table is not read by Lean.
