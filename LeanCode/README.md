# LeanCode

The Lean code of the verification: the statement, the checkers with their soundness theorems, and
the analytic part of the proof. The certificates on which the checkers run are the Lean modules of
[Certificates](../Certificates). The folder is the source directory of four Lake libraries; the
module `S3N7.Statement` is the file `S3N7/Statement.lean`.

| Path | Files | Lines | Contents |
| --- | ---: | ---: | --- |
| [S3N7](S3N7), [S3N7.lean](S3N7.lean) | 17 | 4,822 | The theorem for seven points on the three-sphere: statement, separation, the checker of the cells with its soundness, analytic part. |
| [CAP](CAP) | 25 | 6,625 | Checkers for the Lean kernel with their soundness theorems (general library). |
| [N14](N14) | 4 | 1,769 | Trees of bisections of a box with multipliers of constraints: the checker and its soundness. |
| [CAPNumeral](CAPNumeral), [CAPNumeral.lean](CAPNumeral.lean) | 2 | 78 | The notation `hex% "…"` for large natural numbers. |

## How a computational statement is verified

A *checker* is a function with values in `Bool` that computes with natural numbers. Its
*soundness theorem* states what follows mathematically if the checker returns `true`. A module of
[Certificates](../Certificates) contains data and the theorem `checker data = true`, which the
Lean kernel proves by evaluating the checker (`decide +kernel`).

The checkers are the files [S3N7/Kernel.lean](S3N7/Kernel.lean),
[N14/Box/Kernel.lean](N14/Box/Kernel.lean),
[CAP/Subdivision/BernKernel.lean](CAP/Subdivision/BernKernel.lean),
[CAP/Wsos/Kernel.lean](CAP/Wsos/Kernel.lean), [CAP/UniPos/Kernel.lean](CAP/UniPos/Kernel.lean) and
[CAP/Core/Packed.lean](CAP/Core/Packed.lean). They import no file of Mathlib, so that a module with
data loads in a fraction of a second.

No file uses `native_decide`, `sorry` or an additional axiom. Most files of the folder `S3N7` test
during the build that their main theorems depend on the axioms `propext`, `Classical.choice` and
`Quot.sound` only (`#guard_msgs in #print axioms …`).

## The folder S3N7

The labels (C1) to (C3) and (A1) to (A7) are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).

| File | Contents |
| --- | --- |
| [Statement.lean](S3N7/Statement.lean) | The theorem as a proposition, `S3N7.Harmonic7`, in coordinates `Fin 7 → Fin 4 → ℝ`. It imports two files of Mathlib only. |
| [Separation.lean](S3N7/Separation.lean) | (C1): the certificate of the linear programming bound and the theorem `S3N7.separation`. |
| [Kernel.lean](S3N7/Kernel.lean) | The checker of the cells. A certificate (`Cert`); one program that computes the polynomial of a pattern over a type with sums, differences, products and natural constants (`slackA`), and the constraint (`gramA`); the check of the arrays of a pattern (`rootChk`), of a part of a tree (`partOk`) and of a certificate (`certOk`); the sum of the constants (`tripZ`). |
| [Hom.lean](S3N7/Hom.lean), [Reading.lean](S3N7/Reading.lean) | Soundness, first part: a relation that is compatible with the four operations is compatible with the program; the number that the kernel computes holds the coefficients of the polynomial (`read_slack`, `read_gram`). |
| [Tree.lean](S3N7/Tree.lean) | Soundness, second part: the parts of a tree (`part_good`, `split_walk`), and the statement of an accepted tree for the polynomial and its constraint (`patHolds_of`). |
| [Slack.lean](S3N7/Slack.lean) | The slack of a pattern as a function of three inner products (`lam`); the polynomial of the checker is `2 S D (λ - c)` (`slackA_eq`); the inequality of a pattern (`SlackHolds`, `slackHolds_of`). |
| [Typed.lean](S3N7/Typed.lean), [Cell.lean](S3N7/Cell.lean) | The typed three-point bound of a certificate (`cell_bound`), from the positivity of the rooted forms and the equation of the shares; the bound for labelled configurations of seven points (`CellBound`, `cellBound_of`). |
| [Spec.lean](S3N7/Spec.lean) | The seven cells (`specA`, …, `specD`) and the statements (C2), (C3) about them (`Excl`, `CoreBound`); (A4): from the bound of a certificate to these statements (`excl_of_cert`, `core_of_cert`). |
| [Basic.lean](S3N7/Basic.lean) | Configurations in coordinates and in Euclidean space; the energy does not depend on the labelling; separated configurations. |
| [Cover.lean](S3N7/Cover.lean) | (A2), (A3): the cap bound; chains, the labellings that order the most negative inner products; a chain of a separated configuration lies in one of the seven cells (`cover`). |
| [Local.lean](S3N7/Local.lean) | (A5): the local theorem `local_core`, with the frame bound (`frame_lower`) and the quadratic form (`quad_form`). |
| [Minimum.lean](S3N7/Minimum.lean) | (A6): the lower bound, with the inner products of the minimizer in the case of equality (`lower_and_contacts`). |
| [Cstar.lean](S3N7/Cstar.lean) | (A1): the square with the orthogonal triangle, its 21 distances and its energy $19/2$. |
| [Equality.lean](S3N7/Equality.lean) | (A7): rigidity, and `S3N7.harmonic7_of`, the theorem from the seven statements that the certificates provide. |

## The folders CAP and N14

| Path | Contents |
| --- | --- |
| [CAP/Core](CAP/Core) | Vectors and polynomials as packed natural numbers. |
| [CAP/Subdivision](CAP/Subdivision) | The sign of a polynomial in three variables on a box: arrays of Bernstein coefficients as packed numbers, the bisection of a box, and their soundness. |
| [N14/Box](N14/Box) | A polynomial inequality on the part of a box where constraints hold: trees of bisections whose leaves use multipliers of the constraints or lie outside the domain (`go`, `go_sound`). |
| [CAP/Wsos](CAP/Wsos) | The parts of the typed three-point bound on the three-sphere that the proof uses: numbers that stand for polynomials (`Rep`), the kernels of the rooted forms and their positivity (`Legendre.lean`, `Rooted.lean`, `RootedSum.lean`), a frame of the orthogonal complement of a point (`Sphere3.lean`), and the summation over pairs and triples of points (`TypedSum.lean`). |
| [CAP/UniPos](CAP/UniPos) | Lemmas on packed polynomials in one variable, which the files above import. |
| [CAP/Schema/LP](CAP/Schema/LP) | The linear programming bound on the three-sphere with a marked pair, `lp_marked`; its kernels as sums of squares. |
| [CAP/Schema/ThreePoint](CAP/Schema/ThreePoint) | A lemma on sums over pairs and triples of points. |
| [CAP/Transport](CAP/Transport) | The name under which the certificate modules import `hex%`. |

`hex% "1f"` denotes the same natural number as `0x1f` and is read in time that is linear in its
length up to a logarithmic factor. The reader is an elaborator, which Lake compiles to native
code; it only produces a numeral, and the kernel checks every theorem about that numeral.

## Names in the comments

The files of the folders `CAP`, `N14` and `CAPNumeral` were developed in a repository that contains
the verification of several theorems, and their comments use its names.

| Name | Meaning |
| --- | --- |
| `T7`; a run, a slack, cuts, table entries | The theorem for 14 points on the two-sphere, for which the checker of `N14/Box` was written, and the notions of its certificates. The proof for seven points uses this checker with one constraint, the Gram determinant, and without cuts and table entries. |
| `T8` | The theorem for nine points on the three-sphere, for which the files of `CAP/Wsos` were written. |
| `E2`, `E3`, `E11`, `E14`, …; the schemas `S1` to `S4` | Kinds of checkers of the library, for example `E11` for the sign of a polynomial in three variables on a box, and kinds of certificates: `S1` the linear programming bound, `S3` the typed three-point bound. |
| `certgen/…`, `N14/py/…`, the write-up | Documents and programs of the development, which are not part of this repository. |

## Differences from the development repository

The folders `CAP`, `N14` and `CAPNumeral` contain the files of the development repository that the
proof imports, without changes. The folder `S3N7` was written for this theorem.
