# The minimal harmonic energy of 7 points on S³

This repository contains a Lean 4 formalization of the solution to the minimization problem of the harmonic energy of
$N=7$ points on the sphere $S^3$. The main theorem says that a square on a great circle together
with an equilateral triangle on the orthogonal great circle is the unique minimizer of the harmonic
energy, and that the minimal energy is $\frac{19}{2}$.

![The minimizer for 7 points on the three-sphere in a stereographic projection: two linked circles, which rotate about their axis.](Visualization/square-with-orthogonal-triangle.svg)

## Preliminaries

The *harmonic energy* of a configuration $Y=(y_1,\ldots,y_7)$ of seven distinct points on the unit
sphere $S^3\subset\mathbb{R}^4$ is

```math
E(Y)=\sum_{1\le i\lt j\le 7}\frac{1}{\lVert y_i-y_j\rVert^{2}}.
```

It is the electrostatic energy of unit charges at the points of $Y$: the potential of a point
charge in $\mathbb{R}^4$ is proportional to $1/r^2$.

In what follows, let $X=(x_1,\ldots,x_7)$ be the configuration that consists of the four points
$(\pm1,0,0,0)$ and $(0,\pm1,0,0)$ and of the three points

```math
\Bigl(0,\ 0,\ \cos\tfrac{2\pi k}{3},\ \sin\tfrac{2\pi k}{3}\Bigr),\qquad k=0,1,2:
```

a square on a great circle, and an equilateral triangle on the great circle of the orthogonal
plane.

## Formalized theorem

**Theorem.** The configuration $X$ from above has the following properties:

1. Every configuration $Y$ of 7 distinct points on $S^3$ satisfies $E(Y)\ge E(X)$, with equality
   if and only if $Y$ arises from $X$ by an orthogonal transformation and a relabelling of the
   points.
2. The minimal energy is $E(X)=\frac{19}{2}$.

`harmonic_energy_7_points_S3` is the Lean formulation of this theorem. The following declaration
is from [Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and
imports only Mathlib.

```lean
theorem harmonic_energy_7_points_S3 :
    IsUniqueMinimizer X ∧ E X = 19 / 2
```

<table><tr><td>

**Dependencies:** The proof of `harmonic_energy_7_points_S3` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`.

</td></tr></table>

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/S3N7/Statement.lean](LeanCode/S3N7/Statement.lean): the theorem in the coordinates of
  the proof, `S3N7.Harmonic7`.
- [Certificates/CellA/Bound.lean](Certificates/CellA/Bound.lean) and the modules `Bound` of the six
  other cells: the statements that the proof takes from its certificates, `N7Cert.A.bound`, …,
  `N7Cert.D.bound`.
- [Certificates/Theorem/Harmonic7.lean](Certificates/Theorem/Harmonic7.lean): the theorem
  `N7Cert.harmonic7 : S3N7.Harmonic7`.
- [LeanCode/S3N7/Equality.lean](LeanCode/S3N7/Equality.lean): the analytic part,
  `S3N7.harmonic7_of`.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [Certificates](Certificates) | The numerical certificates: 634 Lean modules with exact data, the kernel checks and the statements that follow from them. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the statements that Lean takes from the certificates, and the analytic arguments. |
| [LeanCode](LeanCode) | The Lean code of the verification: statement, checkers, soundness theorems, analytic part. |
| [Visualization](Visualization) | The animation above, an SVG file of 61 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To compile the library, the certificates and both
showcase files, run

```sh
lake exe cache get
LEAN_NUM_THREADS=8 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `LEAN_NUM_THREADS` is the number of
modules compiled at a time. With these settings, a complete build on Linux compiles the 684
modules of this repository on top of Mathlib in 4 minutes, which are 24 minutes of CPU time. It
needs up to 11 GB of memory, 7 GB of them for the largest module, and the `.lake` directory needs
about 8 GB of disk space.
