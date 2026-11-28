# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the statements that Lean takes from the certificates, and the analytic arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof has a computational part and an analytic part.

* Section 2 states the three statements (C1) to (C3) of the computational part: the separation of
  the points, the six cells whose configurations have an energy above $19/2$, and the bound for the
  penalty in the cell of the minimizer. It states the typed three-point bound behind the
  certificates as a theorem about points of the three-sphere and describes what the Lean kernel
  checks: the polynomial of a pattern, its arrays of Bernstein coefficients, and the trees of
  bisections with multipliers of the Gram determinant. The certificates are those of
  [Certificates](../Certificates).
* Section 3 contains the analytic arguments, the statements (A1) to (A7): the energy of the
  minimizer; the cap bound; chains and the cover by the seven cells; the local theorem, with its
  frame bound and its sum of squares; the lower bound; the case of equality. The Lean files are
  those of [LeanCode/S3N7](../LeanCode/S3N7).
* Section 4 lists the parts of the proof in Lean.
