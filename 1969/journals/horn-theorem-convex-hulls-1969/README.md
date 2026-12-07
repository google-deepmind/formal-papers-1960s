# Formalization of `horn-theorem-convex-hulls-1969`

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of W. A. Horn, *"A Theorem on Convex Hulls"*, Journal of Research of the National Bureau of Standards—B. Mathematical Sciences, Vol. 73B, No. 4 (October–December 1969), pp. 307–308, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Theorem on Convex Hulls*
- **Author(s)**: W. A. Horn
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Mark 1.0.
- **Source**: `horn-theorem-convex-hulls-1969` (<https://doi.org/10.6028/jres.073b.030>, Journal of Research of the National Bureau of Standards—B. Mathematical Sciences, Vol. 73B, No. 4, 1969, pp. 307–308)
- **Source Paper License**: Creative Commons Public Domain Mark 1.0 (<https://creativecommons.org/publicdomain/mark/1.0/>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see <https://creativecommons.org/publicdomain/mark/1.0/>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `Papers/horn_theorem_convex_hulls_1969/Main.lean` under `namespace Papers.horn_theorem_convex_hulls_1969`.

| Source Result | Location | Lean Declaration |
| :--- | :--- | :--- |
| Standing diameter identity $\delta = \mathrm{diam}(S) = \mathrm{diam}(K)$ | §1 (`main.tex:52`) | `Papers.horn_theorem_convex_hulls_1969.diam_convexHull` |
| Standing boundary distance bound $\Delta = d(p, \partial K) \le \delta$ | §1 (`main.tex:53`) | `Papers.horn_theorem_convex_hulls_1969.infDist_frontier_convexHull_le_diam` |
| Boundary counterexample for $p \in (K \cap \partial K) \setminus S$ | §1 (`main.tex:46–48`) | `Papers.horn_theorem_convex_hulls_1969.boundary_counterexample` |
| **Theorem 1** (balls with radius $> R^*(p) = \delta^2/(2\Delta)$ and $p \in \partial B$ meet $S$) | §1–§2 (`main.tex:57, 64`, `73–120`) | `Papers.horn_theorem_convex_hulls_1969.theorem_1` |
| **Theorem 2** (balls with radius $> R(p) = R^*(p) + \delta$ containing $p$ meet $S$) | §1, §3 (`main.tex:58, 67`, `125–133`) | `Papers.horn_theorem_convex_hulls_1969.theorem_2` |
| Non-vacuous witness on the unit circle ($K = \text{unit disk}$) in $\mathbb{R}^2$ with $p = 0 \notin S$ | — | `Papers.horn_theorem_convex_hulls_1969.horn_unitDisk_witness` |

## Formalization Notes

- **Real inner product spaces**: Although Horn (1969) states the ambient space $E$ as a real Hilbert space (`main.tex:34, 44`), completeness of $E$ is not required in the proof (only orthogonal decomposition along a single unit vector $u$). Accordingly, the Lean theorems are formulated over any real inner product space (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`), and therefore apply in particular to every real Hilbert space (`[CompleteSpace E]`).
- **Degenerate ($0$-dimensional) spaces**: When `Subsingleton E` holds and $p \in K^\circ$, $K = E$ has empty frontier so `Metric.infDist p ∅ = 0` and $\delta^2 / (2\Delta) = 0$; `theorem_1` holds vacuously because every closed ball of positive radius has empty frontier, and `theorem_2` holds directly because $p \in S$. When `Nontrivial E` holds, `frontier (convexHull ℝ S)` is nonempty, $\Delta > 0$ (`infDist_frontier_convexHull_pos`), and $\delta > 0$ (`diam_pos_of_mem_interior_convexHull`).
- **Source notation note**: In §3 (`.source/main.tex:125`, matching `.source/paper.pdf`, p. 308), the opening sentence prints `radius r - R(p)`, a typographical slip for `r > R(p)` as stated in Theorem 2 (`main.tex:67`).
