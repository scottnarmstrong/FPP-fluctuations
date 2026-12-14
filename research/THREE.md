# Three-dimensional first-passage percolation

The dimension here counts all three coordinates of the cubic lattice. Passage is undirected. The exponent near $0.24$ often discussed in connection with this problem concerns the standard deviation. For comparison, [Kelling, Ódor and Gemming](https://arxiv.org/abs/1701.03638) give a numerical estimate from a growth model with two spatial coordinates and one time coordinate. An identification of exponents between the models would require a universality result.

## An upper bound from one transverse width

[Widths v1](archive/20261214T130444Z/widths.pdf) · [TeX](archive/20261214T130444Z/widths.tex) · [Hashes and receipts](README.md#three-dimensions)

For independent identically distributed nearest-neighbor weights with a useful law and a finite exponential moment, choose any direction $e$ minimizing the time constant $\mu$ on the Euclidean unit sphere. For $x$ a nearest lattice site to $ne$, Theorem A gives

$$
\sqrt{\operatorname{Var} T_x}+\mathbb E T_x-\mu(x)\le n^{1/3+o(1)}.
$$

The result applies more generally under (1.1), a quadratic lower bound on the defect from a supporting plane in **one** transverse coordinate. The proof works in every dimension $d\ge 2$. The minimizing direction need not be a coordinate axis. This is an upper bound and does not identify an exponent.

Theorem B treats symmetric sections at a single scale. Write $\sigma$ for any supporting linear form at $e$. In the plane $\ker \sigma$ take all displacements $v$ for which $\mu(e+v)+\mu(e-v)-2\mu(e)\le2t$. If its inner and outer radii are $w_1$ and $w_2$, then in dimension three

$$
w_1^4w_2\ge c_\varepsilon t^{4+\varepsilon}.
$$

In particular no point has a three-dimensional normal cone. When $w_2=O(\sqrt{t})$ at all small heights, the defect from the supporting plane is at most $C_\varepsilon |v|^{8/7-\varepsilon}$. The restriction by itself allows ridges and flat sides.

### How to check the proof

* Section 2 derives the geometry from Theorem C. Two nearly supporting forms give (2.4). A tube then contains enough heavy edges for the covariance lower bound (2.6).
* Lemma 4.2 integrates visits of one selected minimizing path over a delay. Check that lowering the chosen weights preserves that path, leaves the earlier visit visible and rules out any visit past the block. The lemma allows ties within each family.
* Equations (5.4) and (5.7) compare the cost of a lattice translation with the square of the putative fluctuation size. The grouping in Lemma 5.2 controls transverse motion even when the shape is asymmetric.
* Section 7 excludes failure at a diverging tail parameter before Section 9 uses compactness. In Proposition 9.1 the initial and final prices are split with opposite signs in the two applications of Proposition 4.3.
* Section 10 divides a longer path by the Borsuk–Ulam argument in [Tran and Yu, Lemma 2.1](https://arxiv.org/abs/2112.06896). The order of choosing the number of divisions, the gap lengths and the relocation error matters.
* The translation and endpoint price method draws on [Planar v6](archive/20261214T084953Z/planar.pdf), Sections 3–8. The argument for a single chosen path and the use of curve division in higher dimensions build on the December 13 working notes cited in the paper. All needed arguments are given here.

### Status

This is an AI-written research note under review. The authoring agent checked the argument, the cited inputs and the rendered pages. [Exact finite tests](checks/widths_translation.py) enumerate 5,120 input cases on a triangular prism and a seven-cycle. They check product measure after copying, the pathwise charge for lost copies, and the inequality in Proposition 4.3. They include zero weights, ties and actual increases in path cost. They do not address convergence or prove the theorem. There is no independent referee report, Lean verification or claim of priority.


## A lower bound over a ball

[Shells v1](archive/20261214T124358Z/shells.pdf) · [TeX](archive/20261214T124358Z/shells.tex) · [Hashes and receipts](README.md#three-dimensions)

Let $T_v$ be the time from the origin to $v$ and $h(v)=\mathbb E T_v$. For independent identically distributed nonnegative edge weights of a useful law, with the minimum of six weights in $L^2$, Theorem A gives

$$
\max_{|v|\le N}\operatorname{Var} T_v \ge c(\log N)^{2/3}.
$$

The maximum allows the vertex and its direction to vary. The argument leaves open a positive power of $N$ and the divergence of the variance along a prescribed axis.

Theorem B uses only a finite first moment of the minimum of six weights. It compares the length of an interval containing three quarters of the law at one particular endpoint with the largest lower deviation in $L^p$ over the ball. That endpoint minimizes $h(x)/|x|$ and has $N/2\le |x|\le N$. It need not maximize the variance. Theorem C restricts the directions to a narrowing region around a ray with a quadratic supporting inequality, under a second moment condition on the minimum of three weights.

### How to check the proof

* Equation (1.3) uses minimization at finite distance. Section 4 chooses the shells by distance from the target so that the comparison stays inside the ball. In Lemma 4.1 the first arrival at a cube uses no edges internal to the cube.
* Lemma 2.1 reads an edge when its first endpoint is finalized. At that time the decision to retain the edge is already determined. Orthogonality is used separately in the two orders. The two explorations can be dependent.
* Section 3 compares the two observed distances on a heavy edge of a minimizing path. The lower tail estimate counts candidate edges in expectation. It does not impose a deterministic tube on every geodesic.
* [Jacquet, Theorem 1.5 and Lemma A.2](https://arxiv.org/abs/2310.04091v1) supply the heavy edges and a path length bound. The extra directional result uses [Damron and Kubota, Proposition 1.1 and Theorem 2.1](https://arxiv.org/abs/1406.3105v3). No planar exponent or regularity theorem is used.

### Status

This is an AI-written research note under review. The authoring agent checked the argument, cited inputs and rendered pages. As a separate check, [exact enumeration](checks/shells_exploration.py) on two finite graphs with independent weights zero or two tested the covariance identity (2.6) and orthogonality within each exploration. Finite examples do not check the asymptotic argument. The note has no Lean verification, independent referee report or claim of priority.
