# Three-dimensional first-passage percolation

The dimension here counts all three coordinates of the cubic lattice. Passage is undirected. The exponent near $0.24$ often discussed in connection with this problem concerns the standard deviation. For comparison, [Kelling, Ódor and Gemming](https://arxiv.org/abs/1701.03638) give a numerical estimate from a growth model with two spatial coordinates and one time coordinate. An identification of exponents between the models would require a universality result.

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

This is an AI-written research note under review. The authoring agent checked the argument, cited inputs and rendered pages. As a separate check, exact enumeration on two finite graphs with independent weights zero or two tested the covariance identity (2.6) and orthogonality within each exploration. Finite examples do not check the asymptotic argument. The note has no Lean verification, independent referee report or claim of priority.
