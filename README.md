# Planar first-passage percolation: fluctuations, curvature and the KPZ scaling limit, in Lean

This repository contains research papers on first-passage percolation in the plane and a formalization in Lean 4 with
Mathlib of the main theorems of the continuum, square-lattice and landscape papers and of seven lattice drafts: about
508,000 lines of Lean, checked by Lean's kernel. The papers are proposed proofs written by an AI research agent; the
Lean code was written by AI agents, directed by Scott Armstrong. No part of this work has been refereed by human
mathematicians. What each kind of checking establishes is explained [below](#what-is-checked-and-how).

## The main result

Give each edge of the square lattice $\mathbb Z^2$ an independent random weight with law $\nu$ on $[0,\infty)$, and
let $T(u,v)$ be the least total weight of a lattice path from $u$ to $v$. Write $\mu(z)$ for the time constant,
$\mu(z)=\lim_k k^{-1}\,T(0,kz)$, and $g(\theta)=\mu(1,\theta)$. Assume that $\nu$ has a finite exponential moment and
is *useful*: the mass of $\nu$ at the minimum of its support is below $1/2$ (the bond percolation threshold) if that
minimum is $0$, and below the critical probability $\vec p_c$ of oriented percolation otherwise. Then:

1. **Fluctuations of order $|z|^{1/3}$.** The standard deviation of $T(0,z)$ and the mean error
   $\mathbb E\,T(0,z)-\mu(z)$ are bounded above and below by constant multiples of $|z|^{1/3}$, and
   $\mathbb P\big(|T(0,z)-\mu(z)|>C v^2|z|^{1/3}\big)\le e^{-v}$ for $v\ge 1$.
2. **Curvature of the limit shape.** The boundary of the limit shape is $C^2$, with positive, Hölder continuous
   curvature.
3. **The KPZ scaling limit.** Fix a slope $\theta\in[-1,1]$, and let $\ell_\theta$ be the tangent to the time constant
   in that direction. There are positive continuous functions $a_\theta,b_\theta$ with
   $b_\theta=g''(\theta)\,a_\theta^2/2$ such that the following holds. Measure the transverse coordinate in units of
   $a_\theta n^{2/3}$ and the time coordinate in units of $n$, and consider the field
   $$K^{(n)}(x,s;y,t)=\frac{\ell_\theta(v-u)-T(u,v)}{b_\theta\,n^{1/3}}$$
   as a random function of both endpoints $u=(x,s)$, $v=(y,t)$, $s<t$, in these coordinates. Then $K^{(n)}$ converges
   in law, uniformly on compact subsets of $\{s<t\}$, to the **directed landscape** of Dauvergne, Ortmann and Virág.
   This holds for every sequence of slopes $\theta_n\in[-1,1]$.

The Lean statements of items 2 and 3 use slopes $|\theta|\le1$; the other directions follow by the symmetries of
$\mathbb Z^2$.

Consequences, also proved in Lean:
- the centred passage times from one point to a distant column converge to $y\mapsto-(\mathcal L(0,0;y,1)+y^2)$,
  which is minus the Airy$_2$ process (this identification is cited from Matetski, Quastel and Remenik, (4.14), not
  formalized);
- the one-point fluctuations converge, with all their moments, to minus a GUE Tracy–Widom variable (by the one-point
  theorem here together with the theorem `mqrCdf_zeroWedge_eq_tracyWidomGUE` of KPZ-directed-landscape; the two are
  not combined into one Lean statement);
- profiles from continuous initial data $f$ with $f(x)\le C(1+|x|)$ converge, jointly with the field, to the KPZ fixed
  point $\sup_x\{f(x)+\mathcal L(x,0;y,t)\}$;
- near-geodesics converge to the geodesic of the landscape;
- the fields at two slopes converge jointly, to a sheared pair or to two independent landscapes, according to the
  separation of the slopes on the scale $n^{-1/3}$.

Separately, from the lattice estimates that fix the units, the profiles in tilted strips converge to two-sided
Brownian motion of variance two.

The paper that proves item 3, [*From planar first-passage percolation to the directed landscape*](paper/landscape/landscape.pdf),
assumes a list of lattice estimates (its Section 7.1). The Lean formalization proves those estimates from the other
papers here, so the Lean theorem assumes only the conditions on $\nu$ above.

**Read the statement yourself.** [`lean/Comparator/Landscape/Challenge.lean`](lean/Comparator/Landscape/Challenge.lean)
states item 3, together with existence and uniqueness of the law of the directed landscape and the facts that $g$ is
$C^2$ with $g''>0$ on $[-1,1]$, which the units need. It does so in about 300 lines that use only Mathlib: the lattice,
the passage time, oriented percolation, Brownian last-passage percolation, the Airy line ensemble, the Airy sheet and
the directed landscape are all defined in that one file, following Dauvergne, Ortmann and Virág. It is the best place
to start checking what has been proved.

## All results proved in Lean

"Proved in Lean" means: the exact Lean statement was approved by Scott Armstrong, its proof compiles with no `sorry`, it
uses no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`), and the whole library passed
a clean rebuild with every module replayed through Lean's kernel. There are 41 such theorems and 77 definitions fixed
with them, all listed with their sources in [`lean/frozen-anchors.json`](lean/frozen-anchors.json); their Lean files
are in [`lean/FPPFluctuations/Frozen/`](lean/FPPFluctuations/Frozen/).

| Model | What is proved | Paper | Theorems |
| --- | --- | --- | ---: |
| Square lattice, useful laws | $\|z\|^{1/3}$ fluctuations with matching upper and lower bounds, tails, $C^2$ limit shape with positive Hölder curvature | [planar](paper/planar/planar.pdf) | 4 |
| Square lattice, useful laws; the directed landscape | Theorem A and its consequences listed above; tightness, with the criterion for subsequential limits; and, for the continuum: a criterion for the directed landscape (Theorem B, in finite-wedge form), the Matetski–Quastel–Remenik scattering formula for finite wedges, and determinant martingales for the KPZ fixed point (Corollary 6.3) | [landscape](paper/landscape/landscape.pdf) | 11 |
| Square lattice, mass below $1/2$ at the minimum | for some $\varepsilon>0$, a $C^{1,1/2+\varepsilon}$ limit shape; for some $\varepsilon>0$, $c\|z\|^{1/4+\varepsilon}\le \mathrm{sd}\,T(0,z)\le C\|z\|^{1/2-\varepsilon}$; the fluctuation scale is set by the second differences of the time constant; under curvature bounds in a direction, fluctuations of order $n^{1/3}$ with tails of exponent $3/2$; and the intermediate results these rest on | [lattice drafts](paper/lattice/) | 22 |
| Rotation-invariant continuum model | $\mathbb E\exp\big[(\|T_s-\mu s\|/(Cs^{1/3}))^{3/2}\big]\le 2$ and $\mathrm{Var}\,T_s\le Cs^{2/3}$, for densities driven by white noise or by Poisson noise | [growth](paper/growth.pdf) | 4 |

The continuum model is the planar random metric of Armstrong and Bou-Rabee: a density bounded above and away from
zero that is a local, translation- and rotation-equivariant function of Gaussian white noise or of a Poisson process.
Of the 22 lattice theorems, one (a lower tail of exponent $3/2$ under a lower curvature bound) is a corollary derived
during the formalization and is stated in no paper, and three characterize the scales defined in the drafts.

## What is checked, and how

| Check | What it establishes | What it does not establish |
| --- | --- | --- |
| **Lean's kernel** (clean rebuild, axiom sweep, kernel replay of all 3,221 modules, at commit `01af24e1`) | Each of the 41 theorems is proved, as stated in Lean, from Mathlib and the dependencies below, with only the three standard axioms. | That the Lean statements say what the papers say. |
| **Comparator Challenges** ([`lean/Comparator/`](lean/Comparator/), 16 keys) | For 16 of the 41 theorems (the four continuum theorems, the seven main lattice theorems, the four square-lattice theorems and Theorem A), a self-contained statement written with Mathlib alone. `lake comparator` checks, with Lean's kernel and the independent kernels NanoDa and con-ron (as the Palomar registry does), that the repository proves exactly that statement. The first 15 passed on 13 December 2026 (commits `fa2304c` and `6f263d7`) and have not been re-run since. Theorem A (key `Landscape`) passed on 19 December 2026 at commit `f385e8b5`, judged the same way, with the Challenge compiled from source first: all three kernels accepted it (con-ron checked 133,396 declarations). | That the definitions written out in a Challenge are the right ones; but they are short enough to read. |
| **Statement approval and audits** | Scott Armstrong approved the exact Lean statement of each of the 41 theorems ([`lean/ledger/DECISIONS.md`](lean/ledger/DECISIONS.md)). Independent AI auditors compared statements with the papers; the ledger records these audits for 23 of the 41. | These are judgments, not machine checks. |
| **The papers** | Proposed proofs, written by an AI research agent. | They have not been refereed. Where a paper and the Lean differ, the Lean is the checked version. Rulings, departures from the papers (including changed hypotheses) and findings are recorded in [`lean/ledger/`](lean/ledger/) (DECISIONS, DEVIATIONS, FINDINGS, PLANAR-*). |

If you find a problem with a statement, a definition or a paper, please [open an issue](https://github.com/scottnarmstrong/FPP-fluctuations/issues).

## Building and checking it yourself

The toolchain is `leanprover/lean4:v4.35.0-rc2` with Mathlib at `065356127b`. From `lean/`:

```sh
lake exe cache get   # download the Mathlib build
lake build           # build the library (several CPU-hours: the dependencies add more than 400,000 lines of Lean)
Comparator/tools/verify.sh            # judge all 16 Challenges (needs bwrap)
Comparator/tools/verify.sh Landscape  # or only one
```

## The papers

| Paper | Pinned version | Pages |
| --- | --- | ---: |
| *Two sources and the fluctuation scale in planar first-passage percolation* | [PDF](paper/growth.pdf) · [TeX](paper/growth.tex) | 25 |
| Seven lattice drafts, formalized: regularity, intrinsic, power, scales, corridors, lattice, aperture | [`paper/lattice/`](paper/lattice/) | 127 |
| Five further lattice drafts, pinned but not formalized: microscopic, outward, peano, profiles, useful | [`paper/lattice/`](paper/lattice/) | 83 |
| *Fluctuations and curvature in planar first-passage percolation* | [PDF](paper/planar/planar.pdf) · [TeX](paper/planar/planar.tex) | 117 |
| *From planar first-passage percolation to the directed landscape* | [PDF](paper/landscape/landscape.pdf) · [TeX](paper/landscape/landscape.tex) | 28 |

The Lean follows these pinned versions (SHA-256 sums beside each). Later drafts, earlier versions, supplements and their
Bitcoin timestamps are indexed in [`research/README.md`](research/README.md).

## Dependencies and credit

- [Mathlib](https://github.com/leanprover-community/mathlib4).
- [FPP-variance](https://github.com/nitromannitol/FPP-variance) of Armstrong and Bou-Rabee: the libraries
  `IsotropicVariance` (the continuum model) and `CurvatureVariance` (lattice estimates).
- [FPP-Geodesics](https://github.com/nitromannitol/FPP-Geodesics) of Bou-Rabee (library `AhlbergHoffman`): the shape
  theorem, strict convexity of the limit shape, and the Harris and BK inequalities.
- [KPZ-directed-landscape](https://github.com/scottnarmstrong/KPZ-directed-landscape): Brownian motion, Fredholm
  determinants, the Airy kernel and the Tracy–Widom law, TASEP and the KPZ fixed point; the theorem
  `KPZIdentification.isDLLaw_iff_eq_dovFieldLaw`, which says that the law characterized by the finite-wedge formulas
  of Matetski, Quastel and Remenik is the directed landscape of Dauvergne, Ortmann and Virág; and almost sure
  uniqueness of landscape geodesics between fixed points. It includes the Dauvergne–Ortmann–Virág package contributed
  by Chris Janjigian, whose README credits the work it adapts (including Yuchen Liao's), and code adapted from
  Janjigian's [cjanjigi/KPZ](https://github.com/cjanjigi/KPZ).

## How this work was produced

The mathematical results in the papers were obtained by Astra 6.3, an AI research agent, in one session on
December 12–13, 2026; the complete transcript is in [`transcript/`](transcript/README.md). The Lean formalization was
written and audited by AI agents (OpenAI Codex and Anthropic Claude models), directed by Scott Armstrong, who approved
every theorem statement. The rules the agents followed are in [`AGENTS.md`](AGENTS.md).

## Repository layout

- [`lean/`](lean/): the Lean package (library `FPPFluctuations`); fixed statements in
  [`lean/FPPFluctuations/Frozen/`](lean/FPPFluctuations/Frozen/), Comparator Challenges in
  [`lean/Comparator/`](lean/Comparator/), rulings, findings and deviations in [`lean/ledger/`](lean/ledger/).
- [`paper/`](paper/): the pinned papers, with SHA-256 sums.
- [`research/`](research/): all drafts and earlier versions, with timestamps.
- [`transcript/`](transcript/README.md): the research session.
- [`hq/`](hq/): progress records from the formalization campaigns.

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).

## Author

Scott Armstrong, CNRS and Laboratoire Jacques-Louis Lions, Sorbonne Université; Courant Institute School of
Mathematics, Computing, and Data Science, New York University.

This work was supported by the European Research Council (ERC) under the European Union's Horizon Europe research and
innovation programme, grant agreement No. 101200828.
