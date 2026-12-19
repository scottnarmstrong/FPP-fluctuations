/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.PNat.Basic
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Planar first-passage percolation converges to the directed landscape (Theorem A)

This is Theorem A (`th:lattice`) of `paper/landscape/landscape.tex`, stated with Mathlib and the
definitions below only. The paper assumes the lattice estimates of its Section `sec:precise`. Here
they are not assumed: the hypotheses are those on the weight law in `paper/planar/planar.tex`,
equation (U). The directed landscape is defined as in Dauvergne, Ortmann, Virag, *The directed
landscape*, arXiv:1812.00309v7: Brownian last passage percolation, the melon, the parabolic Airy
line ensemble, the Airy sheet, and then the landscape.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPFluctuationsChallenge

/-- The vertices of `ℤ^d = ℤ × ℤ^m`, `d = m + 1`. The product only indexes the `d` coordinates:
no direction is distinguished. -/
abbrev Vertex (m : ℕ) : Type := ℤ × (Fin m → ℤ)

/-- The nearest-neighbour graph of `ℤ^d`: `x` and `y` are adjacent when one is obtained from the
other by adding a unit coordinate vector. -/
def latticeGraph (m : ℕ) : SimpleGraph (Vertex m) :=
  SimpleGraph.fromRel fun x y => y = x + (1, 0) ∨ ∃ j : Fin m, y = x + (0, Pi.single j 1)

/-- The nearest-neighbour edges of `ℤ^d`. -/
abbrev Edge (m : ℕ) : Type := (latticeGraph m).edgeSet

/-- Weight configurations: a weight `ω e ≥ 0` on every nearest-neighbour edge. -/
abbrev Config (m : ℕ) : Type := Edge m → ℝ≥0

/-- The cost of a walk: the sum of the weights of its edges, with multiplicity. -/
def walkCost {m : ℕ} (ω : Config m) {u v : Vertex m} (p : (latticeGraph m).Walk u v) : ℝ≥0 :=
  (p.darts.map fun t => ω ⟨t.edge, t.edge_mem⟩).sum

/-- The first-passage time `T(u, v) = inf_π ∑_{e ∈ π} ω e` over the nearest-neighbour walks `π`
from `u` to `v`. -/
noncomputable def passageTime {m : ℕ} (ω : Config m) (u v : Vertex m) : ℝ≥0 :=
  ⨅ p : (latticeGraph m).Walk u v, walkCost ω p

/-- The open subgraph of bond percolation on `ℤ^d`: its edges are those of the set `S`. -/
def openGraph (m : ℕ) (S : Set (Edge m)) : SimpleGraph (Vertex m) :=
  SimpleGraph.fromEdgeSet ((↑) '' S)

/-- The space `ℝ^d`, `d = m + 1`, as the `L²` product `ℝ × ℝ^m`, which carries the Euclidean norm.
The product only indexes the `d` coordinates. -/
abbrev Pt (m : ℕ) : Type := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))

/-- A vertex as a point of `ℝ^d`. -/
def point {m : ℕ} (x : Vertex m) : Pt m :=
  WithLp.toLp 2 ((x.1 : ℝ), WithLp.toLp 2 fun j => (x.2 j : ℝ))

/-- The norms on `ℝ^d`: the seminorms that vanish only at `0`. -/
abbrev PtNorm (m : ℕ) : Type := {μ : Seminorm ℝ (Pt m) // ∀ x, μ x = 0 → x = 0}

/-- The weights are independent and identically distributed with law `F`: under the law `P` of the
configuration, the weights `ω e` of the nearest-neighbour edges are independent, each with law `F`.
This determines `P`: it is the product of copies of `F` over the edges. -/
def IsIIDWeights {m : ℕ} (P : Measure (Config m)) (F : Measure ℝ≥0) : Prop :=
  iIndepFun (fun (e : Edge m) (ω : Config m) => ω e) P ∧
    ∀ e : Edge m, HasLaw (fun ω : Config m => ω e) F P

/-- **The time constant**: a norm `μ` on `ℝ^d` such that, for every `x ∈ ℤ^d`, almost surely
`T(0, nx)/n → μ(x)` as `n → ∞`. This determines `μ`, by homogeneity and continuity. The paper takes
the limit of `E T(0, nx)/n` instead; when the weights have a finite mean, the two limits agree by
the subadditive ergodic theorem. -/
def IsTimeConstant {m : ℕ} (P : Measure (Config m)) (μ : PtNorm m) : Prop :=
  ∀ x : Vertex m, ∀ᵐ ω ∂P,
    Tendsto (fun n : ℕ => (passageTime ω 0 (n • x) : ℝ) / n) atTop (𝓝 (μ.1 (point x)))

/-- One open oriented step of bond percolation on `ℤ²`: `y = x + e₁` or `y = x + e₂`, along an
open edge (an edge of `S`). -/
def orientedOpenStep (S : Set (Edge 1)) (x y : Vertex 1) : Prop :=
  (y = (x.1 + 1, x.2) ∨ y = (x.1, x.2 + 1)) ∧ (openGraph 1 S).Adj x y

/-- `θ⃗(p)`: the probability, when each edge of `ℤ²` is open independently with probability `p`,
that infinitely many sites are reached from the origin by open oriented paths. -/
noncomputable def orientedPercolationProb (p : unitInterval) : ℝ≥0∞ :=
  setBernoulli (Set.univ : Set (Edge 1)) p
    {S | {x | Relation.ReflTransGen (orientedOpenStep S) 0 x}.Infinite}

/-- `p⃗_c = sup {p : θ⃗(p) = 0}`, the critical probability of oriented bond percolation on `ℤ²`
(planar.tex l.116). -/
noncomputable def orientedCriticalProb : ℝ :=
  sSup (Subtype.val '' {p : unitInterval | orientedPercolationProb p = 0})

/-- The minimum `inf supp F` of the support of the weight law: the largest `a` with
`F([0, a)) = 0`. -/
noncomputable def minWeight (F : Measure ℝ≥0) [IsProbabilityMeasure F] : ℝ≥0 :=
  sSup {a : ℝ≥0 | F (Iio a) = 0}

/-- The point `(a, b) ∈ ℝ²`, as a point of `Pt 1 = ℝ × ℝ^1` (Euclidean). -/
def pt2 (a b : ℝ) : Pt 1 := WithLp.toLp 2 (a, WithLp.toLp 2 fun _ : Fin 1 => b)

/-- The time constant in the slope chart, `g(t) = μ(1, t)` (landscape.tex l.108). -/
def slopeCost (μ : PtNorm 1) (t : ℝ) : ℝ := μ.1 (pt2 1 t)

/-! ### Last passage percolation and the directed landscape

DOV is Dauvergne, Ortmann, Virag, *The directed landscape*, arXiv:1812.00309v7. Rows are numbered
from `0`: row `i` here is row `i + 1` of DOV, and row `0` is the top row. -/

/-- A path from `(x, n)` to `(y, 1)` in the first `n` rows (DOV, Section 2.1, (9)-(10)), given by
its jump times `x = t 0 ≤ t 1 ≤ ... ≤ t n = y`: it starts on the bottom row `n - 1`, and it is on
row `n - 1 - j` from time `t j` to time `t (j + 1)`. -/
def IsPath (n : ℕ) (x y : ℝ) (t : Fin (n + 1) → ℝ) : Prop :=
  Monotone t ∧ t 0 = x ∧ t (Fin.last n) = y

/-- The row of the path at a time `s` before its end, in DOV's numbering `1, ..., n`: one plus the
number of jumps still to come. It is nonincreasing and right continuous in `s`. -/
noncomputable def rowAt {n : ℕ} (t : Fin (n + 1) → ℝ) (s : ℝ) : ℕ :=
  Finset.card {j : Fin n | s < t j.succ}

/-- The length `∫ df ∘ π` of a path (DOV, Section 2.1): the sum over the rows of the increment of
`f` along the time spent on that row. -/
def pathLength (f : ℕ → ℝ → ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j : Fin n, (f (j.rev : ℕ) (t j.succ) - f (j.rev : ℕ) (t j.castSucc))

/-- The last passage value `f[(x, n)^k → (y, 1)^k]` (DOV, Section 2.1): the supremum of the total
length of `k` paths from `(x, n)` to `(y, 1)` with `π_1 < π_2 < ... < π_k` on `(x, y)`. For `k = 1`
this is the last passage value `f[(x, n) → (y, 1)]`. Only the case of continuous rows, `x ≤ y` and
`k ≤ n` matters below. Then such paths exist and their lengths are bounded, so this is a true
supremum; for `k = 0` it is `0`. -/
noncomputable def lastPassage (f : ℕ → ℝ → ℝ) (n k : ℕ) (x y : ℝ) : ℝ :=
  sSup {r | ∃ t : Fin k → Fin (n + 1) → ℝ, (∀ i, IsPath n x y (t i)) ∧
    (∀ s ∈ Ioo x y, StrictMono fun i => rowAt (t i) s) ∧ r = ∑ i, pathLength f (t i)}

/-- Row `i < n` of the melon `W f` of the first `n` rows at time `t ≥ 0` (DOV, Section 2.2). DOV's
definition is `∑_{i < k} (W f)_i (t) = f[(0, n)^k → (t, 1)^k]` for `k = 1, ..., n`; this is its
solution for the single rows. -/
noncomputable def melon (f : ℕ → ℝ → ℝ) (n i : ℕ) (t : ℝ) : ℝ :=
  lastPassage f n (i + 1) 0 t - lastPassage f n i 0 t

/-- The rescaled melon `A^n` (DOV, Theorem 2.1),
`A^n_i (y) = n^{1/6} ((W f)_i (1 + 2 y n^{-1/3}) - 2 √n - 2 y n^{1/6})`. The melon has `n` rows and
lives on times `≥ 0`; the rows `i ≥ n` are set to `0` and negative times are replaced by `0`.
Neither convention is visible in the limit: for a given row and `y` in a compact set, neither is
used once `n` is large. -/
noncomputable def rescaledMelon (f : ℕ → ℝ → ℝ) (n i : ℕ) (y : ℝ) : ℝ :=
  if i < n then
    (n : ℝ) ^ (1 / 6 : ℝ) * (melon f n i (max 0 (1 + 2 * y * (n : ℝ) ^ (-(1 / 3) : ℝ)))
      - 2 * √n - 2 * y * (n : ℝ) ^ (1 / 6 : ℝ))
  else 0

/-- `P` is the law of the parabolic Airy line ensemble `(A_1, A_2, ...)` (DOV, Theorem 2.1): the
limit in law, uniformly on compact sets in each row, of the rescaled melons of `n` independent
standard Brownian motions. Here `μ` is the law of an infinite sequence `B` of independent Brownian
motions, and `A n` is the rescaled melon of the first `n` of them, as a random sequence of
continuous functions. `TendstoInDistribution` is Mathlib's convergence in law and includes
measurability. Its limit is the identity map on the space of sequences with the measure `P`, that
is, the law `P`. -/
def IsAiryLineEnsembleLaw (P : ProbabilityMeasure (ℕ → C(ℝ, ℝ))) : Prop :=
  ∃ (μ : ProbabilityMeasure (ℕ → C(ℝ≥0, ℝ))) (A : ℕ → (ℕ → C(ℝ≥0, ℝ)) → ℕ → C(ℝ, ℝ)),
    (∀ i, IsBrownianReal (fun t B => B i t) μ.toMeasure) ∧
    iIndepFun (fun i B => B i) μ.toMeasure ∧
    (∀ n B i y, A n B i y = rescaledMelon (fun j t => B j t.toNNReal) n i y) ∧
    TendstoInDistribution A atTop id (fun _ => μ.toMeasure) P.toMeasure

/-- `σ` is the law of the Airy sheet `S` (DOV, Definitions 1.2, 8.1). (i) `S(· + t, · + t)` has the
law of `S`. (ii) `S` can be coupled with a parabolic Airy line ensemble `A` so that
`S(0, ·) = A_1` and, almost surely, for all rational `x > 0`, `y`, `z` and all large `k`,
`A[(-√(k/(2x)), k) → (z, 1)] - A[(-√(k/(2x)), k) → (y, 1)] = S(x, z) - S(x, y)`. -/
def IsAirySheetLaw (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) : Prop :=
  (∀ t : ℝ, IdentDistrib (fun S : C(ℝ × ℝ, ℝ) => S.comp ⟨fun p => (p.1 + t, p.2 + t), by fun_prop⟩)
    id σ.toMeasure σ.toMeasure) ∧
  ∃ π : ProbabilityMeasure ((ℕ → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)),
    IsAiryLineEnsembleLaw (π.map Prod.fst) ∧ π.map Prod.snd = σ ∧
    ∀ᵐ w ∂π.toMeasure, (∀ y, w.2 (0, y) = w.1 0 y) ∧
      ∀ x y z : ℚ, 0 < x → ∀ᶠ k : ℕ in atTop,
        lastPassage (fun i => w.1 i) k 1 (-√(k / (2 * x))) z -
          lastPassage (fun i => w.1 i) k 1 (-√(k / (2 * x))) y = w.2 (x, z) - w.2 (x, y)

/-- The parameter space `ℝ⁴_↑ = {(x, s; y, t) : s < t}` (landscape.tex l.127; DOV, Section 1). -/
abbrev Domain : Type := {z : ℝ × ℝ × ℝ × ℝ // z.2.1 < z.2.2.2}

/-- The field `(x, y) ↦ L(x, s; y, t)` between two fixed times. -/
def slab (s t : ℝ) (h : s < t) (L : C(Domain, ℝ)) : C(ℝ × ℝ, ℝ) :=
  L.comp ⟨fun p => ⟨(p.1, s, p.2, t), h⟩, by fun_prop⟩

/-- The sheet `(x, y) ↦ r S(x / r², y / r²)` of scale `r` (DOV, Section 1, after Theorem 1.3). -/
noncomputable def scaledSheet (r : ℝ) (S : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  r • S.comp ⟨fun p => (p.1 / r ^ 2, p.2 / r ^ 2), by fun_prop⟩

/-- `P` is the law of the directed landscape `L` (DOV, Definitions 1.4, 10.1). With `S` an Airy
sheet: (i) `L(·, s; ·, s + r³)` has the law of the Airy sheet of scale `r`; (ii) these fields are
independent over disjoint time intervals; (iii) almost surely, for all `x`, `y` and `s < u < t`,
`L(x, s; y, t) = max_z (L(x, s; z, u) + L(z, u; y, t))`, and the maximum is attained. -/
def IsDirectedLandscapeLaw (P : ProbabilityMeasure C(Domain, ℝ)) : Prop :=
  (∃ σ : ProbabilityMeasure C(ℝ × ℝ, ℝ), IsAirySheetLaw σ ∧
    ∀ (s r : ℝ) (hr : 0 < r),
      IdentDistrib (slab s (s + r ^ 3) (lt_add_of_pos_right s (pow_pos hr 3))) (scaledSheet r)
        P.toMeasure σ.toMeasure) ∧
  (∀ (m : ℕ) (s t : Fin m → ℝ) (h : ∀ i, s i < t i),
    Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) →
    iIndepFun (fun i => slab (s i) (t i) (h i)) P.toMeasure) ∧
  ∀ᵐ L ∂P.toMeasure, ∀ (x y s u t : ℝ) (hsu : s < u) (hut : u < t),
    IsGreatest (range fun z => L ⟨(x, s, z, u), hsu⟩ + L ⟨(z, u, y, t), hut⟩)
      (L ⟨(x, s, y, t), hsu.trans hut⟩)

/-! ### The rescaled passage times -/

/-- The lattice site `(i, j) ∈ ℤ²`. -/
def vtx (i j : ℤ) : Vertex 1 := (i, fun _ => j)

/-- The tangent `ℓ_θ(z) = g(θ) z₁ + g'(θ) (z₂ - θ z₁)` to the time constant at the slope `θ`
(landscape.tex l.112). -/
noncomputable def tangent (g : PtNorm 1) (θ : ℝ) (z : Vertex 1) : ℝ :=
  slopeCost g θ * z.1 + deriv (slopeCost g) θ * (z.2 0 - θ * z.1)

/-- Linear interpolation of a function on `ℤ`: it agrees with `φ` at the integers and is affine in
between. -/
noncomputable def interp (φ : ℤ → ℝ) (r : ℝ) : ℝ :=
  (1 - Int.fract r) * φ ⌊r⌋ + Int.fract r * φ (⌊r⌋ + 1)

/-- The rescaled field `K^(n)(x, s; y, t)` at slope `θ` with units `a`, `b` (landscape.tex
l.113-121). At lattice sites `u`, `v` with `(x, s) = ((u₂ - θ u₁) / (a n^{2/3}), u₁ / n)` and
`(y, t) = ((v₂ - θ v₁) / (a n^{2/3}), v₁ / n)` it is `(ℓ_θ(v - u) - T(u, v)) / (b n^{1/3})`. For
other arguments it is interpolated: for each pair of columns `i = u₁`, `k = v₁` linearly in the
second coordinates `u₂ = θ i + a n^{2/3} x` and `v₂ = θ k + a n^{2/3} y`; then, at fixed `x` and
`y`, linearly in the column times `n s` and `n t`. When `n t - n s` is small this uses columns
`k ≤ i` as well; the formula for the pair `u`, `v` is the same there. -/
noncomputable def rescaledField (g : PtNorm 1) (θ a b : ℝ) (n : ℕ+) (ω : Config 1)
    (x s y t : ℝ) : ℝ :=
  interp (fun i => interp (fun k =>
    interp (fun u₂ => interp (fun v₂ =>
      (tangent g θ (vtx k v₂ - vtx i u₂) - passageTime ω (vtx i u₂) (vtx k v₂)) /
        (b * (n : ℝ) ^ (1 / 3 : ℝ)))
      (θ * k + a * (n : ℝ) ^ (2 / 3 : ℝ) * y))
      (θ * i + a * (n : ℝ) ^ (2 / 3 : ℝ) * x))
    (n * t)) (n * s)

/-- **Theorem A** (`th:lattice`, landscape.tex l.104-131): KPZ universality for planar first-passage
percolation. The weights are independent with law `F` on `[0, ∞)`, which has a finite exponential
moment, and whose atom at its minimum is below `1/2` if the minimum is `0` and below the oriented
critical probability otherwise; `g` is the time constant, and `g(θ) = g(1, θ)`. Then:
the directed landscape exists and is unique in law; `g(θ)` is `C²` with `g'' > 0` on `[-1, 1]`;
and there are positive continuous units `a`, `b` on `[-1, 1]` with `b = g'' a² / 2` such that, for
every deterministic sequence of slopes `θ n` in `[-1, 1]`, the rescaled fields (the random
continuous functions `K n` with the values `rescaledField`) converge in law to the directed
landscape in `C(ℝ⁴_↑, ℝ)` with the topology of uniform convergence on compact sets.

The units depend on `F` only: `F` determines `P` and `g`, and `a`, `b` are chosen before the slopes.
The paper gives them by `eq:units`, through the diffusivity `σ` of `eq:sigma`. This statement does
not include that formula, but it determines the units on `[-1, 1]`. At `x = y = 0` the field does
not involve `a` and is proportional to `1 / b`, and the limit there is not almost surely `0`, so
convergence for a constant sequence of slopes determines `b`. Then `b = g'' a² / 2` determines
`a`. -/
theorem rescaledField_tendsto_directedLandscape_of_useful (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (g : PtNorm 1) (hg : IsTimeConstant P g) :
    (∃! 𝓛 : ProbabilityMeasure C(Domain, ℝ), IsDirectedLandscapeLaw 𝓛) ∧
    ContDiff ℝ 2 (slopeCost g) ∧
    (∀ θ ∈ Icc (-1 : ℝ) 1, 0 < iteratedDeriv 2 (slopeCost g) θ) ∧
    ∃ a b : ℝ → ℝ, ContinuousOn a (Icc (-1) 1) ∧ ContinuousOn b (Icc (-1) 1) ∧
      (∀ θ ∈ Icc (-1 : ℝ) 1, 0 < a θ ∧ 0 < b θ ∧
        b θ = iteratedDeriv 2 (slopeCost g) θ * a θ ^ 2 / 2) ∧
      ∀ θ : ℕ+ → ℝ, (∀ n, θ n ∈ Icc (-1 : ℝ) 1) →
        ∃ K : ℕ+ → Config 1 → C(Domain, ℝ),
          (∀ n ω x s y t (h : s < t), K n ω ⟨(x, s, y, t), h⟩ =
            rescaledField g (θ n) (a (θ n)) (b (θ n)) n ω x s y t) ∧
          ∀ 𝓛 : ProbabilityMeasure C(Domain, ℝ), IsDirectedLandscapeLaw 𝓛 →
            TendstoInDistribution K atTop id (fun _ => P) 𝓛.toMeasure := by
  sorry

end FPPFluctuationsChallenge
