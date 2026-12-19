module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Lattice.FirstHitPosteriorCollisionGeOfAtomLtHalf
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleR
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance

/-- **regularity.tex Theorem collision (l.131–137; setup l.117–129)** — in the D regime (D-16(1)).
For a measurably chosen self-avoiding geodesic `γ` from `0` to `(n, [nt])`, let `Y_i` be its
height at the first visit to column `i` and `𝓕_i` the σ-field of the edges with both endpoints in
`{x₁ ≤ i}`; `p_i(y) = P(Y_i = y | 𝓕_i)`. Over the middle third `I_n = [n/3, 2n/3] ∩ ℤ` (written
`Icc ⌈n/3⌉ ⌊2n/3⌋` with integer division), the averaged collision mass `|I_n|⁻¹ Σ_i Σ_y E p_i(y)²`
is at least `c n^θ / W_n`, `W_n = R(n,t)²`, for all large `n`, uniformly in `|t| ≤ 1` and in the
choice of `γ`. The first conjunct records that such a measurable choice exists. -/
theorem firstHitPosterior_collision_ge_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ θ c : ℝ, 0 < θ ∧ 0 < c ∧ ∃ N : ℕ, ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
      (∃ γ : Config 1 → (latticeGraph 1).Walk 0 (vtx n (round ((n : ℝ) * t))),
        (∀ p, MeasurableSet {ω | γ ω = p}) ∧
        ∀ᵐ ω ∂P, (γ ω).IsPath ∧
          walkCost ω (γ ω) = passageTime ω 0 (vtx n (round ((n : ℝ) * t)))) ∧
      ∀ γ : Config 1 → (latticeGraph 1).Walk 0 (vtx n (round ((n : ℝ) * t))),
        (∀ p, MeasurableSet {ω | γ ω = p}) →
        (∀ᵐ ω ∂P, (γ ω).IsPath ∧
          walkCost ω (γ ω) = passageTime ω 0 (vtx n (round ((n : ℝ) * t)))) →
        c * (n : ℝ) ^ θ / scaleR μ n t ^ 2 ≤
          (∑ i ∈ Finset.Icc (((n : ℤ) + 2) / 3) (2 * (n : ℤ) / 3), ∑' y : ℤ,
            ∫ ω, (P[({ω' | (γ ω').support.find? (fun x => x.1 == i) = some (vtx i y)} :
                  Set (Config 1)).indicator (fun _ => (1 : ℝ)) |
                ⨆ e : {e : Edge 1 // ∀ x ∈ (e : Sym2 (Vertex 1)), x.1 ≤ i},
                  MeasurableSpace.comap (fun ω' : Config 1 => ω' e.1) inferInstance] ω) ^ 2 ∂P) /
            (Finset.Icc (((n : ℤ) + 2) / 3) (2 * (n : ℤ) / 3)).card :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPLattice.Provider.firstHitPosterior_collision_ge_of_atom_lt_half F hexp hatom P hP μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
