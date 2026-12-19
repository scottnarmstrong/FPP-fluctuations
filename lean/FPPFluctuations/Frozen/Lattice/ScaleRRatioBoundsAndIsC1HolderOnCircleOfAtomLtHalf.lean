module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Lattice.ScaleRRatioBoundsAndIsC1HolderOnCircleOfAtomLtHalf
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleR
public import FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- **intrinsic.tex Theorem regular (l.118–125)** — in the D regime (D-16(1)). Uniformly for
`|t| ≤ 1` and real `s ≥ r ≥ 1`: `c (s/r)^{1/10} ≤ R(s,t)/R(r,t) ≤ (s/r)^{1/2}` and
`R(s,t) ≥ c s^{1/4}`; and `μ` restricted to the Euclidean unit circle is `C^{1,1/2}`. -/
theorem scaleR_ratio_bounds_and_isC1HolderOnCircle_of_atom_lt_half (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c : ℝ, 0 < c ∧
      (∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
        c * (s / r) ^ ((1 : ℝ) / 10) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ (s / r) ^ ((1 : ℝ) / 2) * scaleR μ r t ∧
          c * s ^ ((1 : ℝ) / 4) ≤ scaleR μ s t) ∧
      IsC1HolderOnCircle μ (1 / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPLattice.Provider.scaleR_ratio_bounds_and_isC1HolderOnCircle_of_atom_lt_half F hexp hatom P hP μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
