module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Lattice.IsLUBScaleB
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleR
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleB

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- **Characterization of `scaleB`** (scales.tex (base), l.90–92). For `0 < ρ` and `s ≥ 1`,
`scaleB μ ρ s t` is the least upper bound of `{(s/m)^ρ R(m,t) : 1 ≤ m ≤ s}`: the set is
nonempty (`m = 1`) and bounded above, so the `sSup` in the definition is a true supremum, not a
junk value. -/
theorem isLUB_scaleB (μ : PtNorm 1) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 1 ≤ s) (t : ℝ) :
    IsLUB ((fun m : ℝ => (s / m) ^ ρ * scaleR μ m t) '' Icc 1 s) (scaleB μ ρ s t) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPLattice.Provider.isLUB_scaleB μ hρ hs t
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPLattice

end
-- FROZEN_ANCHOR_SUFFIX_END
