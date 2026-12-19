module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strict
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleR
public import FPPFluctuations.Frozen.Lattice.Defs.ScaleB
import FPPFluctuations.Lattice.ScScale.Envelope
import FPPFluctuations.Lattice.ScScale.Testing

/-! Provider for
`FPPLattice.isLUB_scaleB`
(scales.tex:90-92; D-30). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice.Provider

open CurvatureVariance

theorem isLUB_scaleB (μ : PtNorm 1) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 1 ≤ s) (t : ℝ) :
    IsLUB ((fun m : ℝ => (s / m) ^ ρ * scaleR μ m t) '' Icc 1 s) (scaleB μ ρ s t) :=
  by
    refine isLUB_csSup ⟨_, 1, ⟨le_rfl, hs⟩, rfl⟩ ⟨envelopeB μ ρ 1 s t, ?_⟩
    rintro _ ⟨m, ⟨hm, hms⟩, rfl⟩
    simpa only [scaleRA_one] using le_envelopeB μ hρ one_pos hm hms t

end FPPLattice.Provider

end
