module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import CurvatureVariance.Statements.Lattice.Config
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeTilt
public import FPPFluctuations.Frozen.Landscape.Defs.ProbeExponent
public import FPPFluctuations.Frozen.Landscape.Defs.SigmaProbeLength
public import FPPFluctuations.Frozen.Landscape.Defs.SigmaProbeSpacing
public import FPPFluctuations.Frozen.Landscape.Defs.StripPairLocus
public import FPPFluctuations.Frozen.Landscape.Defs.StripProfileIncrement
public import FPPFluctuations.Frozen.Landscape.Defs.SigmaProbeDomain

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter CurvatureVariance
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The real two-point moment in `eq:sigma`, on the domain of its expectation
(landscape.tex lines 843–849). -/
noncomputable def sigmaProbe (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (k : ℕ+) (θ : Slope)
    (_hdomain : SigmaProbeDomain P (sigmaProbeLength ζ k) (slopeTilt g θ)
      (sigmaProbeSpacing k)) : ℝ :=
  Real.sqrt (Real.pi / (2 * sigmaProbeSpacing k)) *
    ∫ w : stripPairLocus (sigmaProbeLength ζ k) (slopeTilt g θ) (sigmaProbeSpacing k),
      stripProfileIncrement w ∂P.comap Subtype.val

end FPPFluctuations.Landscape

end
