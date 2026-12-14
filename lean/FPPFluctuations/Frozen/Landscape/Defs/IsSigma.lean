module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import CurvatureVariance.Statements.Lattice.Config
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeTilt
public import FPPFluctuations.Frozen.Landscape.Defs.ProbeExponent
public import FPPFluctuations.Frozen.Landscape.Defs.SigmaProbeLength
public import FPPFluctuations.Frozen.Landscape.Defs.SigmaProbeSpacing
public import FPPFluctuations.Frozen.Landscape.Defs.SigmaProbeDomain
public import FPPFluctuations.Frozen.Landscape.Defs.SigmaProbe

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter CurvatureVariance
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The positive continuous uniform limit in `lem:sigma`. For each tolerance, all
sufficiently large scales admit the real expectations at every slope and meet the
same tolerance (landscape.tex lines 839–861). -/
def is_sigma (P : Measure (Config 1)) [IsProbabilityMeasure P] (g : SmoothSlopeCost)
    (ζ : ProbeExponent) (σ : Slope → ℝ) : Prop :=
  Continuous σ ∧ (∀ θ, 0 < σ θ) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in (atTop : Filter ℕ+), ∀ θ : Slope,
      ∃ hd : SigmaProbeDomain P (sigmaProbeLength ζ k) (slopeTilt g θ) (sigmaProbeSpacing k),
        |sigmaProbe P g ζ k θ hd - σ θ| < ε

end FPPFluctuations.Landscape

end
