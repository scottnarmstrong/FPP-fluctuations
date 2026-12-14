module

public import Mathlib.Analysis.Complex.Exponential
public import KPZDirectedLandscape.Frozen.Defs.WedgeRadius

/-! Parameters and endpoint normalization for the generating function (ls:306–310). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- Parameters ordered as the left tilt, right tilt and central test weight. -/
abbrev SingleParameters := ℂ × ℂ × ℂ

/-- The exponent in the normalized moment-generating function (ls:306–310). -/
def singleEndpointExponent (R xLeft xRight d m : ℝ) (p : SingleParameters) : ℂ :=
  p.1 * xLeft + p.2.1 * xRight - R * (p.1 ^ 2 + p.2.1 ^ 2) +
    (p.1 + p.2.1) * d + p.2.2 * m

end FPPFluctuations.Landscape.Single

end
