module

public import FPPFluctuations.Landscape.Main.Single.Reference.Parameters
public import FPPFluctuations.Landscape.Main.Single.Dual.Maxima

/-! Normalized generating and Brownian reference integrands (ls:306–310, 380–382). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- Normalized generating integrand for a choice of centered backward path (ls:306–310). -/
noncomputable def singleGeneratingIntegrand (t : ℝ) (ht : 0 < t) (f : FiniteWedge)
    (Y : BrownianField → C(ℝ, ℝ)) (R : ℕ) (p : SingleParameters) (w : BrownianField) : ℂ :=
  Complex.exp (singleEndpointExponent R (w.2 (-(R : ℝ))) (w.2 R)
    (heightChange t ht univ 0 0 w).toReal (centeredWedgeMaximum f (Y w)) p)

/-- Reference integrand after centering the Brownian output at zero (ls:310). -/
noncomputable def singleReferenceIntegrand (f : FiniteWedge) (R : ℝ)
    (p : SingleParameters) (B : C(ℝ, ℝ)) : ℂ :=
  Complex.exp (singleEndpointExponent R (B (-R)) (B R) 0 (centeredWedgeMaximum f B) p)

/-- Two complex tilts with the central parameter set to their sum (ls:380–382). -/
noncomputable def singleDiagonalIntegrand (R xLeft xRight value : ℝ) (p : ℂ × ℂ) : ℂ :=
  Complex.exp (singleEndpointExponent R xLeft xRight 0 value (p.1, p.2, p.1 + p.2))

end FPPFluctuations.Landscape.Single

end
