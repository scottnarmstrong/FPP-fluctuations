module

public import KPZDirectedLandscape.Frozen.Defs.EvolveWedge
public import FPPFluctuations.Frozen.Landscape.Defs.BrownianTest

/-! Landscape campaign frozen definition (D-32, landscape.tex Corollary 6.3). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape

/-- The test of the KPZ fixed point `h_t = 𝔥_t(f)` from a finite wedge,
`h_0 = f` (landscape.tex lines 225–229 and 600–606). -/
noncomputable def wedgeTest (ν : ProbabilityMeasure C(ℝ, ℝ)) (lam mu : Ioi (0 : ℝ))
    (f : FiniteWedge) (t : ℝ) (K : Field) : ℝ≥0∞ :=
  if ht : 0 < t then brownianTest ν lam mu id (evolveWedge K f 0 t ht)
  else brownianTest ν lam mu (fun x : f.sites => (x : ℝ)) f.height

end FPPFluctuations.Landscape

end
