module

public import FPPFluctuations.Landscape.Main.Single.Test.Defs
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedge

/-! The canonical finite-wedge test process (ls:225–229, 387–390). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- The evolution has the prescribed initial wedge at time zero (ls:225–229). -/
noncomputable def singleWedgeEvolution (f : FiniteWedge) (t : ℝ≥0) (K : Field) : Barrier :=
  if ht : 0 < (t : ℝ) then fun y => (evolveWedge K f 0 t ht y : EReal) else wedgeBarrier f

/-- The canonical nonnegative version of the process in eq:mart (ls:387–390). -/
noncomputable def singleTestProcess (W : ProbabilityMeasure C(ℝ, ℝ)) (f : FiniteWedge)
    (lam mu : Set.Ioi (0 : ℝ)) (t : ℝ≥0) (K : Field) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(t : ℝ) * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3)) *
    singleTest W lam mu (singleWedgeEvolution f t K)

end FPPFluctuations.Landscape.Single
