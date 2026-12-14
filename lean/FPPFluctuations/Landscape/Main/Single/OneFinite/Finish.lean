module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedge
public import FPPFluctuations.Landscape.Main.Single.Test.Defs
import FPPFluctuations.Landscape.Main.Single.OneFinite.Expectation
import FPPFluctuations.Landscape.Main.Single.Cubic.Finish

/-! The finite-wedge single-test expectation identity. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem lintegral_singleTest_evolveWedge (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) :
    let E := ∫⁻ K, singleTest W lam mu (fun y => (evolveWedge K f 0 t ht y : EReal)) ∂(μ : Measure Field)
    E < ⊤ ∧ E = ENNReal.ofReal (Real.exp (t * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3)) *
      singleTest W lam mu (wedgeBarrier f) := by
  exact lintegral_singleTest_evolveWedge_of_inputs
    exists_single_cubic_diagonal_limit μ hμ W hW t ht f lam mu

end FPPFluctuations.Landscape.Single

end
