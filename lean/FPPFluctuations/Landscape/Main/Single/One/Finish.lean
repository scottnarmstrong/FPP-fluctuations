module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Landscape.Main.Single.Test.Defs
import FPPFluctuations.Landscape.Main.Single.One.Limit
import FPPFluctuations.Landscape.Main.Single.OneFinite.Finish

/-! The single-test expectation identity for parabolic barriers. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem lintegral_singleTest_forwardAction (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (h : Barrier) (hh : parabolic_barrier h)
    (lam mu : Set.Ioi (0 : ℝ)) :
    let E := ∫⁻ K, singleTest W lam mu (forwardAction K 0 t ht h) ∂(μ : Measure Field)
    E < ⊤ ∧ E = ENNReal.ofReal (Real.exp (t * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3)) *
      singleTest W lam mu h := by
  exact lintegral_singleTest_forwardAction_of_inputs
    lintegral_singleTest_evolveWedge μ hμ W hW t ht h hh lam mu

end FPPFluctuations.Landscape.Single

end
