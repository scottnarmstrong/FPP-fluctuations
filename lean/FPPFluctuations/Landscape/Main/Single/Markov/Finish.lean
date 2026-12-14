module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Single.Markov.Adapted
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import FPPFluctuations.Landscape.Main.Single.Markov.Conditional
import FPPFluctuations.Landscape.Main.Single.One.Finish

/-! The conditional expectation identity for the canonical single-test process. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem singleTestProcess_ae_condExp (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) (s t : ℝ≥0) (hst : s ≤ t) :
    let M := fun q K => (singleTestProcess W f lam mu q K).toReal
    Integrable (M t) (μ : Measure Field).completion ∧
      (μ : Measure Field).completion[M t | singleUsualFiltration μ s] =ᵐ[(μ : Measure Field).completion]
        M s := by
  exact singleTestProcess_ae_condExp_of_inputs
    lintegral_singleTest_forwardAction μ hμ W hW f lam mu s t hst

end FPPFluctuations.Landscape.Single

end
