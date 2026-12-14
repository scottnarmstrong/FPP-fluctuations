module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Landscape.Main.Single.Markov.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import FPPFluctuations.Landscape.Main.Single.Markov.Finish
import FPPFluctuations.Landscape.Main.Single.Zero.Zero

/-! Continuity in L¹ at the initial wedge (ls:391). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem tendsto_singleTestProcess_zero_L1 (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) :
    Tendsto (fun t : ℝ≥0 => eLpNorm
      (fun K => (singleTestProcess W f lam mu t K).toReal -
        (singleTestProcess W f lam mu 0 K).toReal) 1 (μ : Measure Field))
      (𝓝 0) (𝓝 0) := by
  exact tendsto_singleTestProcess_zero_L1_of_inputs
    singleTestProcess_ae_condExp μ hμ W hW f lam mu

end FPPFluctuations.Landscape.Single
