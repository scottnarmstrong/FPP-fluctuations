module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Landscape.Main.Single.Filtration.Defs
public import FPPFluctuations.Landscape.Main.Single.Markov.Defs
public import Mathlib.Probability.Martingale.Basic
import FPPFluctuations.Landscape.Main.Single.Markov.Finish
import FPPFluctuations.Landscape.Main.Single.Martingale.Version
import FPPFluctuations.Landscape.Main.Single.Zero.Finish

/-! The continuous real version and its maximum moments on compact time intervals (ls:387–391). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- The continuous real martingale version and its finite maximum moments (ls:387–391). -/
theorem exists_continuous_singleTest_martingale (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) :
    ∃ M : ℝ≥0 → Field → ℝ,
      Martingale M (singleUsualFiltration μ) (μ : Measure Field).completion ∧
      (∀ K, Continuous (fun t => M t K)) ∧ (∀ t K, 0 ≤ M t K) ∧
      (∀ᵐ K ∂(μ : Measure Field).completion, ∀ t,
        ENNReal.ofReal (M t K) = singleTestProcess W f lam mu t K) ∧
      ∀ (T : ℝ≥0) (p : ℝ), 0 < p →
        Integrable (fun K => (⨆ t : Icc (0 : ℝ≥0) T, M t K) ^ p)
          (μ : Measure Field).completion := by
  exact exists_continuous_singleTest_martingale_of_inputs
    singleTestProcess_ae_condExp tendsto_singleTestProcess_zero_L1 μ hμ W hW f lam mu

end FPPFluctuations.Landscape.Single
