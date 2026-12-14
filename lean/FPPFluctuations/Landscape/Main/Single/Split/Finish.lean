module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import KPZDirectedLandscape.Frozen.Defs.WedgeRadius
public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import FPPFluctuations.Landscape.Main.Single.Split.Split
import FPPFluctuations.Landscape.Main.Single.Gaps.MixedDerivatives

/-! The analytic endpoint split with its mixed derivative input discharged. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem exists_single_endpoint_split (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) :
    ∃ Y : BrownianField → C(ℝ, ℝ), Measurable Y ∧
      (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ)) ∧
      (∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
        IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z)
          (Y w x - (heightChange t ht univ 0 0 w).toReal)) ∧
      ∃ (ε : ℝ) (R₀ : ℕ) (L H : ℂ → ℂ), 0 < ε ∧ wedgeRadius f < (R₀ : ℝ) ∧
        L 0 = 0 ∧ H 0 = 0 ∧ AnalyticOnNhd ℂ L (Metric.ball 0 ε) ∧
        AnalyticOnNhd ℂ H (Metric.ball 0 ε) ∧
        let F := singleGeneratingIntegrand t ht f Y
        let F₀ := singleReferenceIntegrand f R₀
        (∀ p ∈ Metric.ball 0 ε, Integrable (F₀ p) (W : Measure C(ℝ, ℝ)) ∧
          ∀ R ≥ R₀, Integrable (F R p) (singleProductLaw μ W)) ∧
        TendstoLocallyUniformlyOn
          (fun R p => Complex.log (∫ w, F R p w ∂singleProductLaw μ W))
          (fun p => Complex.log (∫ B, F₀ p B ∂(W : Measure C(ℝ, ℝ))) + L p.1 + H p.2.1)
          atTop (Metric.ball 0 ε) := by
  exact exists_single_endpoint_split_of_inputs
    tendsto_single_mixed_derivative_zero μ hμ W hW t ht f

end FPPFluctuations.Landscape.Single

end
