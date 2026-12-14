module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import KPZDirectedLandscape.Frozen.Defs.WedgeRadius
public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import FPPFluctuations.Landscape.Main.Single.LogLimit.Unlogged
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The analytic logarithm of the limiting generating function on a common ball (ls:323). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem singleGeneratingMean_zero (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (Y : BrownianField → C(ℝ, ℝ)) (R : ℕ) :
    singleGeneratingMean μ W t ht f Y R 0 = 1 := by
  let : IsProbabilityMeasure (singleProductLaw μ W) := by
    unfold singleProductLaw
    infer_instance
  simp [singleGeneratingMean, singleGeneratingIntegrand, singleEndpointExponent]

private theorem logLimit_closedBall_subset_slitPlane :
    Metric.closedBall (1 : ℂ) (1 / 2) ⊆ Complex.slitPlane :=
  (Metric.closedBall_subset_ball (by norm_num)).trans Complex.ball_one_subset_slitPlane

/-- A common parameter neighborhood for the analytic logarithm of the stabilized generating means. -/
theorem exists_single_generating_limit (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) :
    ∃ Y : BrownianField → C(ℝ, ℝ), Measurable Y ∧
      (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ)) ∧
      (∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
        IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z)
          (Y w x - (heightChange t ht univ 0 0 w).toReal)) ∧
      ∃ (ε : ℝ) (R₀ : ℕ) (G : SingleParameters → ℂ), 0 < ε ∧ wedgeRadius f < (R₀ : ℝ) ∧
        G 0 = 0 ∧ AnalyticOnNhd ℂ G (Metric.ball 0 ε) ∧
        (∀ R ≥ R₀, ∀ p ∈ Metric.ball 0 ε,
          Integrable (singleGeneratingIntegrand t ht f Y R p) (singleProductLaw μ W) ∧
          ‖(∫ w, singleGeneratingIntegrand t ht f Y R p w ∂singleProductLaw μ W) - 1‖ < 1 / 2) ∧
        TendstoLocallyUniformlyOn
          (fun R p => Complex.log (∫ w, singleGeneratingIntegrand t ht f Y R p w ∂singleProductLaw μ W))
          G atTop (Metric.ball 0 ε) := by
  obtain ⟨Y, hY, hlaw, hback, r, N, U, hr, hN, hA, hi, hU⟩ :=
    exists_single_generating_unlogged_limit μ hμ W hW t ht f
  let F := singleGeneratingMean μ W t ht f Y
  have h0 : (0 : SingleParameters) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hU0 : U 0 = 1 := by
    have h := hU.tendsto_at h0
    simp only [singleGeneratingMean_zero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hA 0 h0).continuousAt
    (1 / 4) (by norm_num)
  let ε := min r δ
  have hε : 0 < ε := lt_min hr hδ
  have hsub : Metric.ball (0 : SingleParameters) ε ⊆ Metric.ball 0 r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hnear (p : SingleParameters) (hp : p ∈ Metric.ball 0 ε) :
      dist (U p) 1 < 1 / 4 := by
    rw [← hU0]
    exact hclose (Metric.ball_subset_ball (min_le_right r δ) hp)
  have hDom : ∀ᶠ n in atTop, ∀ p ∈ Metric.ball (0 : SingleParameters) ε,
      dist (F n p) 1 < 1 / 2 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU (1 / 4) (by norm_num)] with n hn p hp
    have hdist := hn p (hsub hp)
    rw [dist_comm] at hdist
    linarith only [dist_triangle (F n p) (U p) 1, hdist, hnear p hp]
  obtain ⟨M, hM⟩ := eventually_atTop.mp hDom
  let R₀ := max N M
  let D := Metric.closedBall (1 : ℂ) (1 / 2)
  have hUD (p : SingleParameters) (hp : p ∈ Metric.ball 0 ε) : U p ∈ D :=
    Metric.mem_closedBall.mpr ((hnear p hp).le.trans (by norm_num))
  have hlog : UniformContinuousOn Complex.log D :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous fun z hz =>
      (continuousAt_clog (logLimit_closedBall_subset_slitPlane hz)).continuousWithinAt
  have hlim : TendstoUniformlyOn (fun n p => Complex.log (F n p)) (Complex.log ∘ U)
      atTop (Metric.ball 0 ε) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro η hη
    obtain ⟨d, hd, hdlog⟩ := Metric.uniformContinuousOn_iff.mp hlog η hη
    filter_upwards [hDom, Metric.tendstoUniformlyOn_iff.mp hU d hd] with n hn hn' p hp
    exact hdlog (U p) (hUD p hp) (F n p) (Metric.mem_closedBall.mpr (hn p hp).le)
      (hn' p (hsub hp))
  refine ⟨Y, hY, hlaw, hback, ε, R₀, Complex.log ∘ U, hε, ?_, ?_, ?_, ?_,
    hlim.tendstoLocallyUniformlyOn⟩
  · exact hN.trans_le (by exact_mod_cast le_max_left N M)
  · simp only [Function.comp_apply, hU0, Complex.log_one]
  · exact fun p hp => (hA p (hsub hp)).clog (logLimit_closedBall_subset_slitPlane (hUD p hp))
  · intro R hR p hp
    refine ⟨hi R ((le_max_left N M).trans hR) p (hsub hp), ?_⟩
    simpa only [dist_eq_norm, F, singleGeneratingMean] using hM R ((le_max_right N M).trans hR) p hp

end FPPFluctuations.Landscape.Single

end
