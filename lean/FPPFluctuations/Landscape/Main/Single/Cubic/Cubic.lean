module

public import FPPFluctuations.Landscape.Main.Single.Cubic.CurrentDerivative
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue

/-! The holomorphic endpoint factors are normalized cubic polynomials (ls:375–378). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem cubic_eq_on_ball {b : ℝ} (hb : 0 < b) (t : ℝ)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.ball 0 b)) (hF0 : F 0 = 0)
    (hd : ∀ a : ℝ, |a| < b → deriv F (a : ℂ) = t * (a : ℂ) ^ 2) :
    EqOn F (fun z => t * z ^ 3 / 3) (Metric.ball 0 b) := by
  let G (z : ℂ) : ℂ := t * z ^ 3 / 3
  have hG (z : ℂ) : AnalyticAt ℂ G z :=
    (analyticAt_const.mul (analyticAt_id.pow 3)).div_const
  have hGd (z : ℂ) : deriv G z = t * z ^ 2 := by
    have h := (((hasDerivAt_id z).pow 3).const_mul (t : ℂ)).div_const 3
    change HasDerivAt G ((t : ℂ) * (3 * z ^ (3 - 1) * 1) / 3) z at h
    rw [h.deriv]
    ring
  have hconn : IsPreconnected (Metric.ball (0 : ℂ) b) := (convex_ball _ _).isPreconnected
  have hzero : (0 : ℂ) ∈ Metric.ball 0 b := Metric.mem_ball_self hb
  have hc : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa only [Complex.ofReal_zero] using h
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with a ha
      simpa only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero] using (ne_of_gt ha)
  have he : ∀ᶠ a : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0, deriv F (a : ℂ) = deriv G (a : ℂ) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hb)] with a ha
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ha
    rw [hd a ha, hGd]
  have : NeBot (𝓝[Set.Ioi (0 : ℝ)] 0) := nhdsWithin_Ioi_neBot le_rfl
  have hder := hF.deriv.eqOn_of_preconnected_of_frequently_eq
    (fun z _ => (hG z).deriv) hconn hzero (hc.frequently he.frequently)
  refine Metric.isOpen_ball.eqOn_of_deriv_eq hconn hF.differentiableOn
    (fun z _ => (hG z).differentiableAt.differentiableWithinAt) hder hzero ?_
  simpa [G] using hF0

/-- Identify the two endpoint factors on a shared ball inside the split neighborhood. -/
theorem single_cubic_endpoint_factors (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (Y : BrownianField → C(ℝ, ℝ))
    (R₀ : ℕ) {ε : ℝ} (hε : 0 < ε) {L H : ℂ → ℂ} (hL0 : L 0 = 0) (hH0 : H 0 = 0)
    (hL : AnalyticOnNhd ℂ L (Metric.ball 0 ε)) (hH : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
    (hlim : TendstoLocallyUniformlyOn
      (fun R p => Complex.log (∫ w, singleGeneratingIntegrand t ht f Y R p w ∂singleProductLaw μ W))
      (fun p => Complex.log (∫ B, singleReferenceIntegrand f R₀ p B ∂(W : Measure C(ℝ, ℝ))) +
        L p.1 + H p.2.1) atTop (Metric.ball 0 ε)) :
    ∃ b > (0 : ℝ), b ≤ ε ∧ EqOn L (fun z => t * z ^ 3 / 3) (Metric.ball 0 b) ∧
      EqOn H (fun z => t * z ^ 3 / 3) (Metric.ball 0 b) := by
  obtain ⟨b, hb, hbε, hd⟩ := single_cubic_endpoint_deriv_real μ hμ W hW t ht f Y R₀ hε hL hH hlim
  have hsub := Metric.ball_subset_ball (x := (0 : ℂ)) hbε
  exact ⟨b, hb, hbε, cubic_eq_on_ball hb t (hL.mono hsub) hL0 (fun a ha => (hd a ha).1),
    cubic_eq_on_ball hb t (hH.mono hsub) hH0 (fun a ha => (hd a ha).2)⟩

end FPPFluctuations.Landscape.Single

end
