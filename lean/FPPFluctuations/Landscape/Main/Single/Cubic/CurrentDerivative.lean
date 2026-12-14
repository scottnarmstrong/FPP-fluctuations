module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
import FPPFluctuations.Landscape.Main.Single.Backward.Current
import FPPFluctuations.Landscape.Main.Single.LogLimit.LogLimit
import FPPFluctuations.Landscape.Main.Single.Reference.Radius
import FPPFluctuations.Landscape.Main.Single.Tilt.Derivatives
import FPPFluctuations.Landscape.Main.Single.Tilt.DriftLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Moments.ComplexMGF

/-! Identification of the endpoint derivatives at real opposite tilts (ls:369–377). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem cubic_reference_zero_test (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (f : FiniteWedge) (R : ℕ) (l r : ℂ) :
    (∫ B, singleReferenceIntegrand f R (l, r, 0) B ∂(W : Measure C(ℝ, ℝ))) = 1 := by
  let g : FiniteWedge := ⟨{0}, Finset.singleton_nonempty _, fun _ => 0⟩
  have hg : wedgeRadius g = 0 := by
    classical
    simp [wedgeRadius, g]
  have h := (single_reference_independent_radius W hW g R 0
    (by rw [hg]; positivity) hg.le (l, r, 0)).2
  have hfg (B : C(ℝ, ℝ)) :
      singleReferenceIntegrand f R (l, r, 0) B = singleReferenceIntegrand g R (l, r, 0) B := by
    simp [singleReferenceIntegrand, singleEndpointExponent]
  rw [integral_congr_ae (Eventually.of_forall hfg), h]
  calc
    _ = ∫ _ : C(ℝ, ℝ), (1 : ℂ) ∂(W : Measure C(ℝ, ℝ)) := by
      apply integral_congr_ae
      filter_upwards [hW.1] with B hB
      simp [singleReferenceIntegrand, singleEndpointExponent, hB]
    _ = 1 := by simp

private theorem cubic_slice_analytic {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {A X : Ω → ℝ} (hA : Measurable A) (q b : ℝ)
    (hi : ∀ a : ℝ, ‖a‖ < b →
      Integrable (fun w => Complex.exp ((A w : ℂ) + a * X w - q * (a : ℂ) ^ 2)) ν)
    (hn : ∀ z ∈ Metric.ball (0 : ℂ) b,
      ‖(∫ w, Complex.exp ((A w : ℂ) + z * X w - q * z ^ 2) ∂ν) - 1‖ < 1 / 2) :
    DifferentiableOn ℂ (fun z => Complex.log
      (∫ w, Complex.exp ((A w : ℂ) + z * X w - q * z ^ 2) ∂ν)) (Metric.ball 0 b) := by
  let ρ (w : Ω) : ℝ≥0 := ⟨Real.exp (A w), Real.exp_nonneg _⟩
  let ν' := ν.withDensity (fun w => (ρ w : ℝ≥0∞))
  have hρ : Measurable ρ := hA.exp.subtype_mk
  have hsub : Metric.ball (0 : ℝ) b ⊆ integrableExpSet X ν' := by
    intro a ha
    rw [Metric.mem_ball, dist_zero_right] at ha
    change Integrable (fun w => Real.exp (a * X w)) ν'
    apply (integrable_withDensity_iff_integrable_smul hρ).2
    refine ((hi a ha).norm.const_mul (Real.exp (q * a ^ 2))).congr
      (Eventually.of_forall fun w => ?_)
    change Real.exp (q * a ^ 2) *
      ‖Complex.exp ((A w : ℂ) + a * X w - q * (a : ℂ) ^ 2)‖ =
      Real.exp (A w) * Real.exp (a * X w)
    rw [Complex.norm_exp, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.ofReal_re, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hrepr (z : ℂ) :
      (∫ w, Complex.exp ((A w : ℂ) + z * X w - q * z ^ 2) ∂ν) =
        Complex.exp (-(q : ℂ) * z ^ 2) * complexMGF X ν' z := by
    rw [complexMGF, integral_withDensity_eq_integral_smul hρ, ← integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall fun w => ?_)
    have hdensity : ρ w • Complex.exp (z * X w) =
        Complex.exp ((A w : ℂ)) * Complex.exp (z * X w) := by
      change ((Real.exp (A w) : ℝ) : ℂ) * _ = _
      rw [Complex.ofReal_exp]
    rw [hdensity, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  intro z hz
  have hz' : z.re ∈ Metric.ball (0 : ℝ) b := by
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    exact (by simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm z :
      ‖z.re‖ ≤ ‖z‖).trans_lt hz
  have hm := analyticAt_complexMGF (X := X) (μ := ν')
    (mem_interior_iff_mem_nhds.mpr (mem_of_superset (Metric.isOpen_ball.mem_nhds hz') hsub))
  have hp : AnalyticAt ℂ (fun z : ℂ => Complex.exp (-(q : ℂ) * z ^ 2)) z :=
    (analyticAt_const.mul (analyticAt_id.pow 2)).cexp
  have he : AnalyticAt ℂ (fun z => ∫ w,
      Complex.exp ((A w : ℂ) + z * X w - q * z ^ 2) ∂ν) z := by
    exact (hp.mul hm).congr (Eventually.of_forall fun u => (hrepr u).symm)
  have hslit : (∫ w, Complex.exp ((A w : ℂ) + z * X w - q * z ^ 2) ∂ν) ∈
      Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hn z hz).trans (by norm_num)
  exact (he.clog hslit).differentiableAt.differentiableWithinAt

private noncomputable def cubicOppositeLog (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (t : ℝ) (ht : 0 < t) (R : ℕ) (l r : ℂ) : ℂ :=
  Complex.log (∫ w, Complex.exp (singleEndpointExponent R (w.2 (-(R : ℝ))) (w.2 R)
    (heightChange t ht univ 0 0 w).toReal 0 (l, r, 0)) ∂singleProductLaw μ W)

private theorem cubic_zero_test_log (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (Y : BrownianField → C(ℝ, ℝ))
    (R : ℕ) (l r : ℂ) :
    Complex.log (∫ w, singleGeneratingIntegrand t ht f Y R (l, r, 0) w ∂singleProductLaw μ W) =
      cubicOppositeLog μ W t ht R l r := by
  simp [cubicOppositeLog, singleGeneratingIntegrand, singleEndpointExponent]

private theorem cubic_opposite_differentiable (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) :
    ∃ b > (0 : ℝ), ∀ lam : ℝ, |lam| < b → ∀ᶠ R in atTop,
      DifferentiableOn ℂ (fun z => cubicOppositeLog μ W t ht R lam z) (Metric.ball 0 b) ∧
      DifferentiableOn ℂ (fun z => cubicOppositeLog μ W t ht R z (-lam)) (Metric.ball 0 b) := by
  obtain ⟨Y, _, _, _, b, N, _, hb, _, _, _, hN, _⟩ :=
    exists_single_generating_limit μ hμ W hW t ht f
  refine ⟨b, hb, fun lam hlam => ?_⟩
  filter_upwards [eventually_ge_atTop N] with R hR
  let d (w : BrownianField) := (heightChange t ht univ 0 0 w).toReal
  let A (x a : ℝ) (w : BrownianField) := a * (w.2 x + d w) - R * a ^ 2
  let X (x : ℝ) (w : BrownianField) := w.2 x + d w
  have hX (x : ℝ) : Measurable (X x) :=
    ((ContinuousMap.measurable_eval x).comp measurable_snd).add
      (measurable_heightChange t ht univ 0 0).ereal_toReal
  have hA (x a : ℝ) : Measurable (A x a) := ((hX x).const_mul a).sub_const _
  have hball (l r : ℂ) (hl : ‖l‖ < b) (hr : ‖r‖ < b) :
      (l, r, 0) ∈ Metric.ball (0 : SingleParameters) b := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def, norm_zero]
    exact max_lt hl (max_lt hr hb)
  have hl : ‖(lam : ℂ)‖ < b := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hlam
  have hr : ‖(-(lam : ℂ))‖ < b := by rwa [norm_neg]
  have he (z : ℂ) (w : BrownianField) :
      singleGeneratingIntegrand t ht f Y R (lam, z, 0) w =
        Complex.exp ((A (-(R : ℝ)) lam w : ℂ) + z * X R w - (↑(R : ℝ) : ℂ) * z ^ 2) := by
    unfold A X singleGeneratingIntegrand singleEndpointExponent
    push_cast
    congr 1
    ring
  have he' (z : ℂ) (w : BrownianField) :
      singleGeneratingIntegrand t ht f Y R (z, -(lam : ℂ), 0) w =
        Complex.exp ((A R (-lam) w : ℂ) + z * X (-(R : ℝ)) w - (↑(R : ℝ) : ℂ) * z ^ 2) := by
    unfold A X singleGeneratingIntegrand singleEndpointExponent
    push_cast
    congr 1
    ring
  have hs₁ := cubic_slice_analytic (ν := singleProductLaw μ W) (hA (-(R : ℝ)) lam)
    (R : ℝ) b (fun a ha => by
      rw [← funext (he (a : ℂ))]
      exact (hN R hR (lam, a, 0) (hball _ _ hl (Complex.norm_real a ▸ ha))).1)
    (fun z hz => by
      rw [Metric.mem_ball, dist_zero_right] at hz
      simpa only [he] using (hN R hR (lam, z, 0) (hball _ _ hl hz)).2)
  have hs₂ := cubic_slice_analytic (ν := singleProductLaw μ W) (hA R (-lam))
    (R : ℝ) b (fun a ha => by
      rw [← funext (he' (a : ℂ))]
      exact (hN R hR (a, -(lam : ℂ), 0) (hball _ _ (Complex.norm_real a ▸ ha) hr)).1)
    (fun z hz => by
      rw [Metric.mem_ball, dist_zero_right] at hz
      simpa only [he'] using (hN R hR (z, -(lam : ℂ), 0) (hball _ _ hz hr)).2)
  constructor
  · simpa only [← he, cubic_zero_test_log] using hs₁
  · simpa only [← he', cubic_zero_test_log] using hs₂

/-- On a common real neighborhood the two endpoint derivatives are the Brownian current. -/
theorem single_cubic_endpoint_deriv_real (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (Y : BrownianField → C(ℝ, ℝ))
    (R₀ : ℕ) {ε : ℝ} (hε : 0 < ε) {L H : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L (Metric.ball 0 ε)) (hH : AnalyticOnNhd ℂ H (Metric.ball 0 ε))
    (hlim : TendstoLocallyUniformlyOn
      (fun R p => Complex.log (∫ w, singleGeneratingIntegrand t ht f Y R p w ∂singleProductLaw μ W))
      (fun p => Complex.log (∫ B, singleReferenceIntegrand f R₀ p B ∂(W : Measure C(ℝ, ℝ))) +
        L p.1 + H p.2.1) atTop (Metric.ball 0 ε)) :
    ∃ b > (0 : ℝ), b ≤ ε ∧ ∀ lam : ℝ, |lam| < b →
      deriv L (lam : ℂ) = t * (lam : ℂ) ^ 2 ∧
      deriv H (lam : ℂ) = t * (lam : ℂ) ^ 2 := by
  obtain ⟨d₀, hd₀, hc⟩ := single_current_of_criterion μ hμ.2.2.2.2.2 W hW
  obtain ⟨a, ha, hTilt⟩ := single_oppositeTilt_derivatives μ hμ W hW t ht
  obtain ⟨s, hs, hslice⟩ := cubic_opposite_differentiable μ hμ W hW t ht f
  let b := min (min a s) (min ε (d₀ / 2))
  have hb : 0 < b := lt_min (lt_min ha hs) (lt_min hε (half_pos hd₀))
  have hba : b ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hbs : b ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have hbε : b ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hbd : b ≤ d₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b, hb, hbε, ?_⟩
  have hopp (lam : ℝ) (hlam : |lam| < b) :
      deriv L (lam : ℂ) = t * (lam : ℂ) ^ 2 ∧
      deriv H (-(lam : ℂ)) = t * (lam : ℂ) ^ 2 := by
    have hnorm : ‖(lam : ℂ)‖ < b := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hlam
    have hop : (lam : ℂ) ∈ Metric.ball 0 b := by rwa [Metric.mem_ball, dist_zero_right]
    have hon : (-(lam : ℂ)) ∈ Metric.ball 0 b := by
      rwa [Metric.mem_ball, dist_zero_right, norm_neg]
    have hball (l r : ℂ) (hl : ‖l‖ < b) (hr : ‖r‖ < b) :
        (l, r, 0) ∈ Metric.ball (0 : SingleParameters) ε := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def, norm_zero]
      exact (max_lt hl (max_lt hr hb)).trans_le hbε
    have hleft := hlim.comp (t := Metric.ball (0 : ℂ) b) (fun z : ℂ => (z, -(lam : ℂ), (0 : ℂ)))
      (fun z hz => hball _ _ (by rwa [Metric.mem_ball, dist_zero_right] at hz)
        (by rwa [norm_neg])) (by fun_prop)
    have hright := hlim.comp (t := Metric.ball (0 : ℂ) b) (fun z : ℂ => ((lam : ℂ), z, (0 : ℂ)))
      (fun z hz => hball _ _ hnorm (by rwa [Metric.mem_ball, dist_zero_right] at hz))
      (by fun_prop)
    simp only [Function.comp_def, cubic_zero_test_log, cubic_reference_zero_test W hW,
      Complex.log_one, zero_add] at hleft hright
    have hDiff := hslice lam (hlam.trans_le hbs)
    have hleft' := (hleft.deriv (hDiff.mono fun _ hr =>
      hr.2.mono (Metric.ball_subset_ball hbs)) Metric.isOpen_ball).tendsto_at hop
    have hright' := (hright.deriv (hDiff.mono fun _ hr =>
      hr.1.mono (Metric.ball_subset_ball hbs)) Metric.isOpen_ball).tendsto_at hon
    have hd : |-2 * lam| ≤ d₀ := by
      rw [abs_mul, abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0)]
      linarith only [hlam, hbd]
    obtain ⟨_, hmean⟩ := hc t ht (-2 * lam) hd
    obtain ⟨hci, hconv⟩ := tendsto_clippedTiltChange_mean μ hμ.2.2.2.1 W hW t ht lam
    have hm := tendsto_integral_of_L1' _ (Eventually.of_forall hci) hconv
    rw [hmean, show t * (-2 * lam) ^ 2 / 4 = t * lam ^ 2 by ring] at hm
    have hmC := Complex.continuous_ofReal.continuousAt.tendsto.comp hm
    have hlAt := (hL _ (Metric.ball_subset_ball hbε hop)).differentiableAt.hasDerivAt
    have hhAt := (hH _ (Metric.ball_subset_ball hbε hon)).differentiableAt.hasDerivAt
    have hleftEq (R : ℕ) : deriv (fun z => cubicOppositeLog μ W t ht R z (-(lam : ℂ)))
        (lam : ℂ) = ((∫ w, (clippedTiltChange t ht R lam w).toReal ∂singleProductLaw μ W) : ℂ) :=
      (hTilt lam (hlam.trans_le hba) R).2.deriv
    have hrightEq (R : ℕ) : deriv (fun z => cubicOppositeLog μ W t ht R lam z)
        (-(lam : ℂ)) = ((∫ w, (clippedTiltChange t ht R lam w).toReal ∂singleProductLaw μ W) : ℂ) :=
      (hTilt lam (hlam.trans_le hba) R).1.deriv
    simp only [Function.comp_apply, hleftEq, (hlAt.add_const _).deriv] at hleft'
    simp only [Function.comp_apply, hrightEq, (hhAt.const_add _).deriv] at hright'
    simp only [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_pow] at hmC
    simp only [integral_complex_ofReal] at hleft' hright'
    exact ⟨tendsto_nhds_unique hleft' hmC, tendsto_nhds_unique hright' hmC⟩
  intro lam hlam
  have hr := (hopp (-lam) (by rwa [abs_neg])).2
  push_cast at hr
  rw [neg_neg, neg_sq] at hr
  exact ⟨(hopp lam hlam).1, hr⟩

end FPPFluctuations.Landscape.Single

end
