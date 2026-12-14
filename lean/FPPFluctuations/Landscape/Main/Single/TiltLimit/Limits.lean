module

public import FPPFluctuations.Landscape.Main.Single.TiltLimit.Domination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Dominated convergence for the positive-real diagonal at ls:380. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem lintegral_single_clipped_prod (μ : FieldLaw)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (R : ℝ≥0) (l m : ℝ) (F : BrownianField → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F (w.1, Brownian.addClippedDrifts R (2 * l) (2 * m) w.2)
      ∂singleProductLaw μ W) =
    ∫⁻ w, ENNReal.ofReal (Real.exp (singleTiltExponent R l m w.2)) * F w
      ∂singleProductLaw μ W := by
  have hc : Measurable (fun w : BrownianField =>
      F (w.1, Brownian.addClippedDrifts R (2 * l) (2 * m) w.2)) :=
    hF.comp (measurable_fst.prodMk
      ((Brownian.measurable_addClippedDrifts _ _ _).comp measurable_snd))
  have hd : Measurable (fun w : BrownianField =>
      ENNReal.ofReal (Real.exp (singleTiltExponent R l m w.2)) * F w) :=
    ((ENNReal.measurable_ofReal.comp (measurable_singleTiltExponent _ _ _).exp).comp
      measurable_snd).mul hF
  unfold singleProductLaw
  rw [lintegral_prod _ hc.aemeasurable, lintegral_prod _ hd.aemeasurable]
  exact lintegral_congr fun K =>
    lintegral_single_clipped W hW R l m (fun B => F (K, B))
      (hF.comp (measurable_const.prodMk measurable_id))

private theorem integral_single_real_readout {ν : Measure BrownianField}
    {F : BrownianField → ℝ≥0∞} (hF : Measurable F) (hfinite : (∫⁻ w, F w ∂ν) < ⊤) :
    (∫ w, (F w).toReal ∂ν) = (∫⁻ w, F w ∂ν).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    hF.ennreal_toReal.aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr_ae
    ((ae_lt_top hF hfinite.ne).mono fun _ hw => ENNReal.ofReal_toReal hw.ne))

theorem tendsto_single_real_diagonal (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) :
    Tendsto (fun (R : ℕ) => ∫ w, singleDiagonalIntegrand R (w.2 (-(R : ℝ))) (w.2 R)
      (singleForwardMaximum t ht f univ w).toReal ((lam : ℝ), (mu : ℝ)) ∂singleProductLaw μ W)
      atTop (𝓝 ((((lam : ℝ) + mu : ℝ) : ℂ) *
        ((∫⁻ K, singleTest W lam mu (fun y => (evolveWedge K f 0 t ht y : EReal))
          ∂(μ : Measure Field)).toReal : ℂ))) := by
  let a := (lam : ℝ) + mu
  have ha : 0 < a := add_pos lam.property mu.property
  let ν := singleProductLaw μ W
  let F := singleForwardWeight a t ht f
  let G (n : ℕ) (w : BrownianField) :=
    F (w.1, Brownian.addClippedDrifts (n : ℝ≥0) (2 * lam) (2 * mu) w.2)
  let H (w : BrownianField) := F (w.1, singleOutwardPath lam mu w.2)
  have hF : Measurable F := measurable_singleForwardWeight ha t ht f
  have hG (n : ℕ) : Measurable (G n) :=
    hF.comp (measurable_fst.prodMk
      ((Brownian.measurable_addClippedDrifts _ _ _).comp measurable_snd))
  have hH : Measurable H :=
    hF.comp (measurable_fst.prodMk ((measurable_singleOutwardPath lam mu).comp measurable_snd))
  obtain ⟨D, hD, hDmass, hdom⟩ := exists_single_tilt_domination μ hμ W hW t ht f lam mu
  have hDfin : ∀ᵐ w ∂ν, D w ≠ ⊤ := (ae_lt_top hD hDmass.ne).mono fun _ h => h.ne
  have hFfin : ∀ᵐ w ∂ν, F w ≠ ⊤ := by
    filter_upwards [hDfin, hdom] with w hw hd
    exact (hd.1.trans_lt hw.lt_top).ne
  have hGmass (n : ℕ) : (∫⁻ w, G n w ∂ν) < ⊤ :=
    (lintegral_mono_ae (hdom.mono fun _ hw => hw.2.1 (n : ℝ≥0))).trans_lt hDmass
  have hHmass : (∫⁻ w, H w ∂ν) < ⊤ :=
    (lintegral_mono_ae (hdom.mono fun _ hw => hw.2.2.1)).trans_lt hDmass
  have hlim : Tendsto (fun n => ∫ w, (G n w).toReal ∂ν) atTop
      (𝓝 (∫ w, (H w).toReal ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => (D w).toReal)
    · exact Eventually.of_forall fun n => (hG n).ennreal_toReal.aestronglyMeasurable
    · exact Eventually.of_forall fun n => by
        filter_upwards [hDfin, hdom] with w hw hd
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hw (hd.2.1 (n : ℝ≥0))
    · exact integrable_toReal_of_lintegral_ne_top hD.aemeasurable hDmass.ne
    · filter_upwards [hdom] with w hw
      exact tendsto_const_nhds.congr' (hw.2.2.2.mono fun n hn => (congrArg ENNReal.toReal hn).symm)
  have hdiag (n : ℕ) :
      (∫ w, singleDiagonalIntegrand n (w.2 (-(n : ℝ))) (w.2 n)
        (singleForwardMaximum t ht f univ w).toReal ((lam : ℝ), (mu : ℝ)) ∂ν) =
      Complex.ofReal (∫ w, (G n w).toReal ∂ν) := by
    let J (w : BrownianField) :=
      ENNReal.ofReal (Real.exp (singleTiltExponent (n : ℝ) lam mu w.2)) * F w
    have hJ : Measurable J :=
      ((ENNReal.measurable_ofReal.comp (measurable_singleTiltExponent _ _ _).exp).comp
        measurable_snd).mul hF
    have hmass : (∫⁻ w, G n w ∂ν) = ∫⁻ w, J w ∂ν := by
      simpa only [NNReal.coe_natCast] using
        lintegral_single_clipped_prod μ W hW (n : ℝ≥0) lam mu F hF
    have hJmass : (∫⁻ w, J w ∂ν) < ⊤ := hmass ▸ hGmass n
    have he : (fun w => singleDiagonalIntegrand n (w.2 (-(n : ℝ))) (w.2 n)
        (singleForwardMaximum t ht f univ w).toReal ((lam : ℝ), (mu : ℝ))) =ᵐ[ν]
        fun w => ((J w).toReal : ℂ) := by
      filter_upwards [hFfin] with w hw
      dsimp only [J, F] at *
      rw [single_forward_weight_eq_ofReal ha hw, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
        ← Real.exp_add, Complex.ofReal_exp]
      unfold singleDiagonalIntegrand singleEndpointExponent singleTiltExponent
      dsimp only [a]
      push_cast
      congr 1
      ring
    rw [integral_congr_ae he, integral_complex_ofReal, integral_single_real_readout hJ hJmass,
      integral_single_real_readout (hG n) (hGmass n), hmass]
  have htarget :
      (∫⁻ K, singleTest W lam mu (fun y => (evolveWedge K f 0 t ht y : EReal))
        ∂(μ : Measure Field)) = (ENNReal.ofReal a)⁻¹ * (∫⁻ w, H w ∂ν) := by
    have hsection (K : Field) (B : C(ℝ, ℝ)) :
        H (K, B) = EReal.exp ((a : EReal) *
          (⨆ y, (evolveWedge K f 0 t ht y : EReal) - (outwardPath B lam mu y : EReal))) := by
      unfold H F singleForwardWeight singleForwardMaximum
      congr 2
      simp only [iSup_subtype, mem_univ, iSup_pos, EReal.coe_sub]
      rfl
    have hmeas : Measurable (fun K => ∫⁻ B, H (K, B) ∂(W : Measure C(ℝ, ℝ))) :=
      hH.lintegral_prod_right'
    rw [show (∫⁻ w, H w ∂ν) = ∫⁻ K, ∫⁻ B, H (K, B) ∂(W : Measure C(ℝ, ℝ))
      ∂(μ : Measure Field) from lintegral_prod _ hH.aemeasurable,
      ← lintegral_const_mul _ hmeas]
    exact lintegral_congr fun K => congrArg ((ENNReal.ofReal a)⁻¹ * ·)
      (lintegral_congr fun B => (hsection K B).symm)
  have hc := (Complex.continuous_ofReal.tendsto _).comp hlim
  rw [integral_single_real_readout hH hHmass] at hc
  change Tendsto _ atTop (𝓝 ((a : ℂ) *
    ((∫⁻ K, singleTest W lam mu (fun y => (evolveWedge K f 0 t ht y : EReal))
      ∂(μ : Measure Field)).toReal : ℂ)))
  rw [htarget, single_test_normalization ha hHmass.ne]
  exact hc.congr' (Eventually.of_forall fun n => (hdiag n).symm)

end FPPFluctuations.Landscape.Single

end
