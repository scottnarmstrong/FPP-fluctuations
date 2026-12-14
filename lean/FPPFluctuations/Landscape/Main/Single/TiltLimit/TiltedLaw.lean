module

public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
public import FPPFluctuations.Landscape.Main.Single.Test.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import KPZDirectedLandscape.Brownian.Tilt.Clipped
import FPPFluctuations.Landscape.Main.Single.Reference.Radius
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Endpoint tilting and the positive-real reference transform at ls:380. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

def singleTiltExponent (R l m : ℝ) (B : C(ℝ, ℝ)) : ℝ :=
  l * B (-R) + m * B R - R * (l ^ 2 + m ^ 2)

theorem measurable_singleTiltExponent (R l m : ℝ) :
    Measurable (singleTiltExponent R l m) := by
  unfold singleTiltExponent
  fun_prop

theorem single_clipped_eq_outward (R : ℝ≥0) (l m x : ℝ) (B : C(ℝ, ℝ))
    (hx : |x| ≤ (R : ℝ)) :
    Brownian.addClippedDrifts R (2 * l) (2 * m) B x = outwardPath B l m x := by
  have h := abs_le.mp hx
  have hl : max 0 (-x) ≤ (R : ℝ) := max_le R.property (neg_le.mpr h.1)
  have hr : max 0 x ≤ (R : ℝ) := max_le R.property h.2
  change B x + (2 * l * min (R : ℝ) (max 0 (-x)) +
    2 * m * min (R : ℝ) (max 0 x)) = _
  rw [min_eq_right hl, min_eq_right hr, outwardPath, max_comm 0 (-x), max_comm 0 x, add_assoc]

theorem lintegral_single_clipped (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (R : ℝ≥0) (l m : ℝ)
    (F : C(ℝ, ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ B, F (Brownian.addClippedDrifts R (2 * l) (2 * m) B) ∂(W : Measure C(ℝ, ℝ))) =
      ∫⁻ B, ENNReal.ofReal (Real.exp (singleTiltExponent R l m B)) * F B
        ∂(W : Measure C(ℝ, ℝ)) := by
  rw [← lintegral_map hF (Brownian.measurable_addClippedDrifts _ _ _),
    Brownian.map_addClippedDrifts_eq_withDensity ((isTwoSidedWienerVar2_iff_kp2 W).mp hW)]
  have he (B : C(ℝ, ℝ)) :
      2 * l / 2 * B (-(R : ℝ)) + 2 * m / 2 * B R -
        ((2 * l) ^ 2 + (2 * m) ^ 2) * R / 4 = singleTiltExponent R l m B := by
    unfold singleTiltExponent
    ring
  simp_rw [he]
  exact lintegral_withDensity_eq_lintegral_mul _
    (ENNReal.measurable_ofReal.comp (measurable_singleTiltExponent _ _ _).exp) hF

theorem single_test_normalization {a : ℝ} (ha : 0 < a) {I : ℝ≥0∞} (hI : I ≠ ⊤) :
    (a : ℂ) * (((ENNReal.ofReal a)⁻¹ * I).toReal : ℂ) = (I.toReal : ℂ) := by
  lift I to ℝ≥0 using hI
  rw [ENNReal.toReal_mul, ← ENNReal.ofReal_inv_of_pos ha,
    ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le), ← Complex.ofReal_mul,
    ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

private theorem single_reference_clipped_max (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ))
    (R : ℝ≥0) (hR : wedgeRadius f ≤ (R : ℝ)) (B : C(ℝ, ℝ)) :
    (↑(centeredWedgeMaximum f (Brownian.addClippedDrifts R (2 * lam) (2 * mu) B)) : EReal) =
      ⨆ x, wedgeBarrier f x - (outwardPath B lam mu x : EReal) := by
  classical
  simpa only [add_zero] using
    (show (↑(centeredWedgeMaximum f (Brownian.addClippedDrifts R (2 * lam) (2 * mu) B) + 0 :
        ℝ) : EReal) = _ from by
      rw [centeredWedgeMaximum_add_eq_iSup_sites]
      simp only [add_zero]
      have hsite (x : f.sites) : |(x : ℝ)| ≤ (R : ℝ) :=
        (Finset.le_max' _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem abs x.property))).trans hR
      simp only [single_clipped_eq_outward _ _ _ _ _ (hsite _), EReal.coe_sub]
      apply le_antisymm
      · apply iSup_le
        intro x
        refine le_iSup_of_le (↑x : ℝ) ?_
        simp [wedgeBarrier, x.property]
      · apply iSup_le
        intro x
        by_cases hx : x ∈ f.sites
        · exact le_iSup_of_le (⟨x, hx⟩ : f.sites) (by simp [wedgeBarrier, hx])
        · simp [wedgeBarrier, hx])

theorem integral_single_real_reference (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) :
    let a : ℝ := (lam : ℝ) + mu
    (∫ B, singleReferenceIntegrand f (wedgeRadius f) ((lam : ℝ), (mu : ℝ), a) B
      ∂(W : Measure C(ℝ, ℝ))) = (a : ℂ) * ((singleTest W lam mu (wedgeBarrier f)).toReal : ℂ) := by
  classical
  let a := (lam : ℝ) + mu
  have ha : 0 < a := add_pos lam.property mu.property
  let R : ℝ≥0 := ⟨wedgeRadius f, Finset.le_max' _ _ (Finset.mem_insert_self _ _)⟩
  let F (B : C(ℝ, ℝ)) := Real.exp (a * centeredWedgeMaximum f B)
  have hF : Measurable F := by
    unfold F centeredWedgeMaximum
    apply Measurable.exp
    apply measurable_const.mul
    exact (Continuous.finset_sup'_apply (Finset.attach_nonempty_iff.mpr f.nonempty)
      (f := fun (x : f.sites) (B : C(ℝ, ℝ)) => f.height x - B x)
      (fun x _ => continuous_const.sub (continuous_eval_const (x : ℝ)))).measurable
  let G (B : C(ℝ, ℝ)) := Real.exp (singleTiltExponent R lam mu B) * F B
  have he (B : C(ℝ, ℝ)) :
      singleReferenceIntegrand f R ((lam : ℝ), (mu : ℝ), a) B = (G B : ℂ) := by
    simp only [G, F, singleReferenceIntegrand, singleEndpointExponent, singleTiltExponent,
      Complex.ofReal_zero, mul_zero, add_zero, ← Real.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hi := (single_reference_independent_radius W hW f (wedgeRadius f) (wedgeRadius f)
    le_rfl le_rfl ((lam : ℝ), (mu : ℝ), a)).1
  change Integrable (singleReferenceIntegrand f R ((lam : ℝ), (mu : ℝ), a)) _ at hi
  have hiG : Integrable G (W : Measure C(ℝ, ℝ)) := by
    apply (hi.congr (Eventually.of_forall he)).re.congr
    exact Eventually.of_forall fun B => Complex.ofReal_re (G B)
  have hnonneg : 0 ≤ᵐ[(W : Measure C(ℝ, ℝ))] G :=
    Eventually.of_forall fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hfinite := (hasFiniteIntegral_iff_ofReal hnonneg).mp hiG.hasFiniteIntegral
  have htilt := lintegral_single_clipped W hW R lam mu (ENNReal.ofReal ∘ F)
    (ENNReal.measurable_ofReal.comp hF)
  have htest : (∫⁻ B, EReal.exp ((a : EReal) *
      (⨆ x, wedgeBarrier f x - (outwardPath B lam mu x : EReal)))
      ∂(W : Measure C(ℝ, ℝ))) = ∫⁻ B, ENNReal.ofReal (G B) ∂(W : Measure C(ℝ, ℝ)) := by
    refine (lintegral_congr fun B => ?_).trans (htilt.trans (lintegral_congr fun B => ?_))
    · rw [← single_reference_clipped_max f lam mu R le_rfl, ← EReal.coe_mul, EReal.exp_coe]
      rfl
    · exact (ENNReal.ofReal_mul (Real.exp_nonneg _) : _ = _).symm
  change (∫ B, singleReferenceIntegrand f R ((lam : ℝ), (mu : ℝ), a) B
    ∂(W : Measure C(ℝ, ℝ))) = (a : ℂ) * _
  rw [integral_congr_ae (Eventually.of_forall he)]
  rw [integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae hnonneg hiG.aestronglyMeasurable]
  unfold singleTest
  rw [show (lam : ℝ) + mu = a from rfl, htest, single_test_normalization ha hfinite.ne]

end FPPFluctuations.Landscape.Single

end
