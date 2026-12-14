module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Landscape.Main.Single.Backward.Height
import FPPFluctuations.Landscape.Main.Single.BrownianTail.Parabola
import FPPFluctuations.Landscape.Main.Single.Positive.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Uniform positive exponential moments of the height change (ls:285–289). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private noncomputable def positiveBrownianWeight (a b x : ℝ) (B : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ⨆ z : ℝ, ENNReal.ofReal (Real.exp (a * (B x - B z - b * |z - x| ^ 2)))

private theorem measurable_positiveBrownianWeight (a b x : ℝ) :
    Measurable (positiveBrownianWeight a b x) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro z
  apply Continuous.lowerSemicontinuous
  apply ENNReal.continuous_ofReal.comp
  fun_prop

private theorem lintegral_positiveBrownianWeight (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      (∫⁻ B, positiveBrownianWeight a b x B ∂(W : Measure C(ℝ, ℝ))) ≤ ENNReal.ofReal C := by
  obtain ⟨c, C, _, hC, htail⟩ := single_brownian_parabola_moment W hW a b ha hb 0
  refine ⟨C, hC, fun x => ?_⟩
  have h := htail x 0 le_rfl
  simp only [zero_mul, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
    Real.exp_zero, mul_one] at h
  refine (lintegral_mono fun B => ?_).trans h
  exact iSup_le fun z => le_iSup_of_le ⟨z, abs_nonneg (z - x)⟩ le_rfl

private theorem positive_heightChange_weight_le {t a b x : ℝ} (ht : 0 < t) (ha : 0 < a)
    (w : BrownianField) (V r : ℝ)
    (hr : heightChange t ht univ 0 x w = (r : EReal))
    (hupper : ∀ z : ℝ, fieldAt w.1 0 t ht x z ≤ V - b * |z - x| ^ 2)
    (hfinite : positiveBrownianWeight a b x w.2 ≠ ⊤) :
    ENNReal.ofReal (Real.exp (a * (heightChange t ht univ 0 x w).toReal)) ≤
      ENNReal.ofReal (Real.exp (a * V)) * positiveBrownianWeight a b x w.2 := by
  let G := positiveBrownianWeight a b x w.2
  have hG (z : ℝ) :
      ENNReal.ofReal (Real.exp (a * (w.2 x - w.2 z - b * |z - x| ^ 2))) ≤ G :=
    le_iSup (fun z : ℝ => ENNReal.ofReal (Real.exp (a * (w.2 x - w.2 z - b * |z - x| ^ 2)))) z
  have hreal (z : ℝ) :
      Real.exp (a * (w.2 x - w.2 z - b * |z - x| ^ 2)) ≤ G.toReal := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono hfinite (hG z)
  have hpos : 0 < G.toReal := (Real.exp_pos _).trans_le (hreal x)
  have hbound : heightChange t ht univ 0 x w ≤ ((V + Real.log G.toReal / a : ℝ) : EReal) := by
    apply iSup_le
    intro z
    have hlog : a * (w.2 x - w.2 z - b * |(z : ℝ) - x| ^ 2) ≤ Real.log G.toReal :=
      (Real.le_log_iff_exp_le hpos).mpr (hreal z)
    have hz : w.2 x - w.2 z - b * |(z : ℝ) - x| ^ 2 ≤ Real.log G.toReal / a :=
      (le_div_iff₀ ha).mpr (by rwa [mul_comm])
    have hk := hupper z
    apply EReal.coe_le_coe_iff.mpr
    rw [zero_mul, sub_zero]
    linarith only [hk, hz]
  rw [hr] at hbound ⊢
  rw [EReal.toReal_coe]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (a * (V + Real.log G.toReal / a))) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hbound) ha.le))
    _ = _ := by
      rw [mul_add, mul_div_cancel₀ _ ha.ne', Real.exp_add, Real.exp_log hpos,
        ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hfinite]

/-- At fixed positive time, the positive exponential moments of the height change are
finite and bounded uniformly in the spatial point. -/
theorem single_heightChange_positive_moments (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      Integrable (fun w => Real.exp (a * (heightChange t ht univ 0 x w).toReal))
        (singleProductLaw μ W) ∧
      (∫ w, Real.exp (a * (heightChange t ht univ 0 x w).toReal) ∂singleProductLaw μ W) ≤ C := by
  obtain ⟨b, hb, M, hM, hintercept⟩ := exists_single_positive_intercept μ hμ t ht a ha
  obtain ⟨N, _, hbrownian⟩ := lintegral_positiveBrownianWeight W hW a b ha hb
  let bound := M * ENNReal.ofReal N
  have hbound : bound < ⊤ := ENNReal.mul_lt_top hM ENNReal.ofReal_lt_top
  refine ⟨bound.toReal + 1, by positivity, fun x => ?_⟩
  obtain ⟨V, hV, hupper, hmoment⟩ := hintercept x
  let F (K : Field) := ENNReal.ofReal (Real.exp (a * V K))
  let G := positiveBrownianWeight a b x
  have hF : Measurable F :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul hV))
  have hG : Measurable G := measurable_positiveBrownianWeight a b x
  have hfiniteG : ∀ᵐ B ∂(W : Measure C(ℝ, ℝ)), G B ≠ ⊤ :=
    (ae_lt_top hG ((hbrownian x).trans_lt ENNReal.ofReal_lt_top).ne).mono fun _ h => h.ne
  let f (w : BrownianField) := Real.exp (a * (heightChange t ht univ 0 x w).toReal)
  have hf : Measurable f :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_ereal_toReal.comp (measurable_heightChange t ht univ 0 x)))
  have hnonneg : 0 ≤ᵐ[singleProductLaw μ W] f :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hupperProd : ∀ᵐ w ∂singleProductLaw μ W, ∀ z : ℝ,
      fieldAt w.1 0 t ht x z ≤ V w.1 - b * |z - x| ^ 2 :=
    Measure.quasiMeasurePreserving_fst.ae hupper
  have hfiniteGProd : ∀ᵐ w ∂singleProductLaw μ W, G w.2 ≠ ⊤ :=
    Measure.quasiMeasurePreserving_snd.ae hfiniteG
  have hdom : ∀ᵐ w ∂singleProductLaw μ W, ENNReal.ofReal (f w) ≤ F w.1 * G w.2 := by
    filter_upwards [ae_heightChange_finite μ hμ W hW t ht, hupperProd, hfiniteGProd]
      with w hfinite hfield hpath
    obtain ⟨r, hr⟩ := hfinite 0 x
    exact positive_heightChange_weight_le ht ha w (V w.1) r hr hfield hpath
  have hmass : (∫⁻ w, ENNReal.ofReal (f w) ∂singleProductLaw μ W) ≤ bound := calc
    _ ≤ ∫⁻ w, F w.1 * G w.2 ∂singleProductLaw μ W := lintegral_mono_ae hdom
    _ = (∫⁻ K, F K ∂(μ : Measure Field)) * (∫⁻ B, G B ∂(W : Measure C(ℝ, ℝ))) :=
      lintegral_prod_mul hF.aemeasurable hG.aemeasurable
    _ ≤ bound := mul_le_mul' hmoment (hbrownian x)
  refine ⟨⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).mpr
    (hmass.trans_lt hbound)⟩, ?_⟩
  change (∫ w, f w ∂singleProductLaw μ W) ≤ bound.toReal + 1
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono hbound.ne hmass).trans (le_add_of_nonneg_right zero_le_one)

end FPPFluctuations.Landscape.Single

end
