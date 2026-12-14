module

public import FPPFluctuations.Landscape.Main.Single.Backward.Height
import FPPFluctuations.Landscape.Main.Single.BrownianTail.Parabola
import FPPFluctuations.Landscape.Main.Single.Positive.Geometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Gaussian control of the exterior height-change objective, uniformly for bounded drift
(ls:293). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private noncomputable def farBrownianWeight (b D x r : ℝ) (B : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ⨆ z : {z : ℝ // r ≤ |z - x|},
    ENNReal.ofReal (Real.exp (B x - B z - b * |(z : ℝ) - x| ^ 2 + D * |(z : ℝ) - x|))

private theorem measurable_farBrownianWeight (b D x r : ℝ) :
    Measurable (farBrownianWeight b D x r) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro z
  apply Continuous.lowerSemicontinuous
  apply ENNReal.continuous_ofReal.comp
  fun_prop

private theorem far_exp_le_product {t b D x r d u V : ℝ} (ht : 0 < t)
    (w : BrownianField) (hd : |d| ≤ D)
    (hfield : ∀ z : ℝ, fieldAt w.1 0 t ht x z ≤ V - b * |z - x| ^ 2)
    (hu : (u : EReal) < heightChange t ht {z | r ≤ |z - x|} d x w) :
    ENNReal.ofReal (Real.exp u) ≤ ENNReal.ofReal (Real.exp V) * farBrownianWeight b D x r w.2 := by
  obtain ⟨z, hz⟩ := lt_iSup_iff.mp hu
  have hdrift : -(d * ((z : ℝ) - x)) ≤ D * |(z : ℝ) - x| := calc
    _ ≤ |d| * |(z : ℝ) - x| := by
      rw [← abs_mul]
      exact neg_le_abs _
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  have hobj := EReal.coe_lt_coe_iff.mp hz
  have hbound : u ≤ V + (w.2 x - w.2 z - b * |(z : ℝ) - x| ^ 2 + D * |(z : ℝ) - x|) := by
    linarith only [hobj, hfield z, hdrift]
  let g (y : {z : ℝ // r ≤ |z - x|}) :=
    ENNReal.ofReal (Real.exp (w.2 x - w.2 y - b * |(y : ℝ) - x| ^ 2 + D * |(y : ℝ) - x|))
  have hg : g z ≤ farBrownianWeight b D x r w.2 := le_iSup g z
  calc
    _ ≤ ENNReal.ofReal (Real.exp
        (V + (w.2 x - w.2 z - b * |(z : ℝ) - x| ^ 2 + D * |(z : ℝ) - x|))) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hbound)
    _ = ENNReal.ofReal (Real.exp V) * g z := by
      dsimp only [g]
      rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ _ := mul_le_mul' le_rfl hg

/-- At fixed time, the exterior supremum lies below a negative quadratic cutoff
outside a Gaussian exceptional event. The constants are uniform on bounded drift intervals. -/
theorem measure_single_far_height_objective (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (D : ℝ) :
    ∃ k c C : ℝ, 0 < k ∧ 0 < c ∧ 0 < C ∧ ∀ x r d : ℝ, 0 ≤ r → |d| ≤ D →
      singleProductLaw μ W {w |
        ((-k * r ^ 2 : ℝ) : EReal) < heightChange t ht {z | r ≤ |z - x|} d x w} ≤
        ENNReal.ofReal (C * Real.exp (-c * r ^ 2)) := by
  obtain ⟨b, hb, M, hM, hintercept⟩ :=
    exists_single_positive_intercept μ hμ t ht 1 zero_lt_one
  obtain ⟨a, A, ha, hA, hbrownian⟩ :=
    single_brownian_parabola_moment W hW 1 b zero_lt_one hb D
  let k := a / 2
  let C := (M.toReal + 1) * A
  refine ⟨k, k, C, by positivity, by positivity, by positivity, ?_⟩
  intro x r d hr hd
  obtain ⟨V, hV, hupper, hmoment⟩ := hintercept x
  let F (K : Field) := ENNReal.ofReal (Real.exp (V K))
  let G := farBrownianWeight b D x r
  let ν := singleProductLaw μ W
  let ε := ENNReal.ofReal (Real.exp (-k * r ^ 2))
  have hF : Measurable F :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hV)
  have hG : Measurable G := measurable_farBrownianWeight b D x r
  have hupperProd : ∀ᵐ w ∂ν, ∀ z : ℝ,
      fieldAt w.1 0 t ht x z ≤ V w.1 - b * |z - x| ^ 2 :=
    Measure.quasiMeasurePreserving_fst.ae hupper
  have hmass : (∫⁻ w, F w.1 * G w.2 ∂ν) ≤ ENNReal.ofReal (C * Real.exp (-a * r ^ 2)) := by
    have hfieldBound : (∫⁻ K, F K ∂(μ : Measure Field)) ≤ ENNReal.ofReal (M.toReal + 1) := by
      have hFM : (∫⁻ K, F K ∂(μ : Measure Field)) ≤ M := by
        simpa only [one_mul, F] using hmoment
      refine hFM.trans ?_
      calc
        M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM.ne).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
    have hpathBound : (∫⁻ B, G B ∂(W : Measure C(ℝ, ℝ))) ≤
        ENNReal.ofReal (A * Real.exp (-a * r ^ 2)) := by
      simpa only [one_mul, G, farBrownianWeight] using hbrownian x r hr
    rw [show ν = (μ : Measure Field).prod (W : Measure C(ℝ, ℝ)) from rfl,
      lintegral_prod_mul hF.aemeasurable hG.aemeasurable]
    calc
      _ ≤ ENNReal.ofReal (M.toReal + 1) * ENNReal.ofReal (A * Real.exp (-a * r ^ 2)) :=
        mul_le_mul' hfieldBound hpathBound
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hsub : ∀ᵐ w ∂ν,
      w ∈ {w | ((-k * r ^ 2 : ℝ) : EReal) < heightChange t ht {z | r ≤ |z - x|} d x w} →
        w ∈ {w | ε ≤ F w.1 * G w.2} := by
    filter_upwards [hupperProd] with w hw hfar
    exact far_exp_le_product ht w hd hw hfar
  calc
    _ ≤ ν {w | ε ≤ F w.1 * G w.2} := measure_mono_ae hsub
    _ ≤ (∫⁻ w, F w.1 * G w.2 ∂ν) / ε :=
      meas_ge_le_lintegral_div ((hF.comp measurable_fst).mul
        (hG.comp measurable_snd)).aemeasurable (by positivity) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * Real.exp (-a * r ^ 2)) / ε := ENNReal.div_le_div_right hmass _
    _ = _ := by
      dsimp only [ε]
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub]
      congr 2
      dsimp only [k]
      ring

end FPPFluctuations.Landscape.Single

end
