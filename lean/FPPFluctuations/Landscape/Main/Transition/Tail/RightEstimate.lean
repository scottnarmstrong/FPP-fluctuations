module

public import FPPFluctuations.Landscape.Main.Transition.Cells.RightCell
import FPPFluctuations.Landscape.Main.Transition.Tail.CellFactors
import KPZDirectedLandscape.Brownian.Tail.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrating the anchor height in the two first-hit bounds leaves a unit
Brownian maximum and a quadratic penalty for the new cell (ls:653–659). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private noncomputable abbrev W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))

private theorem wiener : Brownian.is_two_sided_wiener₂ (Brownian.brownianLaw 2 0) :=
  Brownian.is_two_sided_brownian_brownianLaw 2 0

private noncomputable abbrev cellMax := Brownian.windowAbsMax 0 0 1

private theorem abs_increment_le_cellMax (f : C(ℝ, ℝ)) {r : ℝ} (hr : r ∈ Icc 0 1) :
    |f r - f 0| ≤ cellMax f := by
  refine (Brownian.isGreatest_windowAbsMax 0 0 1 f).2 ?_
  exact ⟨r, by simpa only [NNReal.coe_one] using hr, by simp⟩

private theorem cellMax_nonneg (f : C(ℝ, ℝ)) : 0 ≤ cellMax f :=
  (abs_nonneg _).trans (abs_increment_le_cellMax f (r := 0) ⟨le_rfl, zero_le_one⟩)

private noncomputable def tailCutExp (H b k e : ℝ) (p : ℝ × C(ℝ, ℝ)) : ℝ :=
  (Iic (H + cellMax p.2)).indicator
    (fun z => Real.exp (b * z) * Real.exp (k + e * cellMax p.2)) p.1

private theorem tailCutExp_nonneg (H b k e : ℝ) (p : ℝ × C(ℝ, ℝ)) :
    0 ≤ tailCutExp H b k e p :=
  indicator_nonneg (fun _ _ => by positivity) _

private theorem measurable_tailCutExp (H b k e : ℝ) :
    Measurable (tailCutExp H b k e) := by
  have hm := (Brownian.measurable_windowAbsMax 0 0 1).comp
    (measurable_snd : Measurable (Prod.snd : ℝ × C(ℝ, ℝ) → C(ℝ, ℝ)))
  exact (((measurable_const.mul measurable_fst).exp).mul
    ((measurable_const.add (measurable_const.mul hm)).exp)).indicator
    (measurableSet_le measurable_fst (measurable_const.add hm))

private theorem integral_tailCutExp_height (H b k e : ℝ) (hb : 0 < b) (f : C(ℝ, ℝ)) :
    (∫ z, tailCutExp H b k e (z, f)) =
      (Real.exp (b * H + k) / b) * Real.exp ((b + e) * cellMax f) := by
  simp only [tailCutExp]
  rw [integral_indicator measurableSet_Iic, integral_mul_const, integral_exp_mul_Iic hb,
    show b * (H + cellMax f) = b * H + b * cellMax f by ring, add_mul, Real.exp_add,
    Real.exp_add, Real.exp_add, Real.exp_add]
  ring

private theorem integrable_tailCutExp (H b k e : ℝ) (hb : 0 < b) :
    Integrable (tailCutExp H b k e) (volume.prod W) := by
  refine (integrable_prod_iff' (measurable_tailCutExp H b k e).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun f => ?_, ?_⟩
  · simp only [tailCutExp]
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    exact (integrableOn_exp_mul_Iic hb _).mul_const _
  · simp_rw [Real.norm_of_nonneg (tailCutExp_nonneg _ _ _ _ _), integral_tailCutExp_height H b k e hb]
    exact (Brownian.integrable_exp_mul_windowAbsMax wiener 0 (b + e) 1).const_mul _

private theorem integral_tailCutExp_le (H b k e a : ℝ) (hb : 0 < b)
    (hbe : 0 ≤ b + e) (ha : b + e ≤ 2 * a) :
    (∫ z : ℝ, ∫ f, tailCutExp H b k e (z, f) ∂W) ≤
      4 / b * Real.exp (b * H + k + 4 * a ^ 2) := by
  have hi : Integrable (Function.uncurry fun z f => tailCutExp H b k e (z, f))
      (volume.prod W) := integrable_tailCutExp H b k e hb
  rw [integral_integral_swap hi]
  simp_rw [integral_tailCutExp_height H b k e hb]
  rw [integral_const_mul]
  have hm := Brownian.integral_exp_mul_windowAbsMax_le wiener 0 hbe 1
  simp only [NNReal.coe_one, mul_one] at hm
  have hsq : (b + e) ^ 2 ≤ 4 * a ^ 2 := by
    have := pow_le_pow_left₀ hbe ha 2
    nlinarith only [this]
  calc
    _ ≤ (Real.exp (b * H + k) / b) * (4 * Real.exp (4 * a ^ 2)) :=
      mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr hsq) (by norm_num))) (by positivity)
    _ = _ := by simp only [Real.exp_add]; ring

/-- An envelope retaining the phase at the spatial anchor and the possible
negative real parts of the two squared tilts. -/
theorem norm_gridBarrierTransform_add_right_le (h : ℝ → ℝ) (M c q : ℝ) (hc : 0 < c)
    (hq : 0 ≤ q) (hh : ∀ x, h x ≤ M - c * x ^ 2)
    (S J : Finset ℝ) (T : ℝ≥0) (hT : q ≤ T)
    (hS : ∀ x ∈ S, x ∈ Icc (q - (T : ℝ)) q) (hJ : ∀ x ∈ J, x ∈ Ioc q (q + 1))
    (lam mu : RightHalfPlane) :
    let l := (lam : ℂ)
    let m := (mu : ℂ)
    let a := l.re + m.re
    ‖gridBarrierTransform h (S ∪ J) lam mu - gridBarrierTransform h S lam mu‖ ≤
      (4 / a + 4 / m.re) * Real.exp (a * M + 4 * a ^ 2 - m.re * c * q ^ 2 +
        q * ((l ^ 2).re - (m ^ 2).re) + (T : ℝ) * max 0 (-(l ^ 2).re) +
        max 0 (-(m ^ 2).re)) := by
  classical
  dsimp only
  let l := (lam : ℂ)
  let m := (mu : ℂ)
  let a := l.re + m.re
  let b := m.re
  let H := M - c * q ^ 2
  let K := max 0 (-(m ^ 2).re)
  let D := (T : ℝ) * max 0 (-(l ^ 2).re)
  let p := q * ((l ^ 2).re - (m ^ 2).re)
  let F := rightCellIntegrand h S J q T lam mu
  let G := tailNewWeight h J q mu
  let A (z : ℝ) := Real.exp (l.re * z) + Real.exp (l.re * M + D)
  let P₁ := tailCutExp H a K b
  let P₂ := tailCutExp H b (K + (l.re * M + D)) b
  have ha : 0 < a := add_pos lam.property mu.property
  have hb : 0 < b := mu.property
  have hab : b ≤ a := le_add_of_nonneg_left lam.property.le
  obtain ⟨_, hi, hcell⟩ :=
    gridBarrierTransform_add_right_cell h q T hq hT S J hS hJ lam mu
  have hhM (x : ℝ) : h x ≤ M := (hh x).trans
    (sub_le_self _ (mul_nonneg hc.le (sq_nonneg _)))
  have hpoint (z : ℝ) (f : C(ℝ, ℝ)) : A z * ‖G z f‖ ≤ P₁ (z, f) + P₂ (z, f) := by
    by_cases hj : ∃ x ∈ J, z + (f (x - q) - f 0) ≤ h x
    · have hcut : z ∈ Iic (H + cellMax f) := by
        obtain ⟨x, hx, hhit⟩ := hj
        have hxq := (hJ x hx).1.le
        have hx₁ := (hJ x hx).2
        have hsq := pow_le_pow_left₀ hq hxq 2
        have hloss := mul_le_mul_of_nonneg_left hsq hc.le
        have hmax := abs_increment_le_cellMax f (r := x - q)
          ⟨sub_nonneg.mpr hxq, by linarith only [hx₁]⟩
        have hneg := neg_abs_le (f (x - q) - f 0)
        change z ≤ H + cellMax f
        dsimp only [H]
        linarith only [hhit, hh x, hmax, hneg, hloss]
      have hnorm : ‖G z f‖ ≤ Real.exp (b * z + (K + b * cellMax f)) := by
        unfold G tailNewWeight
        rw [ite_eq_left hj, Complex.norm_exp, Real.exp_le_exp]
        simp only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero, mul_zero, b]
        have hmax := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_increment_le_cellMax f (r := 1) ⟨zero_le_one, le_rfl⟩)) hb.le
        dsimp only [K, m]
        linarith only [hmax, le_max_right 0 (-((mu : ℂ) ^ 2).re)]
      refine (mul_le_mul_of_nonneg_left hnorm (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq ?_
      unfold P₁ P₂ tailCutExp
      simp only [indicator_of_mem hcut]
      rw [add_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> dsimp only [a, b] <;> ring
    · rw [show G z f = 0 from ite_eq_right hj, norm_zero, mul_zero]
      exact add_nonneg (tailCutExp_nonneg _ _ _ _ _) (tailCutExp_nonneg _ _ _ _ _)
  have hiP₁ : Integrable P₁ (volume.prod W) := integrable_tailCutExp H a K b ha
  have hiP₂ : Integrable P₂ (volume.prod W) := integrable_tailCutExp H b _ b hb
  have hin (z : ℝ) : Integrable (fun f => A z * ‖G z f‖) W :=
    ((integrable_tailNewWeight h J q mu z).norm).const_mul _
  have hbound : ∀ᵐ z ∂volume,
      ‖∫ f, F z f ∂W‖ ≤ ∫ f, (P₁ (z, f) + P₂ (z, f)) ∂W := by
    filter_upwards [(hiP₁.add hiP₂).prod_right_ae] with z hz
    rw [integral_rightCellIntegrand_factor h S J q T hS hJ lam mu z, norm_mul]
    refine (mul_le_mul (norm_integral_tailOldWeight_le h S q T hS lam M z
      (fun x _ => hhM x)) (norm_integral_le_integral_norm _) (norm_nonneg _)
      (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
    rw [← integral_const_mul]
    exact integral_mono (hin z) hz (hpoint z)
  have hp : ‖Complex.exp (q * (l ^ 2 - m ^ 2))‖ = Real.exp p := by
    rw [Complex.norm_exp]
    simp [p, Complex.mul_re, Complex.sub_re]
  change ‖gridBarrierTransform h (S ∪ J) lam mu - gridBarrierTransform h S lam mu‖ ≤ _
  rw [hcell, norm_mul, hp]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (integral_mono_ae hi.integral_prod_left.norm (hiP₁.add hiP₂).integral_prod_left hbound))
    (Real.exp_pos _).le |>.trans ?_
  have hsplit : (∫ z : ℝ, ∫ f, (P₁ (z, f) + P₂ (z, f)) ∂W) =
      (∫ z : ℝ, ∫ f, P₁ (z, f) ∂W) + ∫ z : ℝ, ∫ f, P₂ (z, f) ∂W := by
    rw [← integral_add hiP₁.integral_prod_left hiP₂.integral_prod_left]
    apply integral_congr_ae
    filter_upwards [hiP₁.prod_right_ae, hiP₂.prod_right_ae] with z hz₁ hz₂
    exact integral_add hz₁ hz₂
  change Real.exp p * (∫ z : ℝ, ∫ f, (P₁ (z, f) + P₂ (z, f)) ∂W) ≤ _
  rw [hsplit]
  have hp₁ := integral_tailCutExp_le H a K b a ha (add_nonneg ha.le hb.le) (by linarith only [hab])
  have hp₂ := integral_tailCutExp_le H b (K + (l.re * M + D)) b a hb
    (add_nonneg hb.le hb.le) (by linarith only [hab])
  refine (mul_le_mul_of_nonneg_left (add_le_add hp₁ hp₂) (Real.exp_pos _).le).trans ?_
  have er₁ : p + (a * H + K + 4 * a ^ 2) ≤
      a * M + 4 * a ^ 2 - b * c * q ^ 2 + p + D + K := by
    have h := mul_le_mul_of_nonneg_right hab (mul_nonneg hc.le (sq_nonneg q))
    have hd : 0 ≤ D := mul_nonneg T.coe_nonneg (le_max_left _ _)
    dsimp only [H]
    linarith only [h, hd]
  have er₂ : p + (b * H + (K + (l.re * M + D)) + 4 * a ^ 2) =
      a * M + 4 * a ^ 2 - b * c * q ^ 2 + p + D + K := by dsimp [a, b, H]; ring
  change _ ≤ (4 / a + 4 / b) *
    Real.exp (a * M + 4 * a ^ 2 - b * c * q ^ 2 + p + D + K)
  rw [mul_add]
  have hmul (x y : ℝ) :
      Real.exp p * (4 / x * Real.exp y) = 4 / x * Real.exp (p + y) := by
    rw [Real.exp_add]
    ring
  rw [hmul, hmul, er₂]
  calc
    _ ≤ 4 / a * Real.exp (a * M + 4 * a ^ 2 - b * c * q ^ 2 + p + D + K) +
        4 / b * Real.exp (a * M + 4 * a ^ 2 - b * c * q ^ 2 + p + D + K) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr er₁) (div_nonneg (by norm_num) ha.le)) le_rfl
    _ = _ := by ring

end FPPFluctuations.Landscape.Transition
