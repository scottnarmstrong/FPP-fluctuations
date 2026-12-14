module

public import KPZDirectedLandscape.Brownian.Fdd.Increment
public import KPZDirectedLandscape.Brownian.Tail.WindowMax
import KPZDirectedLandscape.Brownian.Tail.Exponential
import Mathlib.Probability.Moments.Basic

/-! Exponential bounds on unit windows for variance-two Brownian motion (ls:264, 289). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- A measurable exponential majorant on the window from `s` to `s + 1`. -/
noncomputable def brownianUnitWeight (a s : ℝ) (B : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (a * (B 0 - B s + Brownian.windowAbsMax s 0 1 B)))

theorem measurable_brownianUnitWeight (a s : ℝ) : Measurable (brownianUnitWeight a s) := by
  unfold brownianUnitWeight
  have he (t : ℝ) : Measurable (fun B : C(ℝ, ℝ) => B t) := ContinuousMap.measurable_eval t
  exact ((measurable_const.mul
    (((he 0).sub (he s)).add (Brownian.measurable_windowAbsMax s 0 1))).exp).ennreal_ofReal

theorem brownianUnitWeight_bound (a s t : ℝ) (ha : 0 ≤ a) (ht : t - s ∈ Icc 0 1)
    (B : C(ℝ, ℝ)) :
    ENNReal.ofReal (Real.exp (a * (B 0 - B t))) ≤ brownianUnitWeight a s B := by
  have hm := (Brownian.isGreatest_windowAbsMax s 0 1 B).2
    (mem_image_of_mem (fun u : ℝ => |B (s + u) - B s - 0 * u|) ht)
  rw [zero_mul, sub_zero, show s + (t - s) = t by ring] at hm
  have hinc := (neg_le_abs (B t - B s)).trans hm
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith only [hinc]) ha))

/-- The window weight uses the increment from the anchor and a unit oscillation.
The square bound on their product needs no independence. -/
theorem lintegral_brownianUnitWeight_le {W : Brownian.PathLaw}
    (hW : Brownian.is_two_sided_brownian 2 0 W) (a s R : ℝ) (ha : 0 ≤ a)
    (hR : 1 ≤ R) (hs : |s| ≤ R) :
    (∫⁻ B, brownianUnitWeight a s B ∂(W : Measure C(ℝ, ℝ))) ≤
      ENNReal.ofReal (5 * Real.exp (4 * a ^ 2 * R)) := by
  let f : C(ℝ, ℝ) → ℝ := fun B => Real.exp ((2 * a) * (B 0 - B s))
  let g : C(ℝ, ℝ) → ℝ := fun B => Real.exp ((2 * a) * Brownian.windowAbsMax s 0 1 B)
  have heq : ∫ B, f B ∂(W : Measure C(ℝ, ℝ)) = Real.exp (4 * a ^ 2 * |s|) := by
    change mgf (fun B : C(ℝ, ℝ) => B 0 - B s) (W : Measure C(ℝ, ℝ)) (2 * a) = _
    rw [mgf_gaussianReal (Brownian.hasLaw_increment hW s 0)]
    simp only [zero_mul, zero_add, NNReal.coe_mul,
      NNReal.coe_ofNat, Real.coe_toNNReal _ (abs_nonneg _)]
    rw [zero_sub, abs_neg]
    congr 1
    ring
  have hf : Integrable f (W : Measure C(ℝ, ℝ)) := by
    apply mgf_pos_iff.mp
    change 0 < ∫ B, f B ∂(W : Measure C(ℝ, ℝ))
    rw [heq]
    exact Real.exp_pos _
  have hga : 0 ≤ 2 * a := mul_nonneg (by norm_num) ha
  have hg : Integrable g (W : Measure C(ℝ, ℝ)) :=
    Brownian.integrable_exp_mul_windowAbsMax hW s (2 * a) 1
  have hg_le : ∫ B, g B ∂(W : Measure C(ℝ, ℝ)) ≤ 4 * Real.exp (4 * a ^ 2) := by
    convert Brownian.integral_exp_mul_windowAbsMax_le hW s hga 1 using 2
    push_cast
    ring
  have hweight (B : C(ℝ, ℝ)) : brownianUnitWeight a s B ≤ ENNReal.ofReal (f B + g B) := by
    apply ENNReal.ofReal_le_ofReal
    rw [mul_add, Real.exp_add]
    have hf_sq : f B = Real.exp (a * (B 0 - B s)) ^ 2 := by
      dsimp [f]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hg_sq : g B = Real.exp (a * Brownian.windowAbsMax s 0 1 B) ^ 2 := by
      dsimp [g]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [hf_sq, hg_sq]
    nlinarith only [sq_nonneg (Real.exp (a * (B 0 - B s)) -
      Real.exp (a * Brownian.windowAbsMax s 0 1 B)),
      (Real.exp_pos (a * (B 0 - B s))).le,
      (Real.exp_pos (a * Brownian.windowAbsMax s 0 1 B)).le]
  refine (lintegral_mono hweight).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun B => f B + g B) (hf.add hg)
    (Eventually.of_forall fun B => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
    integral_add hf hg, heq]
  apply ENNReal.ofReal_le_ofReal
  have hcoef : 0 ≤ 4 * a ^ 2 := by positivity
  have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hcoef)
  have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR hcoef)
  rw [mul_one] at h2
  linarith only [h1, h2, hg_le]

end FPPFluctuations.Landscape.Single
