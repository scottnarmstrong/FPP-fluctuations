module

public import Mathlib.Analysis.Complex.Norm
public import KPZDirectedLandscape.Frozen.Defs.ScatterContour
public import KPZDirectedLandscape.Frozen.Defs.ScatterTangent
import Mathlib.Tactic.Linarith

/-!
# Algebra of the upward scattering contour

The quadratic balance, cubic decay and reflection used for the Airy contour
at ls:626–630 and ls:695–701.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private theorem scatterContour_parts (u : ℝ) :
    (scatterContour u : ℂ).re = Real.sqrt (1 + u ^ 2) ∧ (scatterContour u : ℂ).im = u := by
  simp only [scatterContour, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
    sub_zero, add_zero, zero_add, and_self]

private theorem scatterTangent_parts (u : ℝ) :
    (scatterTangent u).re = u / Real.sqrt (1 + u ^ 2) ∧ (scatterTangent u).im = 1 := by
  simp only [scatterTangent, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, add_zero, zero_add, and_self]

/-- Reflection of the contour parameter conjugates the contour point. -/
theorem scatterContour_neg (u : ℝ) :
    (scatterContour (-u) : ℂ) = starRingEnd ℂ (scatterContour u : ℂ) := by
  rcases scatterContour_parts u with ⟨hre, him⟩
  rcases scatterContour_parts (-u) with ⟨hneg_re, hneg_im⟩
  apply Complex.ext
  · rw [Complex.conj_re, hneg_re, hre, neg_sq]
  · rw [Complex.conj_im, hneg_im, him]

/-- Under parameter reflection, the conjugated tangent changes sign. -/
theorem scatterTangent_neg (u : ℝ) :
    scatterTangent (-u) = -starRingEnd ℂ (scatterTangent u) := by
  rcases scatterTangent_parts u with ⟨hre, him⟩
  rcases scatterTangent_parts (-u) with ⟨hneg_re, hneg_im⟩
  apply Complex.ext
  · rw [Complex.neg_re, Complex.conj_re, hneg_re, hre, neg_sq, neg_div]
  · rw [Complex.neg_im, Complex.conj_im, hneg_im, him, neg_neg]

private theorem scatterContour_decay {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hs_lower : r / 2 ≤ s) (hs_upper : s ≤ r) :
    s * (2 - r ^ 2) ≤ 6 - (1 / 4) * r ^ 3 := by
  by_cases h : 2 ≤ r
  · have hr_sq : 4 ≤ r ^ 2 := by nlinarith only [h, sq_nonneg (r - 2)]
    have hfactor : r ^ 2 / 2 ≤ r ^ 2 - 2 := by linarith only [hr_sq]
    calc
      s * (2 - r ^ 2) = -(s * (r ^ 2 - 2)) := by ring
      _ ≤ -(s * (r ^ 2 / 2)) := neg_le_neg (mul_le_mul_of_nonneg_left hfactor hs)
      _ ≤ -((r / 2) * (r ^ 2 / 2)) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hs_lower (by positivity))
      _ ≤ 6 - (1 / 4) * r ^ 3 := by linarith only
  · have hr_two : r ≤ 2 := le_of_lt (lt_of_not_ge h)
    have hcube : r ^ 3 ≤ 8 := by
      calc
        r ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ hr hr_two 3
        _ = 8 := by norm_num
    have hproduct : s * (2 - r ^ 2) ≤ s * 2 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg r)) hs
    linarith only [hproduct, hs_upper, hr_two, hcube]

private theorem scatterTangent_norm_le (u : ℝ) : ‖scatterTangent u‖ ≤ 2 := by
  let s := Real.sqrt (1 + u ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs_sq : s ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hu : |u| ≤ s := le_of_sq_le_sq (by rw [sq_abs, hs_sq]; linarith only) hs.le
  have hdiv : |u / s| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]
    exact hu
  have hdiv_sq : (u / s) ^ 2 ≤ 1 := by
    calc
      (u / s) ^ 2 = |u / s| ^ 2 := (sq_abs _).symm
      _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiv 2
      _ = 1 := one_pow 2
  have hnorm_sq : ‖scatterTangent u‖ ^ 2 = (u / s) ^ 2 + 1 := by
    rcases scatterTangent_parts u with ⟨hre, him⟩
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    change (u / s) * (u / s) + 1 * 1 = _
    ring
  apply le_of_sq_le_sq _ (by norm_num)
  rw [hnorm_sq]
  linarith only [hdiv_sq]

/-- Real-part and tangent estimates of the upward contour (ls:626–630). -/
theorem scatterContour_estimates :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ u : ℝ, let z := (scatterContour u : ℂ)
        1 ≤ z.re ∧ (z ^ 2).re = 1 ∧ ‖z‖ ^ 2 = 1 + 2 * u ^ 2 ∧
          (z ^ 3).re ≤ C - c * ‖z‖ ^ 3 ∧ ‖scatterTangent u‖ ≤ 2 := by
  refine ⟨6, 1 / 4, by norm_num, by norm_num, ?_⟩
  intro u
  let z := (scatterContour u : ℂ)
  let s := Real.sqrt (1 + u ^ 2)
  change 1 ≤ z.re ∧ (z ^ 2).re = 1 ∧ ‖z‖ ^ 2 = 1 + 2 * u ^ 2 ∧
    (z ^ 3).re ≤ 6 - (1 / 4) * ‖z‖ ^ 3 ∧ ‖scatterTangent u‖ ≤ 2
  obtain ⟨hre, him⟩ : z.re = s ∧ z.im = u := scatterContour_parts u
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hre_lower : 1 ≤ z.re := by
    rw [hre]
    nlinarith only [hs, hs_sq, sq_nonneg u]
  have hsq_re : (z ^ 2).re = 1 := by
    rw [pow_two, Complex.mul_re, hre, him]
    linarith only [hs_sq]
  have hsq_im : (z ^ 2).im = 2 * s * u := by
    rw [pow_two, Complex.mul_im, hre, him]
    ring
  have hnorm_sq : ‖z‖ ^ 2 = 1 + 2 * u ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    linarith only [hs_sq]
  have hcube_re : (z ^ 3).re = s * (2 - ‖z‖ ^ 2) := by
    rw [pow_succ, Complex.mul_re, hsq_re, hsq_im, hre, him, hnorm_sq]
    ring
  have hs_lower : ‖z‖ / 2 ≤ s := by
    apply le_of_sq_le_sq _ hs
    rw [div_pow, hnorm_sq, hs_sq]
    linarith only [sq_nonneg u]
  have hs_upper : s ≤ ‖z‖ := by
    simpa only [hre, abs_of_nonneg hs] using Complex.abs_re_le_norm z
  refine ⟨hre_lower, hsq_re, hnorm_sq, ?_, scatterTangent_norm_le u⟩
  rw [hcube_re]
  exact scatterContour_decay (norm_nonneg z) hs hs_lower hs_upper

end FPPFluctuations.Landscape.Transition
