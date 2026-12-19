module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance
import FPPFluctuations.Landscape.AiryRow.WeakLimit

/-! Moments, mean and variance of normalized random variables converging in law to a reflected
limit (landscape.tex lines 141–146, eq:mean and eq:variance). -/

public section

namespace FPPFluctuations.Landscape.AiryRow

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Weak convergence to a reflected law and uniform absolute moment bounds give convergence of
all moments. -/
theorem airyRow_moments_of_uniform_bounds {X : ℕ+ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (χ : ProbabilityMeasure ℝ)
    (hlim : Tendsto (fun n => ProbabilityMeasure.map
        (⟨P, inferInstance⟩ : ProbabilityMeasure Ω) (X n)) atTop
      (𝓝 (χ.map (fun x => -x))))
    (hM : ∀ p : ℝ, 0 < p → ∃ M : ℝ≥0, ∀ n, ∫⁻ w, ENNReal.ofReal (|X n w| ^ p) ∂P ≤ M) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (χ : Measure ℝ) ∧
      (∀ n, Integrable (fun w => X n w ^ k) P) ∧
      Tendsto (fun n => ∫ w, X n w ^ k ∂P) atTop
        (𝓝 (∫ x, (-x) ^ k ∂(χ : Measure ℝ))) := by
  have hk : Measurable (fun x : ℝ => x ^ k) := by fun_prop
  have hM' : ∀ p : ℝ, 0 < p → ∃ M : ℝ≥0, ∀ n, ∫⁻ x, ENNReal.ofReal (|x| ^ p)
      ∂(ProbabilityMeasure.map
          (⟨P, inferInstance⟩ : ProbabilityMeasure Ω) (X n) : Measure ℝ) ≤ M := by
    intro p hp
    obtain ⟨M, h⟩ := hM p hp
    refine ⟨M, fun n => ?_⟩
    change ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂(P.map (X n)) ≤ M
    rw [lintegral_map (by fun_prop) (hX n)]
    exact h n
  obtain ⟨h₁, h₂, h₃⟩ := airyRow_moments_of_tendsto hlim hM' k
  change Integrable _ ((χ : Measure ℝ).map (fun x => -x)) at h₂
  refine ⟨?_, fun n => ?_, ?_⟩
  · have h := (h₂.comp_measurable measurable_neg).const_mul ((-1 : ℝ) ^ k)
    refine h.congr (ae_of_all _ fun x => ?_)
    change (-1 : ℝ) ^ k * (-x) ^ k = x ^ k
    rw [← mul_pow, neg_one_mul, neg_neg]
  · have h := h₁ n
    change Integrable _ (P.map (X n)) at h
    exact h.comp_measurable (hX n)
  · have hn (n : ℕ+) : ∫ x, x ^ k
        ∂(ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω) (X n) : Measure ℝ) =
        ∫ w, X n w ^ k ∂P :=
      integral_map (hX n).aemeasurable hk.aestronglyMeasurable
    have hχ : ∫ x, x ^ k ∂(χ.map (fun x => -x) : Measure ℝ) =
        ∫ x, (-x) ^ k ∂(χ : Measure ℝ) :=
      integral_map measurable_neg.aemeasurable hk.aestronglyMeasurable
    simp_rw [hn] at h₃
    rwa [hχ] at h₃

private theorem tendsto_bounded_mul_zero {b u : ℕ+ → ℝ} {C : ℝ} (hb : ∀ n, |b n| ≤ C)
    (hu : Tendsto u atTop (𝓝 0)) : Tendsto (fun n => b n * u n) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n => C * ‖u n‖) (fun n => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)
  · simpa only [norm_zero, mul_zero] using hu.norm.const_mul C

private theorem variance_eq_moments {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω')
    [IsProbabilityMeasure Q] {Y : Ω' → ℝ} (hY : Measurable Y)
    (h : Integrable (fun w => Y w ^ 2) Q) :
    variance Y Q = (∫ w, Y w ^ 2 ∂Q) - (∫ w, Y w ∂Q) ^ 2 :=
  variance_eq_sub ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr h)

/-- The first two moment limits of the normalized variables give the mean and the variance of
the original variables up to the stated errors. -/
theorem airyRow_mean_variance_of_moments {T : ℕ+ → Ω → ℝ} (hT : ∀ n, Measurable (T n))
    {G b r s : ℕ+ → ℝ} {C : ℝ} (hb : ∀ n, 0 < b n) (hbC : ∀ n, b n ≤ C) (hr : ∀ n, 0 < r n)
    (hs : ∀ n, s n = r n ^ 2) (χ : ProbabilityMeasure ℝ)
    (hmom : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) (χ : Measure ℝ) ∧
      (∀ n, Integrable (fun w => ((T n w - G n) / (b n * r n)) ^ k) P) ∧
      Tendsto (fun n => ∫ w, ((T n w - G n) / (b n * r n)) ^ k ∂P) atTop
        (𝓝 (∫ x, (-x) ^ k ∂(χ : Measure ℝ)))) :
    Tendsto (fun n => ((∫ w, T n w ∂P) - G n + b n * r n * ∫ x, x ∂(χ : Measure ℝ)) / r n)
        atTop (𝓝 0) ∧
      Tendsto (fun n => (variance (T n) P - b n ^ 2 * s n * variance id (χ : Measure ℝ)) / s n)
        atTop (𝓝 0) := by
  let X := fun n w => (T n w - G n) / (b n * r n)
  let m := ∫ x, x ∂(χ : Measure ℝ)
  have hX (n : ℕ+) : Measurable (X n) := ((hT n).sub_const _).div_const _
  have hX₁ (n : ℕ+) : Integrable (X n) P := by
    simpa only [pow_one] using (hmom 1).2.1 n
  have hTX (n : ℕ+) : T n = fun w => b n * r n * X n w + G n := by
    funext w
    have h := (mul_pos (hb n) (hr n)).ne'
    change _ = b n * r n * ((T n w - G n) / (b n * r n)) + G n
    rw [mul_div_cancel₀ _ h, sub_add_cancel]
  have hmean (n : ℕ+) : ∫ w, T n w ∂P = b n * r n * ∫ w, X n w ∂P + G n := by
    rw [hTX n, integral_add ((hX₁ n).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hvar (n : ℕ+) : variance (T n) P = (b n * r n) ^ 2 * variance (X n) P := by
    rw [hTX n, variance_add_const ((hX n).const_mul _).aestronglyMeasurable, variance_const_mul]
  have hlim₁ : Tendsto (fun n => ∫ w, X n w ∂P) atTop (𝓝 (-m)) := by
    have h := (hmom 1).2.2
    have hneg : ∫ x, -x ∂(χ : Measure ℝ) = -m := integral_neg (fun x : ℝ => x)
    simp only [pow_one, hneg] at h
    exact h
  have hlim₂ : Tendsto (fun n => ∫ w, X n w ^ 2 ∂P) atTop
      (𝓝 (∫ x, x ^ 2 ∂(χ : Measure ℝ))) := by
    have h := (hmom 2).2.2
    simp only [neg_sq] at h
    exact h
  constructor
  · have h₀ : Tendsto (fun n => (∫ w, X n w ∂P) + m) atTop (𝓝 0) := by
      simpa only [neg_add_cancel] using hlim₁.add_const m
    refine (tendsto_bounded_mul_zero (fun n => (abs_of_pos (hb n)).le.trans (hbC n))
      h₀).congr fun n => ?_
    have h := (hr n).ne'
    rw [hmean n]
    change _ = (b n * r n * ∫ w, X n w ∂P + G n - G n + b n * r n * m) / r n
    field_simp
    ring
  · have h₀ : Tendsto (fun n => variance (X n) P - variance id (χ : Measure ℝ)) atTop
        (𝓝 0) := by
      have hχ : variance id (χ : Measure ℝ) = (∫ x, x ^ 2 ∂(χ : Measure ℝ)) - (-m) ^ 2 := by
        rw [variance_eq_moments _ measurable_id (hmom 2).1, neg_sq]
        rfl
      have h := (hlim₂.sub (hlim₁.pow 2)).sub_const (variance id (χ : Measure ℝ))
      rw [← hχ, sub_self] at h
      refine h.congr fun n => ?_
      rw [variance_eq_moments P (hX n) ((hmom 2).2.1 n)]
    have hb₂ (n : ℕ+) : |b n ^ 2| ≤ C ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hb n).le (hbC n) 2
    refine (tendsto_bounded_mul_zero hb₂ h₀).congr fun n => ?_
    have h := (hr n).ne'
    rw [hvar n, hs n]
    field_simp

end FPPFluctuations.Landscape.AiryRow

end
