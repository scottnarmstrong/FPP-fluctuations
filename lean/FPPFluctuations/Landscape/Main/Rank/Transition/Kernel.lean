module

public import Mathlib.Probability.Distributions.Gaussian.Real
import KPZDirectedLandscape.Brownian.Grid.Gaussian

/-! Normalization of the variance-two Gaussian survivor transition at ls:466. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

/-- The Gaussian transition weighted by the survival weight and normalized to unit mass. -/
@[expose] noncomputable def rankSurvivorKernel (T : ℝ≥0) (w : ℝ → ℝ≥0∞) (x : ℝ) :
    Measure ℝ :=
  let Z := ∫⁻ y, w y ∂(gaussianReal x (2 * T))
  Z⁻¹ • (gaussianReal x (2 * T)).withDensity w

/-- The total survival weight lies in `(0, 1]` if the weight is positive above a threshold. -/
theorem rank_survivorNormalizer_bounds {T : ℝ≥0} (hT : 0 < T)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (hbound : ∀ y, w y ≤ 1)
    {a : ℝ} (hpos : ∀ y > a, 0 < w y) (x : ℝ) :
    0 < (∫⁻ y, w y ∂gaussianReal x (2 * T)) ∧
      (∫⁻ y, w y ∂gaussianReal x (2 * T)) ≤ 1 := by
  constructor
  · let p : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal
      (Real.exp (-((x - y) ^ 2) / (4 * (T : ℝ))) / Real.sqrt (4 * Real.pi * (T : ℝ)))
    have hp : Measurable p := by fun_prop
    have hp_pos (y : ℝ) : 0 < p y := by
      have hTr : 0 < (T : ℝ) := by exact_mod_cast hT
      exact ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by positivity)))
    rw [KPZDirectedLandscape.Brownian.gaussianReal_two_mul_eq_withDensity x hT,
      lintegral_withDensity_eq_lintegral_mul volume hp hw]
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    have hae := (lintegral_eq_zero_iff (hp.mul hw)).mp hz
    have hnull : volume (Ioo a (a + 1)) = 0 := by
      apply measure_mono_null (t := {y | ¬ (p * w) y = 0}) _ (ae_iff.mp hae)
      intro y hy
      exact mul_ne_zero (hp_pos y).ne' (hpos y hy.1).ne'
    rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one] at hnull
    exact one_ne_zero hnull
  · calc
      (∫⁻ y, w y ∂gaussianReal x (2 * T)) ≤ ∫⁻ _, 1 ∂gaussianReal x (2 * T) :=
        lintegral_mono hbound
      _ = 1 := by simp

/-- A positive, bounded survival weight gives a probability transition. -/
theorem rank_isProbabilityMeasure_survivorKernel {T : ℝ≥0} (hT : 0 < T)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (hbound : ∀ y, w y ≤ 1)
    {a : ℝ} (hpos : ∀ y > a, 0 < w y) (x : ℝ) :
    IsProbabilityMeasure (rankSurvivorKernel T w x) := by
  obtain ⟨hZpos, hZle⟩ := rank_survivorNormalizer_bounds hT hw hbound hpos x
  constructor
  rw [rankSurvivorKernel, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ENNReal.inv_mul_cancel hZpos.ne' (hZle.trans_lt ENNReal.one_lt_top).ne]

end FPPFluctuations.Landscape.Rank
