module

public import FPPFluctuations.Landscape.Main.Rank.Transition.Kernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import FPPFluctuations.Landscape.Main.Rank.Transition.LikelihoodRatio
import FPPFluctuations.Curvature.Stability.Gauss.Cov.TwoSample
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Stochastic monotonicity of the survivor transition at ls:466. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private theorem rank_integral_mul_ge_mul_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r g : ℝ → ℝ} (hr : Monotone r) (hg : Monotone g)
    (hrLp : MemLp r 2 μ) (hgLp : MemLp g 2 μ) :
    (∫ y, r y ∂μ) * (∫ y, g y ∂μ) ≤ ∫ y, r y * g y ∂μ := by
  have hcov : 0 ≤ cov[r, g; μ] := by
    rw [FPPCurvature.covariance_eq_half_integral_prod μ r g hrLp hgLp]
    refine mul_nonneg (by norm_num) (integral_nonneg fun y => ?_)
    rcases le_total y.1 y.2 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hr h)) (sub_nonpos.mpr (hg h))
    · exact mul_nonneg (sub_nonneg.mpr (hr h)) (sub_nonneg.mpr (hg h))
  rw [covariance_eq_sub hrLp hgLp] at hcov
  exact sub_nonneg.mp hcov

private theorem rank_integral_min_mul_tendsto (μ : Measure ℝ) {r g : ℝ → ℝ}
    (hr : Measurable r) (hg : Measurable g) (hr₀ : ∀ y, 0 ≤ r y) (hg₀ : ∀ y, 0 ≤ g y)
    (hig : Integrable (fun y => r y * g y) μ) :
    Tendsto (fun n : ℕ => ∫ y, min (r y) n * g y ∂μ) atTop
      (𝓝 (∫ y, r y * g y ∂μ)) := by
  refine integral_tendsto_of_tendsto_of_monotone (fun n => ?_) hig ?_ ?_
  · refine hig.mono_nonneg ((hr.min measurable_const).mul hg).aestronglyMeasurable
      (Eventually.of_forall fun y => mul_nonneg (le_min (hr₀ y) (Nat.cast_nonneg n)) (hg₀ y))
      (Eventually.of_forall fun y => mul_le_mul_of_nonneg_right (min_le_left _ _) (hg₀ y))
  · exact Eventually.of_forall fun y i j hij =>
      mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hij)) (hg₀ y)
  · refine Eventually.of_forall fun y => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (r y)
    refine (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [min_eq_left (hN.trans (Nat.cast_le.mpr hn))]

/-- Comparison under an increasing likelihood ratio of total mass one. -/
private theorem rank_survivor_integral_le_of_likelihood
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r f : ℝ → ℝ} (hr : Measurable r) (hr₀ : ∀ y, 0 ≤ r y) (hrmono : Monotone r)
    (hν : ν = μ.withDensity (fun y => ENNReal.ofReal (r y)))
    (hf : Measurable f) (hfmono : Monotone f) (c : ℝ) (hc : ∀ y, |f y| ≤ c) :
    (∫ y, f y ∂μ) ≤ ∫ y, f y ∂ν := by
  let g : ℝ → ℝ := fun y => f y + c
  have hg : Measurable g := hf.add measurable_const
  have hgmono : Monotone g := fun _ _ hab => add_le_add_left (hfmono hab) c
  have hg₀ (y : ℝ) : 0 ≤ g y := by
    have := (abs_le.mp (hc y)).1
    dsimp [g]
    linarith
  have hgc (y : ℝ) : ‖g y‖ ≤ 2 * c := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ y)]
    have := (abs_le.mp (hc y)).2
    dsimp [g]
    linarith
  have hr_top : ∀ᵐ y ∂μ, ENNReal.ofReal (r y) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have change_integral (k : ℝ → ℝ) :
      (∫ y, k y ∂ν) = ∫ y, r y * k y ∂μ := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal hr_top]
    simp only [ENNReal.toReal_ofReal (hr₀ _), smul_eq_mul]
  have change_integrable {k : ℝ → ℝ} (hk : Integrable k ν) :
      Integrable (fun y => r y * k y) μ := by
    rw [hν, integrable_withDensity_iff_integrable_smul' hr.ennreal_ofReal hr_top] at hk
    simpa only [ENNReal.toReal_ofReal (hr₀ _), smul_eq_mul] using hk
  have hrint : Integrable r μ := by
    simpa only [mul_one] using change_integrable (integrable_const (1 : ℝ))
  have hrone : (∫ y, r y ∂μ) = 1 := by
    simpa only [mul_one, integral_const, probReal_univ, one_smul] using
      (change_integral (fun _ => 1)).symm
  have hrg : Integrable (fun y => r y * g y) μ :=
    change_integrable (Integrable.of_bound hg.aestronglyMeasurable _ (Eventually.of_forall hgc))
  have hr_lim : Tendsto (fun n : ℕ => ∫ y, min (r y) n ∂μ) atTop (𝓝 (1 : ℝ)) := by
    simpa only [mul_one, hrone] using rank_integral_min_mul_tendsto μ hr measurable_const hr₀
      (fun _ => zero_le_one) (show Integrable (fun y => r y * 1) μ by simpa using hrint)
  have hrg_lim := rank_integral_min_mul_tendsto μ hr hg hr₀ hg₀ hrg
  have htrunc (n : ℕ) :
      (∫ y, min (r y) n ∂μ) * (∫ y, g y ∂μ) ≤ ∫ y, min (r y) n * g y ∂μ := by
    refine rank_integral_mul_ge_mul_integral μ (fun _ _ hab => min_le_min_right _ (hrmono hab))
      hgmono ?_ (MemLp.of_bound hg.aestronglyMeasurable _ (Eventually.of_forall hgc))
    refine MemLp.of_bound (hr.min measurable_const).aestronglyMeasurable (n : ℝ)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hr₀ y) (Nat.cast_nonneg n))]
    exact min_le_right _ _
  have hle := le_of_tendsto_of_tendsto' (hr_lim.mul_const (∫ y, g y ∂μ)) hrg_lim htrunc
  rw [one_mul, ← change_integral g] at hle
  have hfint (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound hf.aestronglyMeasurable c (Eventually.of_forall hc)
  simpa only [g, integral_add (hfint _) (integrable_const c), integral_const, probReal_univ,
    one_smul, add_le_add_iff_right] using hle

theorem rank_survivorKernel_mono {T : ℝ≥0} (hT : 0 < T)
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) (hbound : ∀ y, w y ≤ 1)
    (a : ℝ) (hpos : ∀ y > a, 0 < w y) :
    (∀ x, IsProbabilityMeasure (rankSurvivorKernel T w x)) ∧
      ∀ f : ℝ → ℝ, Measurable f → Monotone f → (∃ c : ℝ, ∀ y, |f y| ≤ c) →
        Monotone (fun x => ∫ y, f y ∂(rankSurvivorKernel T w x)) := by
  have hprob := rank_isProbabilityMeasure_survivorKernel hT hw hbound hpos
  refine ⟨hprob, ?_⟩
  rintro f hf hfmono ⟨c, hc⟩ x z hxz
  let _ : IsProbabilityMeasure (rankSurvivorKernel T w x) := hprob x
  let _ : IsProbabilityMeasure (rankSurvivorKernel T w z) := hprob z
  exact rank_survivor_integral_le_of_likelihood (rankSurvivorKernel T w x)
    (rankSurvivorKernel T w z) (rank_measurable_survivorLikelihood T w x z)
    (rank_survivorLikelihood_nonneg T w x z) (rank_survivorLikelihood_monotone hT w hxz)
    (rank_survivorKernel_eq_withDensity hT hw hbound hpos x z) hf hfmono c hc

end FPPFluctuations.Landscape.Rank
