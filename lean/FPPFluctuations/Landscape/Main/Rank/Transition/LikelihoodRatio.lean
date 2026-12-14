module

public import FPPFluctuations.Landscape.Main.Rank.Transition.Kernel
import KPZDirectedLandscape.Brownian.Grid.Gaussian

/-! The likelihood ratio of survivor laws with a common survival weight, as used at ls:466. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private noncomputable def rankGaussianDensity (T : ℝ≥0) (x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (Real.exp (-((x - y) ^ 2) / (4 * (T : ℝ))) / Real.sqrt (4 * Real.pi * (T : ℝ)))

private theorem rank_measurable_gaussianDensity (T : ℝ≥0) (x : ℝ) :
    Measurable (rankGaussianDensity T x) := by
  unfold rankGaussianDensity
  fun_prop

private noncomputable def rankGaussianLogRatio (T : ℝ≥0) (x z y : ℝ) : ℝ :=
  (2 * (z - x) * y + x ^ 2 - z ^ 2) / (4 * (T : ℝ))

private theorem rank_gaussianDensity_mul_exp {T : ℝ≥0} (hT : 0 < T) (x z y : ℝ) :
    rankGaussianDensity T x y * ENNReal.ofReal (Real.exp (rankGaussianLogRatio T x z y)) =
      rankGaussianDensity T z y := by
  have hTr : 0 < (T : ℝ) := by exact_mod_cast hT
  unfold rankGaussianDensity rankGaussianLogRatio
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div, ← Real.exp_add]
  congr 3
  ring

/-- The survivor likelihood ratio from start `x` to start `z`. -/
@[expose] noncomputable def rankSurvivorLikelihood (T : ℝ≥0) (w : ℝ → ℝ≥0∞)
    (x z y : ℝ) : ℝ :=
  (∫⁻ u, w u ∂gaussianReal x (2 * T)).toReal *
    ((∫⁻ u, w u ∂gaussianReal z (2 * T))⁻¹).toReal *
      Real.exp ((2 * (z - x) * y + x ^ 2 - z ^ 2) / (4 * (T : ℝ)))

theorem rank_measurable_survivorLikelihood (T : ℝ≥0) (w : ℝ → ℝ≥0∞) (x z : ℝ) :
    Measurable (rankSurvivorLikelihood T w x z) := by
  unfold rankSurvivorLikelihood
  fun_prop

theorem rank_survivorLikelihood_nonneg (T : ℝ≥0) (w : ℝ → ℝ≥0∞) (x z y : ℝ) :
    0 ≤ rankSurvivorLikelihood T w x z y := by
  unfold rankSurvivorLikelihood
  positivity

theorem rank_survivorLikelihood_monotone {T : ℝ≥0} (hT : 0 < T)
    (w : ℝ → ℝ≥0∞) {x z : ℝ} (hxz : x ≤ z) :
    Monotone (rankSurvivorLikelihood T w x z) := by
  intro u v huv
  have hTr : 0 < (T : ℝ) := by exact_mod_cast hT
  unfold rankSurvivorLikelihood
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hh := mul_le_mul_of_nonneg_left huv
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hxz))
  exact div_le_div_of_nonneg_right (by linarith only [hh]) (by positivity)

private theorem rank_survivorKernel_eq_volume_withDensity {T : ℝ≥0} (hT : 0 < T)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (x : ℝ) :
    rankSurvivorKernel T w x = volume.withDensity (fun y =>
      (∫⁻ u, w u ∂gaussianReal x (2 * T))⁻¹ * (rankGaussianDensity T x y * w y)) := by
  unfold rankSurvivorKernel
  dsimp only
  conv_lhs =>
    arg 2
    rw [KPZDirectedLandscape.Brownian.gaussianReal_two_mul_eq_withDensity x hT]
  change _ • (volume.withDensity (rankGaussianDensity T x)).withDensity w = _
  rw [← withDensity_mul volume (rank_measurable_gaussianDensity T x) hw,
    ← withDensity_smul _ ((rank_measurable_gaussianDensity T x).mul hw)]
  rfl

/-- Multiplication by the likelihood ratio changes the starting height of the survivor law. -/
theorem rank_survivorKernel_eq_withDensity {T : ℝ≥0} (hT : 0 < T)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (hbound : ∀ y, w y ≤ 1)
    {a : ℝ} (hpos : ∀ y > a, 0 < w y) (x z : ℝ) :
    rankSurvivorKernel T w z = (rankSurvivorKernel T w x).withDensity
      (fun y => ENNReal.ofReal (rankSurvivorLikelihood T w x z y)) := by
  let X := ∫⁻ u, w u ∂gaussianReal x (2 * T)
  let Z := ∫⁻ u, w u ∂gaussianReal z (2 * T)
  obtain ⟨hXp, hXle⟩ := rank_survivorNormalizer_bounds hT hw hbound hpos x
  have hXtop : X ≠ ∞ := (hXle.trans_lt ENNReal.one_lt_top).ne
  have hZinv : Z⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (rank_survivorNormalizer_bounds hT hw hbound hpos z).1.ne'
  rw [rank_survivorKernel_eq_volume_withDensity hT hw z,
    rank_survivorKernel_eq_volume_withDensity hT hw x, ← withDensity_mul volume
      (f := fun y => X⁻¹ * (rankGaussianDensity T x y * w y))
      (measurable_const.mul ((rank_measurable_gaussianDensity T x).mul hw))
      (rank_measurable_survivorLikelihood T w x z).ennreal_ofReal]
  congr 1
  funext y
  change Z⁻¹ * (rankGaussianDensity T z y * w y) =
    (X⁻¹ * (rankGaussianDensity T x y * w y)) *
      ENNReal.ofReal (X.toReal * Z⁻¹.toReal * Real.exp (rankGaussianLogRatio T x z y))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hXtop, ENNReal.ofReal_toReal hZinv]
  symm
  calc
    _ = (X⁻¹ * X) * (Z⁻¹ * ((rankGaussianDensity T x y *
        ENNReal.ofReal (Real.exp (rankGaussianLogRatio T x z y))) * w y)) := by ac_rfl
    _ = _ := by
      rw [ENNReal.inv_mul_cancel hXp.ne' hXtop, one_mul, rank_gaussianDensity_mul_exp hT]

end FPPFluctuations.Landscape.Rank
