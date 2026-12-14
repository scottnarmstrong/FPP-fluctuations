module

public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Curvature.Profile.Defs.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import FPPFluctuations.Landscape.Main.Lattice.Chart.Curvature
import FPPFluctuations.Lattice.Convex.Basic
import FPPFluctuations.Lattice.Curv
import FPPFluctuations.Lattice.IntPowerScale.Comparison
import Mathlib.Analysis.Calculus.Taylor

/-! Compact-chart curvature and the longitudinal fluctuation and transverse scales
(ls:789–795, pl:3324–3327). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem km4_taylor_remainder {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {t v : ℝ} (hv : v ≠ 0) :
    ∃ x ∈ uIcc t (t + v), g (t + v) - g t - deriv g t * v =
      iteratedDeriv 2 g x * v ^ 2 / 2 := by
  have ht : t ≠ t + v := by
    intro heq
    apply hv
    linarith only [heq]
  obtain ⟨x, hx, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) ht hg.contDiffOn
  have hdiff : derivWithin g (uIcc t (t + v)) t = deriv g t :=
    (hg.differentiable (by norm_num) t).derivWithin
      (uniqueDiffOn_uIcc ht t left_mem_uIcc)
  have htaylor : taylorWithinEval g 1 (uIcc t (t + v)) t (t + v) =
      g t + deriv g t * v := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_one, hdiff, smul_eq_mul, mul_comm]
  refine ⟨x, Ioo_subset_Icc_self hx, ?_⟩
  rw [htaylor] at hrem
  norm_num [Nat.factorial] at hrem
  linarith only [hrem]

private theorem km4_secondDiff_quadratic (g : PtNorm 1) (hg : ContDiff ℝ 2 (slopeCost g))
    {A c C θ : ℝ} (hθ : |θ| ≤ A)
    (hcurv : ∀ t : ℝ, |t| ≤ A + 1 →
      c ≤ iteratedDeriv 2 (slopeCost g) t ∧ iteratedDeriv 2 (slopeCost g) t ≤ C) :
    ∀ u : ℝ, 0 < u → u ≤ 1 →
      c / 2 * u ^ 2 ≤ secondDiff g θ u ∧ secondDiff g θ u ≤ C / 2 * u ^ 2 := by
  apply secondDiff_bounds_of_curvatureBounds g θ _ _ (deriv (slopeCost g) θ) 1
  intro v hv
  by_cases hv₀ : v = 0
  · simp [hv₀]
  obtain ⟨x, hx, heq⟩ := km4_taylor_remainder hg (t := θ) hv₀
  have hxt := abs_sub_left_of_mem_uIcc hx
  rw [add_sub_cancel_left] at hxt
  have hxbound : |x| ≤ A + 1 := calc
    |x| = |(x - θ) + θ| := by rw [sub_add_cancel]
    _ ≤ |x - θ| + |θ| := abs_add_le _ _
    _ ≤ A + 1 := by linarith only [hxt, hv, hθ]
  obtain ⟨hl, hh⟩ := hcurv x hxbound
  rw [heq]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg v)],
    by linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg v)]⟩

private theorem km4_secondDiff_linear (g : PtNorm 1) {θ a u : ℝ} (hu : 1 ≤ u)
    (ha : a ≤ secondDiff g θ 1) : a * u ≤ secondDiff g θ u := by
  have hup : 0 < u := zero_lt_one.trans_le hu
  have h := secondDiff_div_le g θ hup.le hu
  rw [div_self hup.ne'] at h
  exact (le_div_iff₀ hup).1 (ha.trans h)

private theorem km4_trial_quadratic {s q : ℝ} (hq : 0 < q) (hs : q ^ 3 = s) (k : ℝ) :
    s * (((k * q) ^ 2 / s) ^ 2) = k ^ 4 * q := by
  rw [← hs]
  field_simp

private theorem km4_scale_tests (g : PtNorm 1) {θ a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hquad : ∀ u : ℝ, 0 < u → u ≤ 1 →
      a * u ^ 2 ≤ secondDiff g θ u ∧ secondDiff g θ u ≤ b * u ^ 2) :
    ∀ s : ℝ, 1 ≤ s →
      min 1 b⁻¹ * s ^ ((1 : ℝ) / 3) ≤ scaleR g s θ ∧
        scaleR g s θ ≤ max 1 a⁻¹ * s ^ ((1 : ℝ) / 3) := by
  intro s hs
  have hsp : 0 < s := zero_lt_one.trans_le hs
  let q := s ^ ((1 : ℝ) / 3)
  have hq : 1 ≤ q := Real.one_le_rpow hs (by norm_num)
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hcube : q ^ 3 = s := by
    dsimp [q]
    rw [← Real.rpow_mul_natCast hsp.le]
    norm_num
  constructor
  · let k := min 1 b⁻¹
    have hk : 0 < k := lt_min zero_lt_one (inv_pos.mpr hb)
    have hk₁ : k ≤ 1 := min_le_left _ _
    have hbk : b * k ≤ 1 := by
      calc
        b * k ≤ b * b⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le
        _ = 1 := mul_inv_cancel₀ hb.ne'
    change k * q ≤ scaleR g s θ
    apply int_le_scaleR_of_mul_secondDiff_le g hsp θ (mul_pos hk hqp)
    let u := (k * q) ^ 2 / s
    have hu : 0 < u := div_pos (sq_pos_of_pos (mul_pos hk hqp)) hsp
    have hu₁ : u ≤ 1 := by
      apply (div_le_one hsp).2
      calc
        (k * q) ^ 2 ≤ q ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hk.le hqp.le)
            (mul_le_of_le_one_left hqp.le hk₁) 2
        _ ≤ q ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg q) hq
        _ = s := hcube
    have hk₂ : k ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ hk.le hk₁ 2
    have hfactor : b * k ^ 4 ≤ k := calc
      b * k ^ 4 = (b * k) * k ^ 2 * k := by ring
      _ ≤ 1 * 1 * k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hbk hk₂ (pow_nonneg hk.le _) zero_le_one) hk.le
      _ = k := by simp
    calc
      s * secondDiff g θ u ≤ s * (b * u ^ 2) :=
        mul_le_mul_of_nonneg_left (hquad u hu hu₁).2 hsp.le
      _ = (b * k ^ 4) * q := by
        rw [mul_left_comm s, km4_trial_quadratic hqp hcube k]
        ring
      _ ≤ k * q := mul_le_mul_of_nonneg_right hfactor hqp.le
  · let K := max 1 a⁻¹
    have hK₁ : 1 ≤ K := le_max_left _ _
    have hK : 0 < K := zero_lt_one.trans_le hK₁
    have haK : 1 ≤ a * K := by
      calc
        1 = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
        _ ≤ a * K := mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le
    change scaleR g s θ ≤ K * q
    apply int_scaleR_le_of_le_mul_secondDiff g hsp θ (mul_pos hK hqp)
    let u := (K * q) ^ 2 / s
    have hu : 0 < u := div_pos (sq_pos_of_pos (mul_pos hK hqp)) hsp
    by_cases hu₁ : u ≤ 1
    · have hK₂ : 1 ≤ K ^ 2 := one_le_pow₀ hK₁
      have hfactor : K ≤ a * K ^ 4 := calc
        K = 1 * 1 * K := by simp
        _ ≤ (a * K) * K ^ 2 * K :=
          mul_le_mul_of_nonneg_right (mul_le_mul haK hK₂ zero_le_one
            (mul_nonneg ha.le hK.le)) hK.le
        _ = a * K ^ 4 := by ring
      calc
        K * q ≤ (a * K ^ 4) * q := mul_le_mul_of_nonneg_right hfactor hqp.le
        _ = s * (a * u ^ 2) := by
          rw [mul_left_comm s, km4_trial_quadratic hqp hcube K]
          ring
        _ ≤ s * secondDiff g θ u :=
          mul_le_mul_of_nonneg_left (hquad u hu hu₁).1 hsp.le
    · have ha₁ : a ≤ secondDiff g θ 1 := by
        simpa only [one_pow, mul_one] using (hquad 1 zero_lt_one le_rfl).1
      have hlinear := km4_secondDiff_linear g (le_of_not_ge hu₁) ha₁
      have haKq : 1 ≤ a * (K * q) := by
        rw [← mul_assoc]
        exact haK.trans (le_mul_of_one_le_right (by positivity) hq)
      calc
        K * q ≤ (a * (K * q)) * (K * q) := le_mul_of_one_le_left (by positivity) haKq
        _ = s * (a * u) := by
          dsimp [u]
          field_simp
        _ ≤ s * secondDiff g θ u := mul_le_mul_of_nonneg_left hlinear hsp.le

private theorem km4_chart_estimates (g : PtNorm 1) (hg : ContDiff ℝ 2 (slopeCost g))
    {A a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hcurv : ∀ θ : ℝ, |θ| ≤ A + 1 →
      a ≤ iteratedDeriv 2 (slopeCost g) θ ∧ iteratedDeriv 2 (slopeCost g) θ ≤ b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ θ : ℝ, |θ| ≤ A →
      c ≤ iteratedDeriv 2 (slopeCost g) θ ∧ iteratedDeriv 2 (slopeCost g) θ ≤ C ∧
      ∀ s : ℝ, 1 ≤ s →
        c * s ^ ((1 : ℝ) / 3) ≤ scaleR g s θ ∧ scaleR g s θ ≤ C * s ^ ((1 : ℝ) / 3) ∧
        c * s ^ ((2 : ℝ) / 3) ≤ scaleW g s θ ∧ scaleW g s θ ≤ C * s ^ ((2 : ℝ) / 3) := by
  let k := min 1 (b / 2)⁻¹
  let K := max 1 (a / 2)⁻¹
  have hk : 0 < k := lt_min zero_lt_one (by positivity)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let c := min a (min k (k ^ 2))
  let C := max b (max K (K ^ 2))
  have hc : 0 < c := lt_min ha (lt_min hk (sq_pos_of_pos hk))
  have hC : 0 < C := hb.trans_le (le_max_left _ _)
  have hck : c ≤ k := (min_le_right _ _).trans (min_le_left _ _)
  have hck₂ : c ≤ k ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hKC : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂C : K ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c, C, hc, hC, fun θ hθ => ?_⟩
  have hθcurv := hcurv θ (hθ.trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨(min_le_left _ _).trans hθcurv.1, hθcurv.2.trans (le_max_left _ _), ?_⟩
  intro s hs
  let q := s ^ ((1 : ℝ) / 3)
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have hq : 0 ≤ q := Real.rpow_nonneg hs₀ _
  have hq₂ : q ^ 2 = s ^ ((2 : ℝ) / 3) := by
    dsimp [q]
    rw [← Real.rpow_mul_natCast hs₀]
    norm_num
  have hquad := km4_secondDiff_quadratic g hg hθ hcurv
  have hR : k * q ≤ scaleR g s θ ∧ scaleR g s θ ≤ K * q :=
    km4_scale_tests g (half_pos ha) (half_pos hb) hquad s hs
  have hl₂ := pow_le_pow_left₀ (mul_nonneg hk.le hq) hR.1 2
  have hu₂ := pow_le_pow_left₀ ((mul_nonneg hk.le hq).trans hR.1) hR.2 2
  rw [mul_pow, hq₂] at hl₂
  rw [mul_pow, hq₂] at hu₂
  refine ⟨(mul_le_mul_of_nonneg_right hck hq).trans hR.1,
    hR.2.trans (mul_le_mul_of_nonneg_right hKC hq), ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hck₂ (Real.rpow_nonneg hs₀ _)).trans hl₂
  · exact hu₂.trans (mul_le_mul_of_nonneg_right hK₂C (Real.rpow_nonneg hs₀ _))

/-- Curvature and the two intrinsic scales, uniformly on any bounded characteristic chart. -/
theorem km4_chart_bounds
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : PtNorm 1) (_hg : IsTimeConstant P g) :
    ContDiff ℝ 2 (slopeCost g) ∧ ∀ A : ℝ, 0 ≤ A →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ θ : ℝ, |θ| ≤ A →
        c ≤ iteratedDeriv 2 (slopeCost g) θ ∧ iteratedDeriv 2 (slopeCost g) θ ≤ C ∧
        ∀ s : ℝ, 1 ≤ s →
          c * s ^ ((1 : ℝ) / 3) ≤ scaleR g s θ ∧ scaleR g s θ ≤ C * s ^ ((1 : ℝ) / 3) ∧
          c * s ^ ((2 : ℝ) / 3) ≤ scaleW g s θ ∧ scaleW g s θ ≤ C * s ^ ((2 : ℝ) / 3) := by
  obtain ⟨hg, hcompact⟩ := km4_compact_slope_curvature F P _hU _hP g _hg
  refine ⟨hg, fun A hA => ?_⟩
  obtain ⟨a, b, ha, hb, hcurv⟩ := hcompact (A + 1) (by linarith only [hA])
  exact km4_chart_estimates g hg ha hb hcurv

end FPPFluctuations.Landscape.Lattice
