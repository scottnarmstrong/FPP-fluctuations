module

public import FPPFluctuations.Landscape.Main.Single.Reference.Parameters
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import FPPFluctuations.Landscape.Main.Single.Analytic.Limit
import FPPFluctuations.Landscape.Main.Single.Analytic.Polydisc
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Analyticity from integrability at real corners and convergence of fixed derivatives. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

private noncomputable def splitLinear (a : ℝ × ℝ × ℝ) : SingleParameters →L[ℂ] ℂ :=
  (a.1 : ℂ) • ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ) +
    (a.2.1 : ℂ) • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))) +
    (a.2.2 : ℂ) • ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)))

private theorem splitLinear_apply (a : ℝ × ℝ × ℝ) (p : SingleParameters) :
    splitLinear a p = (a.1 : ℂ) * p.1 + (a.2.1 : ℂ) * p.2.1 + (a.2.2 : ℂ) * p.2.2 := by
  simp [splitLinear, smul_eq_mul]

private theorem splitLinear_norm_le (a : ℝ × ℝ × ℝ) :
    ‖splitLinear a‖ ≤ |a.1| + |a.2.1| + |a.2.2| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [splitLinear_apply, add_mul, add_mul]
  have h₁ : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
  have h₂ : ‖p.2.1‖ ≤ ‖p‖ := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : ‖p.2.2‖ ≤ ‖p‖ := (le_max_right _ _).trans (le_max_right _ _)
  calc
    _ ≤ ‖(a.1 : ℂ) * p.1‖ + ‖(a.2.1 : ℂ) * p.2.1‖ + ‖(a.2.2 : ℂ) * p.2.2‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))) (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _))

private def splitSigned (r : ℝ) (s : Bool) : ℂ :=
  ((if s then r else -r : ℝ) : ℂ)

private theorem norm_splitSigned {r : ℝ} (hr : 0 ≤ r) (s : Bool) :
    ‖splitSigned r s‖ = r := by
  cases s <;> simp [splitSigned, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

private theorem re_mul_splitSigned (a r : ℝ) :
    ((a : ℂ) * splitSigned r (decide (0 ≤ a))).re = r * |a| := by
  by_cases ha : 0 ≤ a
  · simp [splitSigned, ha, Complex.mul_re, abs_of_nonneg, mul_comm]
  · simp [splitSigned, ha, Complex.mul_re, abs_of_neg (lt_of_not_ge ha), mul_comm]

/-- Integrability on a closed parameter ball implies analyticity of the normalized mean
on its interior. -/
theorem single_split_analytic_mean {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (a : Ω → ℝ × ℝ × ℝ) (ha : Measurable a) (q : SingleParameters → ℂ)
    (hq : AnalyticOnNhd ℂ q univ) {r : ℝ≥0} (hr : 0 < r)
    (hi : ∀ p ∈ Metric.closedBall 0 (r : ℝ), Integrable
      (fun w => Complex.exp ((a w).1 * p.1 + (a w).2.1 * p.2.1 + (a w).2.2 * p.2.2 + q p)) ν) :
    AnalyticOnNhd ℂ (fun p => ∫ w,
      Complex.exp ((a w).1 * p.1 + (a w).2.1 * p.2.1 + (a w).2.2 * p.2.2 + q p) ∂ν)
      (Metric.ball 0 (r : ℝ)) := by
  let X := splitLinear ∘ a
  have hcont : Continuous splitLinear := by
    unfold splitLinear
    fun_prop
  have hX : AEStronglyMeasurable X ν := hcont.comp_aestronglyMeasurable ha.aestronglyMeasurable
  let corner (s : Bool × Bool × Bool) : SingleParameters :=
    (splitSigned r s.1, splitSigned r s.2.1, splitSigned r s.2.2)
  have hc (s : Bool × Bool × Bool) : corner s ∈ Metric.closedBall 0 (r : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    simp only [corner, norm_splitSigned r.coe_nonneg, max_self, le_refl]
  have hi' (s : Bool × Bool × Bool) :
      Integrable (fun w => Complex.exp (X w (corner s))) ν := by
    refine ((hi _ (hc s)).const_mul (Complex.exp (-q (corner s)))).congr ?_
    filter_upwards with w
    simp only [X, Function.comp_apply, splitLinear_apply, ← Complex.exp_add]
    congr 1
    ring
  have hExp : Integrable (fun w => Real.exp ((r : ℝ) * ‖X w‖)) ν := by
    apply (integrable_finsetSum Finset.univ fun s _ => (hi' s).norm).mono'
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm)
        |>.comp_aestronglyMeasurable hX)
    filter_upwards with w
    let s : Bool × Bool × Bool :=
      (decide (0 ≤ (a w).1), decide (0 ≤ (a w).2.1), decide (0 ≤ (a w).2.2))
    have he : (X w (corner s)).re = (r : ℝ) * (|(a w).1| + |(a w).2.1| + |(a w).2.2|) := by
      simp only [X, Function.comp_apply, splitLinear_apply, corner, s, Complex.add_re,
        re_mul_splitSigned, mul_add]
    change ‖Real.exp ((r : ℝ) * ‖X w‖)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp ((X w (corner s)).re) := by
        rw [he]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (splitLinear_norm_le _) r.coe_nonneg)
      _ = ‖Complex.exp (X w (corner s))‖ := (Complex.norm_exp _).symm
      _ ≤ _ := Finset.single_le_sum (f := fun b => ‖Complex.exp (X w (corner b))‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
  have hA := single_analyticOnNhd_integral_exp_linear hr hX hExp
  rw [Metric.eball_coe] at hA
  intro p hp
  refine ((hA p hp).mul ((hq p (mem_univ p)).cexp)).congr
    (Eventually.of_forall fun z => ?_)
  change (∫ w, Complex.exp (X w z) ∂ν) * Complex.exp (q z) = _
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with w
  simp only [X, Function.comp_apply, splitLinear_apply, Complex.exp_add]

/-- Fixed Fréchet derivatives converge at the origin under locally uniform convergence
on an open ball of analytic functions. -/
theorem single_split_tendsto_derivative {r : ℝ} (hr : 0 < r)
    {F : ℕ → SingleParameters → ℂ} {G : SingleParameters → ℂ}
    (hF : ∀ᶠ R in atTop, AnalyticOnNhd ℂ (F R) (Metric.ball 0 r))
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 r))
    (hlim : TendstoLocallyUniformlyOn F G atTop (Metric.ball 0 r))
    (n : ℕ) (v : Fin n → SingleParameters) :
    Tendsto (fun R => iteratedFDeriv ℂ n (F R) 0 v) atTop
      (𝓝 (iteratedFDeriv ℂ n G 0 v)) := by
  let d : ℝ := r / (2 * (n + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hsub : Metric.closedBall (0 : SingleParameters) ((n : ℝ) * d) ⊆ Metric.ball 0 r := by
    apply Metric.closedBall_subset_ball
    dsimp [d]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith only [hr, mul_nonneg (show 0 ≤ (n : ℝ) by positivity) hr.le]
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : SingleParameters) ((n : ℝ) * d))).mp (hlim.mono hsub)
  have hder : Tendsto (fun R => iteratedFDeriv ℂ n (F R) 0) atTop
      (𝓝 (iteratedFDeriv ℂ n G 0)) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    let b := η / 2 * d ^ n
    have hb : 0 < b := by dsimp [b]; positivity
    filter_upwards [hF, Metric.tendstoUniformlyOn_iff.mp hu b hb] with R hR hclose
    have h := single_norm_iteratedFDeriv_le_of_closedBall n Metric.isOpen_ball (hR.sub hG)
      hd hb.le hsub (fun w hw => by
        rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
        exact (hclose w hw).le)
    have h0 := Metric.mem_ball_self (x := (0 : SingleParameters)) hr
    rw [dist_eq_norm, ← iteratedFDeriv_sub_apply (hR 0 h0).contDiffAt (hG 0 h0).contDiffAt]
    refine h.trans_lt ?_
    rw [show b / d ^ n = η / 2 from mul_div_cancel_right₀ _ (pow_ne_zero _ hd.ne')]
    linarith only [hη]
  exact ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => SingleParameters) ℂ v).continuous.tendsto _).comp hder

end FPPFluctuations.Landscape.Single

end
