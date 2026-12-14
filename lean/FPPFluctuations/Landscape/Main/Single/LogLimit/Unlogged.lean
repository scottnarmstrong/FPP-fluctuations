module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import FPPFluctuations.Landscape.Main.Single.Analytic.Limit
import FPPFluctuations.Landscape.Main.Single.Stabilize.Bound
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Uniform convergence and analyticity of the unlogged generating expectations (ls:323). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private noncomputable def logLimitCoordinates : (Fin 3 → ℂ) ≃L[ℂ] SingleParameters :=
  ((LinearEquiv.piCongrLeft ℂ (fun _ : Option (Fin 2) => ℂ) (finSuccEquiv 2)).trans
    (LinearEquiv.piOptionEquivProd (R := ℂ) (M := fun _ : Option (Fin 2) => ℂ))).toContinuousLinearEquiv.trans
      ((ContinuousLinearEquiv.refl ℂ ℂ).prodCongr (ContinuousLinearEquiv.finTwoArrow ℂ ℂ))

private theorem logLimitCoordinates_apply (z : Fin 3 → ℂ) :
    logLimitCoordinates z = (z 0, z 1, z 2) := rfl

private theorem logLimitCoordinates_norm (z : Fin 3 → ℂ) : ‖logLimitCoordinates z‖ = ‖z‖ := by
  rw [logLimitCoordinates_apply, Prod.norm_def, Prod.norm_def]
  apply le_antisymm
  · exact max_le (norm_le_pi_norm z 0) (max_le (norm_le_pi_norm z 1) (norm_le_pi_norm z 2))
  · rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))]
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

private noncomputable def logLimitLinear (a : Fin 3 → ℝ) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  ∑ i, (a i : ℂ) • ContinuousLinearMap.proj i

private theorem logLimitLinear_apply (a : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    logLimitLinear a z = ∑ i, (a i : ℂ) * z i := by
  simp only [logLimitLinear, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

private theorem logLimitLinear_norm_le (a : Fin 3 → ℝ) :
    ‖logLimitLinear a‖ ≤ ∑ i, |a i| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg (a i))
  intro z
  rw [logLimitLinear_apply, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (abs_nonneg _))

private def logLimitCorner (r : ℝ) (s : Fin 3 → Bool) (i : Fin 3) : ℂ :=
  ((if s i then r else -r : ℝ) : ℂ)

private theorem logLimitCorner_norm_le {r : ℝ} (hr : 0 ≤ r) (s : Fin 3 → Bool) :
    ‖logLimitCorner r s‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  simp only [logLimitCorner, Complex.norm_real, Real.norm_eq_abs]
  split <;> simp [abs_of_nonneg hr]

private theorem logLimitLinear_exp_integrable {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {a : Ω → Fin 3 → ℝ} (ha : ∀ i, Measurable fun w => a w i)
    {r : ℝ} (hr : 0 ≤ r)
    (hcorner : ∀ s, Integrable (fun w => Complex.exp (logLimitLinear (a w) (logLimitCorner r s))) ν) :
    Integrable (fun w => Real.exp (r * ‖logLimitLinear (a w)‖)) ν := by
  have hL : Continuous (logLimitLinear : (Fin 3 → ℝ) → _) := by
    unfold logLimitLinear
    fun_prop
  have hm := (hL.measurable.comp (Measurable.of_eval ha)).norm.const_mul r
  apply (integrable_finsetSum Finset.univ fun s _ => (hcorner s).norm).mono'
    (Real.continuous_exp.measurable.comp hm).aestronglyMeasurable
  filter_upwards with w
  let s : Fin 3 → Bool := fun i => decide (0 ≤ a w i)
  have he : (logLimitLinear (a w) (logLimitCorner r s)).re = r * ∑ i, |a w i| := by
    rw [logLimitLinear_apply, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ a w i
    · simp [logLimitCorner, s, hi, abs_of_nonneg, mul_comm]
    · simp [logLimitCorner, s, hi, abs_of_neg (lt_of_not_ge hi), mul_comm]
  change ‖Real.exp (r * ‖logLimitLinear (a w)‖)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (r * ∑ i, |a w i|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (logLimitLinear_norm_le _) hr)
    _ = ‖Complex.exp (logLimitLinear (a w) (logLimitCorner r s))‖ := by
      rw [Complex.norm_exp, he]
    _ ≤ ∑ s, ‖Complex.exp (logLimitLinear (a w) (logLimitCorner r s))‖ :=
      Finset.single_le_sum
        (f := fun v => ‖Complex.exp (logLimitLinear (a w) (logLimitCorner r v))‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ s)

/-- The unlogged mean at a fixed integer radius. -/
noncomputable def singleGeneratingMean (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) (Y : BrownianField → C(ℝ, ℝ)) (R : ℕ)
    (p : SingleParameters) : ℂ :=
  ∫ w, singleGeneratingIntegrand t ht f Y R p w ∂singleProductLaw μ W

private theorem analytic_singleGeneratingMean
    (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ)) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) (Y : BrownianField → C(ℝ, ℝ)) (hY : Measurable Y) (R : ℕ)
    {r : ℝ≥0} (hr : 0 < r)
    (hi : ∀ p ∈ Metric.closedBall 0 (r : ℝ),
      Integrable (singleGeneratingIntegrand t ht f Y R p) (singleProductLaw μ W)) :
    AnalyticOnNhd ℂ (singleGeneratingMean μ W t ht f Y R) (Metric.ball 0 (r : ℝ)) := by
  let ν := singleProductLaw μ W
  let e := logLimitCoordinates
  let d (w : BrownianField) := (heightChange t ht univ 0 0 w).toReal
  let a (w : BrownianField) : Fin 3 → ℝ :=
    ![w.2 (-(R : ℝ)) + d w, w.2 R + d w, centeredWedgeMaximum f (Y w)]
  let X (w : BrownianField) := logLimitLinear (a w)
  let q (z : Fin 3 → ℂ) := (R : ℂ) * (z 0 ^ 2 + z 1 ^ 2)
  have he (z : Fin 3 → ℂ) (w : BrownianField) :
      singleGeneratingIntegrand t ht f Y R (e z) w =
        Complex.exp (-q z) * Complex.exp (X w z) := by
    rw [singleGeneratingIntegrand, logLimitCoordinates_apply, ← Complex.exp_add]
    congr 1
    simp [singleEndpointExponent, X, logLimitLinear_apply, Fin.sum_univ_three, a, d, q]
    ring
  have ha (i : Fin 3) : Measurable (fun w => a w i) := by
    have hd : Measurable d := (measurable_heightChange t ht univ 0 0).ereal_toReal
    have hw (x : ℝ) : Measurable (fun w : BrownianField => w.2 x) :=
      (ContinuousMap.measurable_eval x).comp measurable_snd
    fin_cases i
    · exact (hw _).add hd
    · exact (hw _).add hd
    · exact (measurable_single_stabilize_maximum f).comp hY
  have hL : Continuous (logLimitLinear : (Fin 3 → ℝ) → _) := by
    unfold logLimitLinear
    fun_prop
  have hX : AEStronglyMeasurable X ν := hL.comp_aestronglyMeasurable
    (Measurable.of_eval ha).aestronglyMeasurable
  have hExp : Integrable (fun w => Real.exp ((r : ℝ) * ‖X w‖)) ν := by
    apply logLimitLinear_exp_integrable ha r.coe_nonneg
    intro s
    let z := logLimitCorner r s
    have hz : e z ∈ Metric.closedBall 0 (r : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right, logLimitCoordinates_norm]
      exact logLimitCorner_norm_le r.coe_nonneg s
    refine ((hi (e z) hz).const_mul (Complex.exp (q z))).congr ?_
    filter_upwards with w
    change Complex.exp (q z) * singleGeneratingIntegrand t ht f Y R (e z) w =
      Complex.exp (X w z)
    rw [he, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hA := single_analyticOnNhd_integral_exp_linear hr hX hExp
  rw [Metric.eball_coe] at hA
  have hF (z : Fin 3 → ℂ) (hz : z ∈ Metric.ball 0 (r : ℝ)) :
      AnalyticAt ℂ (singleGeneratingMean μ W t ht f Y R ∘ e) z := by
    have hq : AnalyticAt ℂ q z := by
      exact analyticAt_const.mul
        ((((ContinuousLinearMap.proj (R := ℂ) 0).analyticAt z).pow 2).add
          (((ContinuousLinearMap.proj (R := ℂ) 1).analyticAt z).pow 2))
    refine (hq.neg.cexp.mul (hA z hz)).congr (Eventually.of_forall fun u => ?_)
    change Complex.exp (-q u) * (∫ w, Complex.exp (X w u) ∂ν) =
      singleGeneratingMean μ W t ht f Y R (e u)
    simp only [singleGeneratingMean, he, integral_const_mul, ν]
  intro p hp
  have hz : e.symm p ∈ Metric.ball 0 (r : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right] at hp ⊢
    rw [← logLimitCoordinates_norm, show logLimitCoordinates (e.symm p) = p from e.apply_symm_apply p]
    exact hp
  exact ((hF _ hz).comp (e.symm.toContinuousLinearMap.analyticAt p)).congr
    (Eventually.of_forall fun u => congrArg (singleGeneratingMean μ W t ht f Y R) (e.apply_symm_apply u))

private theorem exists_uniform_limit_of_logLimit_steps {P : Type*}
    (F : ℕ → P → ℂ) (S : Set P) (N : ℕ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hstep : ∀ n ≥ N, ∀ p ∈ S, dist (F n p) (F (n + 1) p) ≤ C * Real.exp (-c * (n : ℝ) ^ 2)) :
    ∃ G, TendstoUniformlyOn F G atTop S := by
  let q := Real.exp (-c)
  have hq₀ : 0 ≤ q := Real.exp_nonneg _
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  let H (n : ℕ) (p : P) := F (n + N) p
  have hb (p : P) (hp : p ∈ S) (n : ℕ) : dist (H n p) (H (n + 1) p) ≤ C * q ^ n := by
    have hn : n ≤ (n + N) ^ 2 := by
      calc
        n ≤ n + N := Nat.le_add_right _ _
        _ ≤ (n + N) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    have hn' : (n : ℝ) ≤ ((n + N : ℕ) : ℝ) ^ 2 := by exact_mod_cast hn
    dsimp only [H]
    rw [Nat.add_right_comm n 1 N]
    refine (hstep (n + N) (Nat.le_add_left _ _) p hp).trans ?_
    rw [show q ^ n = Real.exp ((n : ℝ) * -c) from (Real.exp_nat_mul _ _).symm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hn', hc])) hC
  let G (p : P) := limUnder atTop (fun n => H n p)
  have hG (p : P) (hp : p ∈ S) : Tendsto (fun n => H n p) atTop (𝓝 (G p)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q C hq (hb p hp)))
  have ht : Tendsto (fun n : ℕ => C * q ^ n / (1 - q)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).const_mul C).div_const (1 - q)
  refine ⟨G, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop N,
    (tendsto_sub_atTop_nat N).eventually (ht.eventually (gt_mem_nhds hε))] with n hn hsmall p hp
  have hd := dist_le_of_le_geometric_of_tendsto q C hq (hb p hp) (hG p hp) (n - N)
  rw [dist_comm]
  simpa only [H, Nat.sub_add_cancel hn] using hd.trans_lt hsmall

private theorem analytic_singleGeneratingMean_limit {r : ℝ} {F : ℕ → SingleParameters → ℂ}
    {G : SingleParameters → ℂ} (hF : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (F n) (Metric.ball 0 r))
    (hG : TendstoUniformlyOn F G atTop (Metric.ball 0 r)) :
    AnalyticOnNhd ℂ G (Metric.ball 0 r) := by
  let e := logLimitCoordinates
  let S := e ⁻¹' Metric.ball 0 r
  have hS : IsOpen S := Metric.isOpen_ball.preimage e.continuous
  have hA : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (F n ∘ e) S :=
    hF.mono fun n hn z hz => (hn _ hz).comp (e.toContinuousLinearMap.analyticAt z)
  have h := (single_analyticOnNhd_tendsto_locallyUniformly hS hA
    (hG.comp e).tendstoLocallyUniformlyOn).1
  intro p hp
  have hz : e.symm p ∈ S := by
    change e (e.symm p) ∈ Metric.ball 0 r
    rwa [e.apply_symm_apply]
  exact ((h _ hz).comp (e.symm.toContinuousLinearMap.analyticAt p)).congr
    (Eventually.of_forall fun u => congrArg G (e.apply_symm_apply u))

/-- The stabilized means converge uniformly on a parameter ball to an analytic function. -/
theorem exists_single_generating_unlogged_limit (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) :
    ∃ Y : BrownianField → C(ℝ, ℝ), Measurable Y ∧
      (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ)) ∧
      (∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
        IsGLB (range fun z : ℝ => w.2 z - fieldAt w.1 0 t ht x z)
          (Y w x - (heightChange t ht univ 0 0 w).toReal)) ∧
      ∃ (ε : ℝ) (R₀ : ℕ) (G : SingleParameters → ℂ), 0 < ε ∧ wedgeRadius f < (R₀ : ℝ) ∧
        AnalyticOnNhd ℂ G (Metric.ball 0 ε) ∧
        (∀ R ≥ R₀, ∀ p ∈ Metric.ball 0 ε,
          Integrable (singleGeneratingIntegrand t ht f Y R p) (singleProductLaw μ W)) ∧
        TendstoUniformlyOn (singleGeneratingMean μ W t ht f Y) G atTop (Metric.ball 0 ε) := by
  obtain ⟨Y, hY, hlaw, hback, ε, c, C, N, hε, hc, hC, hN, hstep⟩ :=
    exists_single_generating_radius_bound μ hμ W hW t ht f
  let r : ℝ≥0 := ⟨ε / 2, by positivity⟩
  have hr : 0 < r := by change 0 < ε / 2; positivity
  have hsub : Metric.closedBall (0 : SingleParameters) (r : ℝ) ⊆ Metric.ball 0 ε :=
    Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith only [hε])
  obtain ⟨G, hG⟩ := exists_uniform_limit_of_logLimit_steps (singleGeneratingMean μ W t ht f Y)
    (Metric.ball 0 (r : ℝ)) N hC.le hc (fun n hn p hp => by
      have h := (hstep n hn p (hsub (Metric.ball_subset_closedBall hp))).2
      simpa only [singleGeneratingMean, dist_eq_norm, norm_sub_rev] using h)
  refine ⟨Y, hY, hlaw, hback, r, N, G, NNReal.coe_pos.mpr hr, hN, ?_, ?_, hG⟩
  · apply analytic_singleGeneratingMean_limit _ hG
    filter_upwards [eventually_ge_atTop N] with n hn
    exact analytic_singleGeneratingMean μ W t ht f Y hY n hr
      (fun p hp => (hstep n hn p (hsub hp)).1)
  · exact fun n hn p hp => (hstep n hn p (hsub (Metric.ball_subset_closedBall hp))).1

end FPPFluctuations.Landscape.Single

end
