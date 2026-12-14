module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Single.Reference.Integrands
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import FPPFluctuations.Landscape.Main.Single.Analytic.Limit
import FPPFluctuations.Landscape.Main.Single.HalfPlanes.Compare
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Module.Equiv

/-! Local Taylor expansions and the holomorphic limit on the positive half-planes (ls:382). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem analytic_halfPlane_weighted_linear {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure Ω} {X : Ω → E →L[ℂ] ℂ}
    {R : ℝ≥0} (hR : 0 < R) (hX : AEStronglyMeasurable X μ)
    {g : Ω → ℂ} (hg : AEStronglyMeasurable g μ)
    (hExp : Integrable (fun ω => ‖g ω‖ * Real.exp ((R : ℝ) * ‖X ω‖)) μ) :
    AnalyticOnNhd ℂ (fun z => ∫ ω, g ω * Complex.exp (X ω z) ∂μ) (Metric.eball 0 R) := by
  let terms (m : ℕ) (ω : Ω) : E [×m]→L[ℂ] ℂ :=
    (g ω / (m.factorial : ℂ)) •
      (ContinuousMultilinearMap.mkPiAlgebraFin ℂ m ℂ).compContinuousLinearMap fun _ => X ω
  let bound (ω : Ω) := ‖g ω‖ * Real.exp ((R : ℝ) * ‖X ω‖)
  let p : FormalMultilinearSeries ℂ E ℂ := fun m => ∫ ω, terms m ω ∂μ
  have ht_norm (m : ℕ) (ω : Ω) : ‖terms m ω‖ * (R : ℝ) ^ m ≤ bound ω := by
    have hc := (ContinuousMultilinearMap.mkPiAlgebraFin ℂ m ℂ).norm_compContinuousLinearMap_le
      (fun _ => X ω)
    simp only [ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at hc
    calc
      ‖terms m ω‖ * (R : ℝ) ^ m ≤
          (‖g ω‖ / m.factorial) * ‖X ω‖ ^ m * (R : ℝ) ^ m := by
        simp only [terms, norm_smul, norm_div, Complex.norm_natCast]
        gcongr
      _ = ‖g ω‖ * (((R : ℝ) * ‖X ω‖) ^ m / m.factorial) := by rw [mul_pow]; ring
      _ ≤ bound ω := mul_le_mul_of_nonneg_left
        (Real.pow_div_factorial_le_exp _ (by positivity) _) (norm_nonneg _)
  have ht_meas (m : ℕ) : AEStronglyMeasurable (terms m) μ := by
    simp only [terms, div_eq_mul_inv]
    apply (hg.mul_const _).smul
    apply Continuous.comp_aestronglyMeasurable (g := fun a : E →L[ℂ] ℂ =>
      (ContinuousMultilinearMap.mkPiAlgebraFin ℂ m ℂ).compContinuousLinearMapLRight
        (fun _ => a)) _ hX
    exact ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ m ℂ).compContinuousLinearMapLRight
      (E := fun _ => E)).cont.comp (continuous_pi fun _ => continuous_id)
  have hrpow (m : ℕ) : 0 < (R : ℝ) ^ m := pow_pos (NNReal.coe_pos.mpr hR) _
  have ht_bound (m : ℕ) (ω : Ω) : ‖terms m ω‖ ≤ bound ω / (R : ℝ) ^ m :=
    (le_div_iff₀ (hrpow m)).2 (ht_norm m ω)
  have ht_int (m : ℕ) : Integrable (terms m) μ :=
    (hExp.div_const _).mono' (ht_meas m) (Eventually.of_forall (ht_bound m))
  have hrad : (R : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound (∫ ω, bound ω ∂μ)
    intro m
    apply (le_div_iff₀ (hrpow m)).1
    rw [← integral_div]
    exact norm_integral_le_of_norm_le (hExp.div_const _) (Eventually.of_forall (ht_bound m))
  suffices hs : HasFPowerSeriesOnBall (fun z => ∫ ω, g ω * Complex.exp (X ω z) ∂μ) p 0 R from
    hs.analyticOnNhd
  refine ⟨hrad, ENNReal.coe_pos.mpr hR, ?_⟩
  intro z hz
  have hzn : ‖z‖ ≤ (R : ℝ) := by
    have hnn : ‖z‖₊ < R := by
      simpa only [Metric.mem_eball, edist_zero_right, enorm_lt_coe] using hz
    exact (NNReal.coe_lt_coe.mpr hnn).le
  have hann (m : ℕ) (ω : Ω) :
      terms m ω (fun _ => z) = g ω * ((X ω z) ^ m / m.factorial) := by
    simp only [terms, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply]
    rw [List.ofFn_const, List.prod_replicate, smul_eq_mul]
    ring
  have hev (m : ℕ) : Integrable (fun ω => terms m ω (fun _ => z)) μ :=
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => E) ℂ (fun _ => z)).integrable_comp
      (ht_int m)
  have hsum_meas (k : ℕ) :
      AEStronglyMeasurable (fun ω => ∑ m ∈ Finset.range k, terms m ω (fun _ => z)) μ :=
    (integrable_finsetSum (Finset.range k) (fun m _ => hev m)).1
  have hsum_bound (k : ℕ) (ω : Ω) :
      ‖∑ m ∈ Finset.range k, terms m ω (fun _ => z)‖ ≤ bound ω := by
    calc
      _ ≤ ∑ m ∈ Finset.range k, ‖terms m ω (fun _ => z)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range k, ‖g ω‖ * (((R : ℝ) * ‖X ω‖) ^ m / m.factorial) := by
        apply Finset.sum_le_sum
        intro m _
        rw [hann, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
        gcongr
        exact ((X ω).le_opNorm z).trans (by rw [mul_comm (R : ℝ)]; gcongr)
      _ ≤ bound ω := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (norm_nonneg _)
  have hsum_lim (ω : Ω) :
      Tendsto (fun k => ∑ m ∈ Finset.range k, terms m ω (fun _ => z)) atTop
        (𝓝 (g ω * Complex.exp (X ω z))) := by
    simp only [hann, ← Finset.mul_sum, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (X ω z)).tendsto_sum_nat.const_mul _
  have hIntegral := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall hsum_meas)
    (Eventually.of_forall fun k => Eventually.of_forall (hsum_bound k))
    hExp (Eventually.of_forall hsum_lim)
  have hident (k : ℕ) :
      (∫ ω, ∑ m ∈ Finset.range k, terms m ω (fun _ => z) ∂μ) =
        ∑ m ∈ Finset.range k, p m (fun _ => z) := by
    rw [integral_finsetSum _ (fun m _ => hev m)]
    exact Finset.sum_congr rfl fun m _ => (ContinuousMultilinearMap.integral_apply
      (ht_int m) (fun _ => z)).symm
  have hSeries := p.summable (x := z) (Metric.mem_eball.mpr
    ((Metric.mem_eball.mp hz).trans_le hrad))
  have hval : (∑' m, p m (fun _ => z)) = ∫ ω, g ω * Complex.exp (X ω z) ∂μ :=
    tendsto_nhds_unique hSeries.hasSum.tendsto_sum_nat
      (by simpa only [hident] using hIntegral)
  rw [zero_add, ← hval]
  exact hSeries.hasSum

private noncomputable def halfPlaneLinear (x y : ℝ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  (x : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (y : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ

private theorem halfPlaneLinear_apply (x y : ℝ) (p : ℂ × ℂ) :
    halfPlaneLinear x y p = (x : ℂ) * p.1 + (y : ℂ) * p.2 := by
  simp [halfPlaneLinear, smul_eq_mul]

private theorem norm_halfPlaneLinear_le (x y : ℝ) :
    ‖halfPlaneLinear x y‖ ≤ |x| + |y| := by
  unfold halfPlaneLinear
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
    (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ..))

private theorem analytic_singleHalfPlaneMean (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) (R : ℕ) :
    AnalyticOnNhd ℂ (singleHalfPlaneMean μ W t ht f R) singlePositiveHalfPlanes := by
  classical
  intro p hp
  let ν := singleProductLaw μ W
  let u (w : BrownianField) := (singleForwardMaximum t ht f univ w).toReal
  let x (w : BrownianField) := w.2 (-(R : ℝ)) + u w
  let y (w : BrownianField) := w.2 R + u w
  let X (w : BrownianField) := halfPlaneLinear (x w) (y w)
  let g (w : BrownianField) := Complex.exp (X w p)
  let Q (z : ℂ × ℂ) := (R : ℂ) * (z.1 ^ 2 + z.2 ^ 2)
  have he (z : ℂ × ℂ) (w : BrownianField) :
      singleHalfPlaneIntegrand t ht f R univ z w = Complex.exp (X w z - Q z) := by
    simp only [singleHalfPlaneIntegrand, singleDiagonalIntegrand, singleEndpointExponent,
      Complex.ofReal_zero, mul_zero, add_zero, X, Q, halfPlaneLinear_apply, x, y, u,
      Complex.ofReal_add]
    congr 1
    push_cast
    ring
  have hX : AEStronglyMeasurable X ν := by
    have hu := measurable_ereal_toReal.comp (measurable_singleForwardMaximum_on t ht f univ)
    have hx : Measurable x := ((ContinuousMap.measurable_eval _).comp measurable_snd).add hu
    have hy : Measurable y := ((ContinuousMap.measurable_eval _).comp measurable_snd).add hu
    unfold X halfPlaneLinear
    exact (((Complex.continuous_ofReal.measurable.comp hx).smul_const _).add
      ((Complex.continuous_ofReal.measurable.comp hy).smul_const _)).aestronglyMeasurable
  have hg : AEStronglyMeasurable g ν :=
    Complex.continuous_exp.comp_aestronglyMeasurable
      ((ContinuousLinearMap.apply ℂ ℂ p).cont.comp_aestronglyMeasurable hX)
  let ρ : ℝ≥0 := ⟨min p.1.re p.2.re / 2, (half_pos (lt_min hp.1 hp.2)).le⟩
  have hρ : 0 < ρ := half_pos (lt_min hp.1 hp.2)
  let s (i : Bool) : ℝ := if i then ρ else -(ρ : ℝ)
  let z (i : Bool × Bool) : ℂ × ℂ := (p.1 + s i.1, p.2 + s i.2)
  have hsz (i : Bool) : -(ρ : ℝ) ≤ s i := by
    cases i <;> simp [s]
  have hzp (i : Bool × Bool) : z i ∈ singlePositiveHalfPlanes := by
    change 0 < (p.1 + s i.1).re ∧ 0 < (p.2 + s i.2).re
    simp only [Complex.add_re, Complex.ofReal_re]
    have hρ₁ : (ρ : ℝ) ≤ p.1.re / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hρ₂ : (ρ : ℝ) ≤ p.2.re / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith only [hρ₁, hsz i.1, hp.1], by linarith only [hρ₂, hsz i.2, hp.2]⟩
  have hI (i : Bool × Bool) : Integrable (fun w => Complex.exp (X w (z i))) ν := by
    have hi := integrable_singleHalfPlaneIntegrand μ hμ W hW t ht f
      (Nat.cast_nonneg R) univ_nonempty (hzp i)
    apply (hi.const_mul (Complex.exp (Q (z i)))).congr
    filter_upwards with w
    rw [he, ← Complex.exp_add]
    congr 1
    ring
  have hExp : Integrable (fun w => ‖g w‖ * Real.exp ((ρ : ℝ) * ‖X w‖)) ν := by
    have hm := Real.continuous_exp.comp_aestronglyMeasurable (hX.norm.const_mul (ρ : ℝ))
    apply (integrable_finsetSum (Finset.univ : Finset (Bool × Bool))
      (fun i _ => (hI i).norm)).mono' (hg.norm.mul hm) ?_
    filter_upwards with w
    let i : Bool × Bool := (decide (0 ≤ x w), decide (0 ≤ y w))
    have hsign (v : ℝ) : s (decide (0 ≤ v)) * v = (ρ : ℝ) * |v| := by
      by_cases hv : 0 ≤ v
      · simp [s, hv, abs_of_nonneg hv]
      · simp [s, hv, abs_of_neg (lt_of_not_ge hv)]
    have hi : (X w (z i)).re = (X w p).re + (ρ : ℝ) * (|x w| + |y w|) := by
      have h₁ := hsign (x w)
      have h₂ := hsign (y w)
      simp only [X, halfPlaneLinear_apply, z, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, i]
      nlinarith only [h₁, h₂]
    simp only [Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
    calc
      _ ≤ ‖Complex.exp (X w (z i))‖ := by
        dsimp only [g]
        rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, hi]
        exact Real.exp_le_exp.mpr (add_le_add_right
          (mul_le_mul_of_nonneg_left (norm_halfPlaneLinear_le _ _) ρ.property) _)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ‖Complex.exp (X w (z i))‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ _)
  let H (z : ℂ × ℂ) := ∫ w, g w * Complex.exp (X w z) ∂ν
  have hH : AnalyticAt ℂ H 0 :=
    analytic_halfPlane_weighted_linear hρ hX hg hExp 0 (Metric.mem_eball_self (by positivity))
  have hshift : AnalyticAt ℂ (fun z : ℂ × ℂ => z - p) p := analyticAt_id.sub analyticAt_const
  have hHQ : AnalyticAt ℂ (fun z => H (z - p)) p := hH.comp_of_eq hshift (sub_self p)
  have hQ : AnalyticAt ℂ Q p := by
    exact analyticAt_const.mul
      ((((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p).pow 2).add
        (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p).pow 2))
  refine (hQ.neg.cexp.mul hHQ).congr (Eventually.of_forall fun z => ?_)
  change Complex.exp (-Q z) * H (z - p) = singleHalfPlaneMean μ W t ht f R z
  unfold H singleHalfPlaneMean
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  dsimp only [g]
  rw [he, ← Complex.exp_add, ← Complex.exp_add, map_sub]
  congr 1
  ring


private theorem isOpen_singlePositiveHalfPlanes : IsOpen singlePositiveHalfPlanes := by
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))

private theorem exists_singleHalfPlaneMean_limit (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W) (t : ℝ) (ht : 0 < t)
    (f : FiniteWedge) :
    ∃ F, TendstoLocallyUniformlyOn (singleHalfPlaneMean μ W t ht f) F atTop
      singlePositiveHalfPlanes := by
  classical
  let G := singleHalfPlaneMean μ W t ht f
  let q := Real.exp (-1)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hq₀ : 0 ≤ q := Real.exp_nonneg _
  have hs (M : ℝ) : Summable (fun n : ℕ => M * q ^ n) :=
    (summable_geometric_of_lt_one hq₀ hq).mul_left M
  have he (n : ℕ) : Real.exp (-(n : ℝ)) = q ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hpt (p : ℂ × ℂ) : ∃! v, if p ∈ singlePositiveHalfPlanes then
      Tendsto (fun n => G n p) atTop (𝓝 v) else v = 0 := by
    by_cases hp : p ∈ singlePositiveHalfPlanes
    · let b := ‖p.1‖ + ‖p.2‖ + 1
      have hb : 0 < b := by unfold b; positivity
      obtain ⟨N, M, hM, hstep⟩ := singleHalfPlaneMean_dist_succ_le μ hμ W hW t ht f hb
      have hB (n : ℕ) : dist (G (n + N) p) (G (n + 1 + N) p) ≤ M * q ^ n := by
        have h := hstep (n + N) (Nat.le_add_left _ _) p hp
          (by dsimp [b]; linarith only [norm_nonneg p.2])
          (by dsimp [b]; linarith only [norm_nonneg p.1])
        rw [show n + 1 + N = n + N + 1 by omega, he] at *
        exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq₀ hq.le
          (Nat.le_add_right _ _)) hM.le)
      obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_dist_le_of_summable _ hB (hs M))
      have hv' : Tendsto (fun n => G n p) atTop (𝓝 v) := (tendsto_add_atTop_iff_nat N).mp hv
      simpa only [ite_eq_left hp] using
        (show ∃! v, Tendsto (fun n => G n p) atTop (𝓝 v) from
          ⟨v, hv', fun _ hw => tendsto_nhds_unique hw hv'⟩)
    · simp only [ite_eq_right hp]
      exact ⟨0, rfl, fun _ hv => hv⟩
  let F (p : ℂ × ℂ) := Classical.choose (hpt p).exists
  have hF (p : ℂ × ℂ) (hp : p ∈ singlePositiveHalfPlanes) :
      Tendsto (fun n => G n p) atTop (𝓝 (F p)) := by
    simpa only [F, ite_eq_left hp] using Classical.choose_spec (hpt p).exists
  refine ⟨F, (tendstoLocallyUniformlyOn_iff_forall_isCompact
    isOpen_singlePositiveHalfPlanes).mpr ?_⟩
  intro K hK hc
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (continuous_id.continuousOn :
    ContinuousOn (id : ℂ × ℂ → ℂ × ℂ) K)
  let b := max 1 B
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨N, M, _, hstep⟩ := singleHalfPlaneMean_dist_succ_le μ hμ W hW t ht f hb
  have htail : Tendsto (fun n : ℕ => (M * q ^ n) * (1 - q)⁻¹) atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).const_mul M
    simpa only [mul_zero, zero_mul] using hh.mul_const (1 - q)⁻¹
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop N, htail.eventually (gt_mem_nhds hε)] with n hn hsmall p hp
  have hy₁ := (norm_fst_le p).trans ((hB p hp).trans (le_max_right 1 B))
  have hy₂ := (norm_snd_le p).trans ((hB p hp).trans (le_max_right 1 B))
  have hd (m : ℕ) : dist (G (m + n) p) (G (m + 1 + n) p) ≤ (M * q ^ n) * q ^ m := by
    simpa only [Nat.add_right_comm m 1 n, he, pow_add, mul_assoc, mul_comm (q ^ m)] using
      hstep (m + n) (hn.trans (Nat.le_add_left _ _)) p (hK hp) hy₁ hy₂
  have hlim := (tendsto_add_atTop_iff_nat n).mpr (hF p (hK hp))
  have hdist := dist_le_tsum_of_dist_le_of_tendsto₀ _ hd
    ((summable_geometric_of_lt_one hq₀ hq).mul_left (M * q ^ n)) hlim
  rw [zero_add, tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq] at hdist
  rw [dist_comm]
  exact hdist.trans_lt hsmall

/-- The unlogged diagonal expectations have a holomorphic, locally uniform limit (ls:382). -/
theorem exists_single_holomorphic_diagonal_limit (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) :
    let S := {p : ℂ × ℂ | 0 < p.1.re ∧ 0 < p.2.re}
    ∃ F : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F S ∧
      (∀ R : ℕ, ∀ p ∈ S, Integrable (fun w =>
        singleDiagonalIntegrand R (w.2 (-(R : ℝ))) (w.2 R)
          (singleForwardMaximum t ht f univ w).toReal p) (singleProductLaw μ W)) ∧
      TendstoLocallyUniformlyOn
        (fun (R : ℕ) p => ∫ w, singleDiagonalIntegrand R (w.2 (-(R : ℝ))) (w.2 R)
          (singleForwardMaximum t ht f univ w).toReal p ∂singleProductLaw μ W)
        F atTop S := by
  obtain ⟨F, hF⟩ := exists_singleHalfPlaneMean_limit μ hμ W hW t ht f
  refine ⟨F, ?_, fun R p hp => integrable_singleHalfPlaneIntegrand μ hμ.2.2.2.1
    W hW t ht f (Nat.cast_nonneg R) univ_nonempty hp, hF⟩
  let e := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  let S := e ⁻¹' singlePositiveHalfPlanes
  have hS : IsOpen S := isOpen_singlePositiveHalfPlanes.preimage e.continuous
  have hF' : TendstoLocallyUniformlyOn (fun R z => singleHalfPlaneMean μ W t ht f R (e z))
      (F ∘ e) atTop S := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hS).mpr ?_
    intro K hK hcompact
    have himage : e '' K ⊆ singlePositiveHalfPlanes := image_subset_iff.mpr hK
    have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact
      isOpen_singlePositiveHalfPlanes).mp hF _ himage (hcompact.image e.continuous)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn z hz
    exact hn (e z) (mem_image_of_mem e hz)
  have hG' : ∀ᶠ R in atTop, AnalyticOnNhd ℂ
      (fun z => singleHalfPlaneMean μ W t ht f R (e z)) S :=
    Eventually.of_forall fun R z hz =>
      ((analytic_singleHalfPlaneMean μ hμ.2.2.2.1 W hW t ht f R) (e z) hz).comp
        (e.toContinuousLinearMap.analyticAt z)
  have h := (single_analyticOnNhd_tendsto_locallyUniformly hS hG' hF').1
  intro p hp
  have hz : e.symm p ∈ S := by
    change e (e.symm p) ∈ singlePositiveHalfPlanes
    rw [e.apply_symm_apply]
    exact hp
  exact ((h (e.symm p) hz).comp (e.symm.toContinuousLinearMap.analyticAt p)).congr
    (Eventually.of_forall fun z => congrArg F (e.apply_symm_apply z))


end FPPFluctuations.Landscape.Single

end
