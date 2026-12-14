module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import FPPFluctuations.Landscape.Main.Single.Analytic.Derivatives
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Notation

/-!
# Locally uniform holomorphic limits

On a closed polydisc the iterated derivatives converge coefficientwise in operator norm.
A geometric estimate gives a common summable bound on a smaller polydisc. Passing to
the limit in the Taylor expansions identifies the limit function, and symmetry of the
coefficient maps identifies each derivative including its factorial normalization.
An exponential moment permits the same expansions for integrals of complex exponentials.
-/

@[expose] public section

namespace FPPFluctuations.Landscape.Single

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

private theorem analyticAt_and_tendsto_iteratedFDeriv {n : ℕ} {S : Set (Fin n → ℂ)}
    (hS : IsOpen S) {F : ℕ → (Fin n → ℂ) → ℂ} {G : (Fin n → ℂ) → ℂ}
    (hF : ∀ᶠ k in atTop, AnalyticOnNhd ℂ (F k) S)
    (hlim : TendstoLocallyUniformlyOn F G atTop S) {z : Fin n → ℂ} (hz : z ∈ S) :
    AnalyticAt ℂ G z ∧ ∀ m : ℕ, ∀ v : Fin m → Fin n → ℂ,
      Tendsto (fun k => iteratedFDeriv ℂ m (F k) z v) atTop
        (𝓝 (iteratedFDeriv ℂ m G z v)) := by
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hS.mem_nhds hz)
  have hc : IsCompact (Metric.closedBall z R) := isCompact_closedBall _ _
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hS).mp hlim _ hball hc
  have hGc : ContinuousOn G S :=
    hlim.continuousOn (hF.mono fun _ h => h.continuousOn).frequently
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (hGc.mono hball)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z (Metric.mem_closedBall_self hR.le))
  have hbounded : ∀ᶠ k in atTop, ∀ x ∈ Metric.closedBall z R, ‖F k x‖ ≤ B + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with k hk x hx
    have hdist := hk x hx
    rw [dist_comm, dist_eq_norm] at hdist
    calc
      ‖F k x‖ ≤ ‖F k x - G x‖ + ‖G x‖ := norm_le_norm_sub_add _ _
      _ ≤ B + 1 := by linarith only [hdist, hB x hx]
  choose d hd using fun m =>
    cauchySeq_tendsto_of_complete (single_cauchySeq_iteratedFDeriv m hS hF hR hball hu)
  let p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ :=
    fun m => (m.factorial : ℂ)⁻¹ • d m
  have hp (m : ℕ) :
      Tendsto (fun k => singleTaylorCoeff (F k) z m) atTop (𝓝 (p m)) :=
    (hd m).const_smul _
  have he : 0 < Real.exp 1 := Real.exp_pos _
  let ρ : ℝ≥0 := ⟨R / Real.exp 1, (div_pos hR he).le⟩
  let r : ℝ≥0 := ρ / 2
  have hρ : 0 < ρ := div_pos hR he
  have hr : 0 < r := div_pos hρ (by norm_num)
  have hrρ : r ≤ ρ := by
    dsimp [r]
    exact div_le_self hρ.le (by norm_num)
  have hρR : (ρ : ℝ) ≤ R := div_le_self hR.le (Real.one_le_exp zero_le_one)
  let C : ℝ := (B + 1) * Real.exp 1
  have hcoeff : ∀ᶠ k in atTop, ∀ m, ‖singleTaylorCoeff (F k) z m‖ * (ρ : ℝ) ^ m ≤ C := by
    filter_upwards [hF, hbounded] with k hk hb m
    exact single_norm_taylorCoeff_mul_pow_le m hS hk hR (by positivity) hball hb
  have hcp (m : ℕ) : ‖p m‖ * (ρ : ℝ) ^ m ≤ C :=
    le_of_tendsto ((hp m).norm.mul_const _) (hcoeff.mono fun _ h => h m)
  have hrad : (ρ : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound C hcp
  have hseries : HasFPowerSeriesOnBall G p z r := by
    refine ⟨(ENNReal.coe_le_coe.mpr hrρ).trans hrad, ENNReal.coe_pos.mpr hr, ?_⟩
    intro y hy
    have hy' : ‖y‖ < (r : ℝ) := by
      have hnn : ‖y‖₊ < r := by
        simpa only [Metric.mem_eball, edist_zero_right, enorm_lt_coe] using hy
      exact NNReal.coe_lt_coe.mpr hnn
    have hyr : ‖y‖ ≤ (ρ : ℝ) * (1 / 2 : ℝ) := by
      exact hy'.le.trans_eq (by simp [r, div_eq_mul_inv])
    have hyR : 2 * ‖y‖ ≤ R := by linarith only [hyr, hρR]
    have hzY : z + y ∈ S := hball (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      linarith only [hyR, norm_nonneg y])
    have hbnd : ∀ᶠ k in atTop, ∀ m, ‖singleTaylorCoeff (F k) z m (fun _ => y)‖ ≤
        C * (1 / 2 : ℝ) ^ m := by
      filter_upwards [hcoeff] with k hk m
      calc
        ‖singleTaylorCoeff (F k) z m (fun _ => y)‖ ≤
            ‖singleTaylorCoeff (F k) z m‖ * ‖y‖ ^ m := by
          simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
            (singleTaylorCoeff (F k) z m).le_opNorm (fun _ => y)
        _ ≤ ‖singleTaylorCoeff (F k) z m‖ * ((ρ : ℝ) * (1 / 2 : ℝ)) ^ m := by gcongr
        _ ≤ C * (1 / 2 : ℝ) ^ m := by
          rw [mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hk m) (by positivity)
    have hsumlim := tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C)
      (fun m => ((continuous_eval_const (fun _ : Fin m => y)).tendsto (p m)).comp (hp m)) hbnd
    have hsumEq : (fun k => ∑' m, singleTaylorCoeff (F k) z m (fun _ => y)) =ᶠ[atTop]
        fun k => F k (z + y) :=
      hF.mono fun _ hk => (single_hasSum_taylorCoeff hk hR hball hyR).tsum_eq
    have hval : (∑' m, p m (fun _ => y)) = G (z + y) :=
      tendsto_nhds_unique_of_eventuallyEq hsumlim (hlim.tendsto_at hzY) hsumEq
    have hyRad : y ∈ Metric.eball 0 p.radius :=
      Metric.mem_eball.mpr ((Metric.mem_eball.mp hy).trans_le
        ((ENNReal.coe_le_coe.mpr hrρ).trans hrad))
    rw [← hval]
    exact (p.summable hyRad).hasSum
  refine ⟨hseries.analyticAt, fun m v => ?_⟩
  have hdv (w : Fin m → Fin n → ℂ) :
      Tendsto (fun k => iteratedFDeriv ℂ m (F k) z w) atTop (𝓝 (d m w)) :=
    ((continuous_eval_const w).tendsto (d m)).comp (hd m)
  have hsym (σ : Equiv.Perm (Fin m)) : d m (v ∘ σ) = d m v := by
    apply tendsto_nhds_unique_of_eventuallyEq (hdv (v ∘ σ)) (hdv v)
    exact hF.mono fun _ hk => (hk z hz).contDiffAt.iteratedFDeriv_comp_perm v σ
  have hident : iteratedFDeriv ℂ m G z v = d m v := by
    rw [hseries.iteratedFDeriv_eq_sum_of_completeSpace]
    change (∑ σ : Equiv.Perm (Fin m), (m.factorial : ℂ)⁻¹ • d m (v ∘ σ)) = d m v
    simp only [hsym, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    rw [mul_inv_cancel₀ (by exact_mod_cast m.factorial_ne_zero), one_smul]
  rw [hident]
  exact hdv v

/-- A locally uniform limit of holomorphic functions on an open subset of a finite
complex product is holomorphic, and every iterated derivative converges at each point. -/
theorem single_analyticOnNhd_tendsto_locallyUniformly {n : ℕ} {S : Set (Fin n → ℂ)}
    (hS : IsOpen S) {F : ℕ → (Fin n → ℂ) → ℂ} {G : (Fin n → ℂ) → ℂ}
    (hF : ∀ᶠ k in atTop, AnalyticOnNhd ℂ (F k) S)
    (hlim : TendstoLocallyUniformlyOn F G atTop S) :
    AnalyticOnNhd ℂ G S ∧ ∀ (m : ℕ) (z : Fin n → ℂ), z ∈ S → ∀ (v : Fin m → Fin n → ℂ),
      Tendsto (fun k => iteratedFDeriv ℂ m (F k) z v) atTop
        (𝓝 (iteratedFDeriv ℂ m G z v)) :=
  ⟨fun _ hz => (analyticAt_and_tendsto_iteratedFDeriv hS hF hlim hz).1,
    fun m _ hz => (analyticAt_and_tendsto_iteratedFDeriv hS hF hlim hz).2 m⟩

/-- An exponential moment of the operator norm permits integration of the Taylor
series of the exponential of a random complex linear form on the parameter ball. -/
theorem single_analyticOnNhd_integral_exp_linear {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure Ω} {X : Ω → E →L[ℂ] ℂ}
    {R : ℝ≥0} (hR : 0 < R) (hX : AEStronglyMeasurable X μ)
    (hExp : Integrable (fun ω => Real.exp ((R : ℝ) * ‖X ω‖)) μ) :
    AnalyticOnNhd ℂ (fun z => ∫ ω, Complex.exp (X ω z) ∂μ) (Metric.eball 0 R) := by
  let terms (m : ℕ) (ω : Ω) : E [×m]→L[ℂ] ℂ :=
    (m.factorial : ℂ)⁻¹ •
      (ContinuousMultilinearMap.mkPiAlgebraFin ℂ m ℂ).compContinuousLinearMap fun _ => X ω
  let bound (ω : Ω) := Real.exp ((R : ℝ) * ‖X ω‖)
  let p : FormalMultilinearSeries ℂ E ℂ := fun m => ∫ ω, terms m ω ∂μ
  have ht_norm (m : ℕ) (ω : Ω) : ‖terms m ω‖ * (R : ℝ) ^ m ≤ bound ω := by
    have hc := (ContinuousMultilinearMap.mkPiAlgebraFin ℂ m ℂ).norm_compContinuousLinearMap_le
      (fun _ => X ω)
    simp only [ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at hc
    calc
      ‖terms m ω‖ * (R : ℝ) ^ m ≤ (m.factorial : ℝ)⁻¹ * ‖X ω‖ ^ m * (R : ℝ) ^ m := by
        simp only [terms, norm_smul, norm_inv, Complex.norm_natCast]
        gcongr
      _ = ((R : ℝ) * ‖X ω‖) ^ m / m.factorial := by rw [mul_pow]; ring
      _ ≤ bound ω := Real.pow_div_factorial_le_exp _ (by positivity) _
  have ht_meas (m : ℕ) : AEStronglyMeasurable (terms m) μ := by
    apply Continuous.comp_aestronglyMeasurable (g := fun a : E →L[ℂ] ℂ =>
      (m.factorial : ℂ)⁻¹ •
        (ContinuousMultilinearMap.mkPiAlgebraFin ℂ m ℂ).compContinuousLinearMapLRight
          (fun _ => a)) _ hX
    exact (((ContinuousMultilinearMap.mkPiAlgebraFin ℂ m ℂ).compContinuousLinearMapLRight
      (E := fun _ => E)).cont.comp (continuous_pi fun _ => continuous_id)).const_smul
      (m.factorial : ℂ)⁻¹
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
  suffices hs : HasFPowerSeriesOnBall (fun z => ∫ ω, Complex.exp (X ω z) ∂μ) p 0 R from
    hs.analyticOnNhd
  refine ⟨hrad, ENNReal.coe_pos.mpr hR, ?_⟩
  intro z hz
  have hzn : ‖z‖ ≤ (R : ℝ) := by
    have hnn : ‖z‖₊ < R := by
      simpa only [Metric.mem_eball, edist_zero_right, enorm_lt_coe] using hz
    exact (NNReal.coe_lt_coe.mpr hnn).le
  have hann (m : ℕ) (ω : Ω) :
      terms m ω (fun _ => z) = (X ω z) ^ m / m.factorial := by
    simp only [terms, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply]
    rw [List.ofFn_const, List.prod_replicate, smul_eq_mul, div_eq_mul_inv, mul_comm]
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
      _ ≤ ∑ m ∈ Finset.range k, ((R : ℝ) * ‖X ω‖) ^ m / m.factorial := by
        apply Finset.sum_le_sum
        intro m _
        rw [hann, norm_div, norm_pow, Complex.norm_natCast]
        gcongr
        exact ((X ω).le_opNorm z).trans (by rw [mul_comm (R : ℝ)]; gcongr)
      _ ≤ bound ω := Real.sum_le_exp_of_nonneg (by positivity) _
  have hsum_lim (ω : Ω) :
      Tendsto (fun k => ∑ m ∈ Finset.range k, terms m ω (fun _ => z)) atTop
        (𝓝 (Complex.exp (X ω z))) := by
    simp only [hann, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (X ω z)).tendsto_sum_nat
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
  have hval : (∑' m, p m (fun _ => z)) = ∫ ω, Complex.exp (X ω z) ∂μ :=
    tendsto_nhds_unique hSeries.hasSum.tendsto_sum_nat
      (by simpa only [hident] using hIntegral)
  rw [zero_add, ← hval]
  exact hSeries.hasSum

end FPPFluctuations.Landscape.Single
