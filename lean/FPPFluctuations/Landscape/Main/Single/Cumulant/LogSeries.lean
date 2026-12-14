module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The moment generating function near zero, and its mixed derivatives (ls:326).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

private noncomputable def momentLinear {n : ℕ} (x : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ∑ i, x i • ContinuousLinearMap.proj i

private theorem momentLinear_apply {n : ℕ} (x z : Fin n → ℂ) :
    momentLinear x z = ∑ i, z i * x i := by
  simp [momentLinear, mul_comm]

private theorem norm_momentLinear_le {n : ℕ} (x : Fin n → ℂ) :
    ‖momentLinear x‖ ≤ ∑ i, ‖x i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
  intro z
  rw [momentLinear_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm]
  gcongr
  exact norm_le_pi_norm z i

private noncomputable def expMomentCoeff {n : ℕ} (k : ℕ) (x : Fin n → ℂ) :
    (Fin n → ℂ) [×k]→L[ℂ] ℂ :=
  ((k.factorial : ℂ)⁻¹ • ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ)
    |>.compContinuousLinearMap (fun _ => momentLinear x)

private theorem expMomentCoeff_apply {n k : ℕ} (x : Fin n → ℂ) (v : Fin k → Fin n → ℂ) :
    expMomentCoeff k x v = (k.factorial : ℂ)⁻¹ * ∏ j, momentLinear x (v j) := by
  simp [expMomentCoeff, List.prod_ofFn]

private theorem continuous_expMomentCoeff {n : ℕ} (k : ℕ) :
    Continuous (expMomentCoeff (n := n) k) := by
  let M := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ
    (fun _ : Fin k => Fin n → ℂ) (fun _ => ℂ) ℂ
  let A := (k.factorial : ℂ)⁻¹ • ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ
  have hL : Continuous (momentLinear (n := n)) := by
    unfold momentLinear
    fun_prop
  exact (ContinuousLinearMap.apply ℂ _ A).continuous.comp
    (M.cont.comp (continuous_pi fun _ => hL))

private theorem norm_expMomentCoeff_le {n : ℕ} (k : ℕ) (x : Fin n → ℂ) :
    ‖expMomentCoeff k x‖ ≤ (∑ i, ‖x i‖) ^ k / k.factorial := by
  unfold expMomentCoeff
  refine ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _ |>.trans ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, ContinuousMultilinearMap.norm_mkPiAlgebraFin,
    mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_eq_mul_inv, mul_comm]
  gcongr
  exact norm_momentLinear_le x

private noncomputable def expMomentSeries {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ) :
    FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ :=
  fun k => ∫ w, expMomentCoeff k (fun i => (X i w : ℂ)) ∂P

private theorem expMomentSeries_data {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    {c : ℝ≥0} (hc : 0 < c)
    (hExp : Integrable (fun w => Real.exp ((c : ℝ) * ∑ i, |X i w|)) P) :
    HasFPowerSeriesOnBall (fun z : Fin n → ℂ => ∫ w,
      Complex.exp (∑ i, z i * (X i w : ℂ)) ∂P) (expMomentSeries P X) 0 c ∧
    ∀ k, Integrable (fun w => expMomentCoeff k (fun i => (X i w : ℂ))) P := by
  let x (w : Ω) (i : Fin n) : ℂ := X i w
  let S (w : Ω) : ℝ := ∑ i, |X i w|
  let B (k : ℕ) (w : Ω) : ℝ := ((c : ℝ) * S w) ^ k / k.factorial
  have hS (w : Ω) : 0 ≤ S w := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hx : Measurable x := Measurable.of_eval fun i =>
    Complex.continuous_ofReal.measurable.comp (hX i)
  have hc' : (0 : ℝ) < c := hc
  have hcPow (k : ℕ) : 0 < (c : ℝ) ^ k := pow_pos hc' _
  have hB (k : ℕ) (w : Ω) : B k w ≤ Real.exp ((c : ℝ) * S w) :=
    Real.pow_div_factorial_le_exp _ (mul_nonneg c.coe_nonneg (hS w)) k
  have hCoeff (k : ℕ) (w : Ω) :
      ‖expMomentCoeff k (x w)‖ * (c : ℝ) ^ k ≤ B k w := by
    calc
      _ ≤ ((S w) ^ k / k.factorial) * (c : ℝ) ^ k := by
        gcongr
        simpa [x, S, Real.norm_eq_abs] using norm_expMomentCoeff_le k (x w)
      _ = _ := by dsimp [B]; rw [mul_pow]; ring
  have hInt (k : ℕ) : Integrable (fun w => expMomentCoeff k (x w)) P := by
    refine (hExp.div_const ((c : ℝ) ^ k)).mono'
      ((continuous_expMomentCoeff k).comp_aestronglyMeasurable hx.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun w => (le_div_iff₀ (hcPow k)).mpr ((hCoeff k w).trans (hB k w))
  refine ⟨?_, hInt⟩
  refine ⟨(expMomentSeries P X).le_radius_of_bound (∫ w, Real.exp ((c : ℝ) * S w) ∂P)
    (r := c) ?_, by exact_mod_cast hc, ?_⟩
  · intro k
    change ‖∫ w, expMomentCoeff k (x w) ∂P‖ * (c : ℝ) ^ k ≤ _
    rw [← le_div_iff₀ (hcPow k), ← integral_div]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hInt k).norm (hExp.div_const _) ?_)
    exact Eventually.of_forall fun w => (le_div_iff₀ (hcPow k)).mpr ((hCoeff k w).trans (hB k w))
  · intro z hz
    rw [Metric.mem_eball, edist_dist, dist_zero_right] at hz
    rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)] at hz
    have hz' : ‖z‖ ≤ (c : ℝ) :=
      (ENNReal.coe_lt_coe.mp hz).le
    have hEval (k : ℕ) : expMomentSeries P X k (fun _ => z) =
        ∫ w, expMomentCoeff k (x w) (fun _ => z) ∂P :=
      ContinuousMultilinearMap.integral_apply (hInt k) _
    simp only [zero_add, hEval]
    refine hasSum_integral_of_dominated_convergence B ?_ ?_ ?_ ?_ ?_
    · intro k
      exact ((ContinuousMultilinearMap.apply ℂ _ _ (fun _ : Fin k => z)).continuous.comp
        (continuous_expMomentCoeff k)).measurable.comp hx |>.aestronglyMeasurable
    · intro k
      exact Eventually.of_forall fun w => calc
        ‖expMomentCoeff k (x w) (fun _ => z)‖ ≤
            ‖expMomentCoeff k (x w)‖ * ∏ _ : Fin k, ‖z‖ :=
          (expMomentCoeff k (x w)).le_opNorm _
        _ ≤ _ := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz' _)
            (norm_nonneg _)).trans (hCoeff k w)
    · exact Eventually.of_forall fun w => (NormedSpace.expSeries_div_hasSum_exp ((c : ℝ) * S w)).summable
    · simpa only [B, funext fun w => (NormedSpace.expSeries_div_hasSum_exp ((c : ℝ) * S w)).tsum_eq]
        using (Real.exp_eq_exp_ℝ ▸ hExp)
    · exact Eventually.of_forall fun w => by
        simp only [expMomentCoeff_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          momentLinear_apply]
        simpa only [div_eq_mul_inv, mul_comm, Complex.exp_eq_exp_ℂ] using
          NormedSpace.expSeries_div_hasSum_exp (∑ i, z i * (x w i))

/-- A common exponential absolute moment gives an analytic moment generating function at zero. -/
theorem single_analyticAt_exp_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hExp : ∃ c > (0 : ℝ), Integrable (fun w => Real.exp (c * ∑ i, |X i w|)) P) :
    AnalyticAt ℂ (fun z : Fin n → ℂ => ∫ w, Complex.exp (∑ i, z i * (X i w : ℂ)) ∂P) 0 := by
  obtain ⟨c, hc, h⟩ := hExp
  exact (expMomentSeries_data P X hX (c := ⟨c, hc.le⟩) hc h).1.analyticAt

/-- The derivative in a list of coordinate directions with no repetition is the corresponding
joint moment. -/
theorem single_iteratedFDeriv_exp_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n k : ℕ} (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hExp : ∃ c > (0 : ℝ), Integrable (fun w => Real.exp (c * ∑ i, |X i w|)) P)
    (e : Fin k ↪ Fin n) :
    iteratedFDeriv ℂ k (fun z : Fin n → ℂ => ∫ w,
      Complex.exp (∑ i, z i * (X i w : ℂ)) ∂P) 0 (fun i j => if j = e i then 1 else 0) =
      (↑(∫ w, ∏ j ∈ Finset.univ.map e, X j w ∂P) : ℂ) := by
  obtain ⟨c, hc, h⟩ := hExp
  obtain ⟨hSeries, hInt⟩ := expMomentSeries_data P X hX (c := ⟨c, hc.le⟩) hc h
  classical
  rw [hSeries.iteratedFDeriv_eq_sum_of_completeSpace]
  have hL (w : Ω) (i : Fin k) :
      momentLinear (fun j => (X j w : ℂ)) (fun j => if j = e i then 1 else 0) = X (e i) w := by
    rw [momentLinear_apply, Finset.sum_eq_single (e i)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hTerm (σ : Equiv.Perm (Fin k)) :
      expMomentSeries P X k (fun i j => if j = e (σ i) then 1 else 0) =
        (k.factorial : ℂ)⁻¹ * (↑(∫ w, ∏ j ∈ Finset.univ.map e, X j w ∂P) : ℂ) := by
    simp only [expMomentSeries, ContinuousMultilinearMap.integral_apply (hInt k),
      expMomentCoeff_apply, hL, integral_const_mul]
    rw [← integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by
      simpa only [Finset.prod_map, Complex.ofReal_prod] using
        (Equiv.prod_comp σ (fun j => (X (e j) w : ℂ)))
  have hfact : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  simp only [hTerm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hfact, one_mul]

end FPPFluctuations.Landscape.Single
