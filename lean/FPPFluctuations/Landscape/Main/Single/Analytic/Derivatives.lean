module

public import FPPFluctuations.Landscape.Main.Single.Analytic.Polydisc
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential

/-!
# Taylor coefficients on nested polydiscs

Use the iterated Fréchet derivative divided by the factorial as the symmetric Taylor
coefficient. The protocol for repeated directions is the diagonal specialization
of the Taylor formula. Scalar Cauchy on the line through the evaluation point
extends that diagonal formula to a common radius.
-/

@[expose] public section

namespace FPPFluctuations.Landscape.Single

open Set Metric Filter
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The order-`m` Taylor coefficient of a complex analytic function. -/
noncomputable def singleTaylorCoeff (f : E → ℂ) (z : E) (m : ℕ) :
    E [×m]→L[ℂ] ℂ :=
  (m.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ m f z

/-- Fixed-order derivatives are Cauchy under uniform convergence on a closed neighborhood. -/
theorem single_cauchySeq_iteratedFDeriv {S : Set E} {F : ℕ → E → ℂ} {G : E → ℂ}
    {z : E} {R : ℝ} (m : ℕ) (hS : IsOpen S)
    (hF : ∀ᶠ k in atTop, AnalyticOnNhd ℂ (F k) S)
    (hR : 0 < R) (hz : closedBall z R ⊆ S)
    (hlim : TendstoUniformlyOn F G atTop (closedBall z R)) :
    CauchySeq (fun k => iteratedFDeriv ℂ m (F k) z) := by
  let r : ℝ := R / (m + 1)
  have hr : 0 < r := div_pos hR (by positivity)
  have hm : (m : ℝ) * r ≤ R := by
    calc
      (m : ℝ) * r ≤ (m + 1) * r := by gcongr; exact le_add_of_nonneg_right zero_le_one
      _ = R := by dsimp [r]; field_simp
  have hsub : closedBall z ((m : ℝ) * r) ⊆ closedBall z R := closedBall_subset_closedBall hm
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  let δ : ℝ := (ε / 3) * r ^ m
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hF.and (Metric.tendstoUniformlyOn_iff.mp hlim δ hδ))
  refine ⟨N, fun i hi j hj => ?_⟩
  obtain ⟨hFi, hi'⟩ := hN i hi
  obtain ⟨hFj, hj'⟩ := hN j hj
  have hb (w : E) (hw : w ∈ closedBall z ((m : ℝ) * r)) :
      ‖(F i - F j) w‖ ≤ 2 * δ := by
    rw [Pi.sub_apply, ← dist_eq_norm]
    have hi'' := hi' w (hsub hw)
    have hj'' := hj' w (hsub hw)
    rw [dist_comm] at hi''
    linarith only [dist_triangle (F i w) (G w) (F j w), hi'', hj'']
  have h := single_norm_iteratedFDeriv_le_of_closedBall m hS (hFi.sub hFj)
    hr (by positivity : 0 ≤ 2 * δ) (hsub.trans hz) hb
  have hzS := hz (mem_closedBall_self hR.le)
  rw [dist_eq_norm, ← iteratedFDeriv_sub_apply (hFi z hzS).contDiffAt
    (hFj z hzS).contDiffAt]
  refine h.trans_lt ?_
  dsimp [δ]
  rw [show 2 * (ε / 3 * r ^ m) / r ^ m = 2 * (ε / 3) by
    rw [← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]]
  linarith only [hε]

/-- A common geometric bound for the Taylor coefficients of a bounded analytic function. -/
theorem single_norm_taylorCoeff_mul_pow_le {S : Set E} {f : E → ℂ} {z : E} {R M : ℝ}
    (m : ℕ) (hS : IsOpen S) (hf : AnalyticOnNhd ℂ f S)
    (hR : 0 < R) (hM : 0 ≤ M) (hz : closedBall z R ⊆ S)
    (hb : ∀ w ∈ closedBall z R, ‖f w‖ ≤ M) :
    ‖singleTaylorCoeff f z m‖ * (R / Real.exp 1) ^ m ≤ M * Real.exp 1 := by
  let q : ℝ := m + 1
  let r : ℝ := R / q
  have hq : 0 < q := by dsimp [q]; positivity
  have hr : 0 < r := div_pos hR hq
  have hm : (m : ℝ) * r ≤ R := by
    calc
      (m : ℝ) * r ≤ q * r := by
        dsimp [q]
        gcongr
        exact le_add_of_nonneg_right zero_le_one
      _ = R := by dsimp [r]; field_simp
  have hsub : closedBall z ((m : ℝ) * r) ⊆ closedBall z R := closedBall_subset_closedBall hm
  have hd := single_norm_iteratedFDeriv_le_of_closedBall m hS hf hr hM (hsub.trans hz)
    (fun w hw => hb w (hsub hw))
  have hfact : 0 < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hExp : Real.exp q = Real.exp 1 ^ m * Real.exp 1 := by
    rw [show q = (m + 1 : ℕ) * (1 : ℝ) by simp [q], Real.exp_nat_mul, pow_succ]
  calc
    ‖singleTaylorCoeff f z m‖ * (R / Real.exp 1) ^ m =
        (m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℂ m f z‖ * (R / Real.exp 1) ^ m := by
      rw [singleTaylorCoeff, norm_smul, norm_inv, Complex.norm_natCast]
    _ ≤ (m.factorial : ℝ)⁻¹ * (M / r ^ m) * (R / Real.exp 1) ^ m := by
      gcongr
    _ = (M / Real.exp 1 ^ m) * (q ^ m / m.factorial) := by
      simp only [r, div_pow]
      field_simp
    _ ≤ (M / Real.exp 1 ^ m) * Real.exp q := by
      exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp q hq.le m) (by positivity)
    _ = M * Real.exp 1 := by
      rw [hExp]
      field_simp

/-- A closed complex line disc of radius two suffices to sum the Taylor expansion
at its unit displacement. -/
theorem single_hasSum_taylorCoeff {S : Set E} {f : E → ℂ} {z y : E} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f S) (hR : 0 < R) (hz : closedBall z R ⊆ S)
    (hy : 2 * ‖y‖ ≤ R) :
    HasSum (fun m => singleTaylorCoeff f z m (fun _ => y)) (f (z + y)) := by
  obtain ⟨p, s, hp⟩ := hf z (hz (mem_closedBall_self hR.le))
  let L : ℂ →L[ℂ] E := ContinuousLinearMap.toSpanSingleton ℂ y
  let g : ℂ → ℂ := fun t => f (L t - (-z))
  have htranslated : HasFPowerSeriesAt (fun w => f (w - (-z))) p (L 0) := by
    simpa only [map_zero, add_neg_cancel] using hp.hasFPowerSeriesAt.comp_sub (-z)
  obtain ⟨s', hlocal⟩ : HasFPowerSeriesAt g (p.compContinuousLinearMap L) 0 :=
    htranslated.compContinuousLinearMap
  have hdiff : DifferentiableOn ℂ g (closedBall 0 (2 : ℝ)) := by
    intro t ht
    have hmem : L t - (-z) ∈ closedBall z R := by
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_sub_cancel_right]
      change ‖t • y‖ ≤ R
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (by simpa using ht) (norm_nonneg y)).trans hy
    exact ((hf _ (hz hmem)).differentiableAt.comp t
      (L.differentiableAt.sub (differentiableAt_const (-z)))).differentiableWithinAt
  have hseries := hlocal.exchange_radius (hdiff.hasFPowerSeriesOnBall (R := 2) (by norm_num))
  have hsum := hseries.hasSum (y := 1) (by simp [Metric.mem_eball] : (1 : ℂ) ∈ Metric.eball 0 2)
  have hnorm (m : ℕ) : singleTaylorCoeff f z m (fun _ => y) = p m (fun _ => y) := by
    rw [singleTaylorCoeff, smul_apply, ← hp.factorial_smul y m,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast m.factorial_ne_zero
  change HasSum (fun m => p m (fun _ => (1 : ℂ) • y)) (g (0 + 1)) at hsum
  simpa only [hnorm, one_smul, zero_add, g, L, ContinuousLinearMap.toSpanSingleton_apply,
    sub_neg_eq_add, add_comm y z] using hsum

end FPPFluctuations.Landscape.Single
