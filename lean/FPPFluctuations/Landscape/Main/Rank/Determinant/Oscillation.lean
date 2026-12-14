module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Topology.Instances.NNReal.Lemmas
import FPPFluctuations.Landscape.Main.Rank.Square.SquareEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compact-path oscillations on countable families of deterministic pairs of times. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Powers of an envelope with all finite moments still have all finite moments. -/
theorem rank_det_envelope_pow [IsFiniteMeasure P] {R : Ω → ℝ} (hR : ∀ w, 0 ≤ R w)
    (h : ∀ r : ℝ≥0∞, r < ∞ → MemLp R r P) (d : ℕ) {r : ℝ≥0∞} (hr : r < ∞) :
    MemLp (fun w => R w ^ d) r P := by
  by_cases hd : d = 0
  · simp [hd, memLp_const]
  have hdf : (d : ℝ≥0∞) < ∞ := ENNReal.natCast_lt_top d
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hp := (h (r * d) (ENNReal.mul_lt_top hr hdf)).norm_rpow_div (d : ℝ≥0∞)
  rw [ENNReal.mul_div_cancel_right hd0 hdf.ne] at hp
  simpa only [Real.norm_of_nonneg (hR _), ENNReal.toReal_natCast, Real.rpow_natCast] using hp

/-- A pointwise zero limit with a square-integrable majorant converges in second mean. -/
theorem rank_det_dominated_L2 {Z : ℕ → Ω → ℝ} {B : Ω → ℝ}
    (hB : MemLp B 2 P) (hm : ∀ n, AEStronglyMeasurable (Z n) P)
    (hb : ∀ n w, |Z n w| ≤ B w)
    (hlim : ∀ w, Tendsto (fun n => Z n w) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (Z n) 2 P) atTop (𝓝 0) := by
  have hLp (n : ℕ) : MemLp (Z n) 2 P :=
    hB.mono' (hm n) (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using hb n w)
  have hlim2 : Tendsto (fun n => ∫ w, Z n w ^ 2 ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun n w => Z n w ^ 2) (f := fun _ => (0 : ℝ)) (fun w => B w ^ 2)
      (fun n => (hm n).pow 2) (rank_square_integral_sq hB)
      (fun n => ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb n w) 2)
      (ae_of_all _ fun w => by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        ((hlim w).pow 2))
  simp_rw [rank_square_norm_two (hLp _)]
  have hs : Tendsto (fun n => Real.sqrt (∫ w, Z n w ^ 2 ∂P)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hlim2.sqrt
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hs

/-- The oscillation along each countable family of pairs is measurable and tends to zero
when the times in each pair approach one another uniformly. -/
theorem rank_det_exists_oscillation {ι : Type*} [Countable ι] [Nonempty ι]
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX : ∀ t, AEMeasurable (X t) P) (hc : ∀ w, Continuous (fun t => X t w))
    {B : Ω → ℝ} (hB : ∀ t ≤ T, ∀ w, |X t w| ≤ B w)
    (u v : ℕ → ι → ℝ≥0) (hu : ∀ n i, u n i ≤ T) (hv : ∀ n i, v n i ≤ T)
    (hd : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, dist (u n i) (v n i) < ε) :
    ∃ Z : ℕ → Ω → ℝ, (∀ n, AEMeasurable (Z n) P) ∧ (∀ n w, 0 ≤ Z n w) ∧
      (∀ n w, Z n w ≤ 2 * B w) ∧
      (∀ n i w, |X (u n i) w - X (v n i) w| ≤ Z n w) ∧
      ∀ w, Tendsto (fun n => Z n w) atTop (𝓝 0) := by
  let Z (n : ℕ) (w : Ω) := ⨆ i, |X (u n i) w - X (v n i) w|
  have hbd (n : ℕ) (w : Ω) (i : ι) :
      |X (u n i) w - X (v n i) w| ≤ 2 * B w := by
    simpa only [two_mul] using (abs_sub _ _).trans (add_le_add (hB _ (hu n i) w) (hB _ (hv n i) w))
  refine ⟨Z, fun n => AEMeasurable.iSup fun i => by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using ((hX (u n i)).sub (hX (v n i))).norm,
    fun n w => Real.iSup_nonneg fun _ => abs_nonneg _, fun n w => ciSup_le (hbd n w),
    fun n i w => le_ciSup ⟨2 * B w, by rintro _ ⟨j, rfl⟩; exact hbd n w j⟩ i, ?_⟩
  intro w
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous (hc w).continuousOn
    (s := Icc (0 : ℝ≥0) T)
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε / 2) (by positivity)
  filter_upwards [hd δ hδ] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)]
  refine (ciSup_le fun i => ?_).trans_lt (half_lt_self hε)
  have hi := hUC (x := u n i) (y := v n i) ⟨bot_le, hu n i⟩ ⟨bot_le, hv n i⟩ (hn i)
  simpa only [Real.dist_eq] using hi.le

/-- Cauchy–Schwarz bounds the first mean of a residual by the oscillation norm
and the square-energy norm. -/
theorem rank_det_eLpNorm_one_le_mul {Z U V : Ω → ℝ}
    (hZ : AEStronglyMeasurable Z P) (hU : AEStronglyMeasurable U P)
    (hV : AEStronglyMeasurable V P) (h : ∀ w, |Z w| ≤ U w * V w) :
    eLpNorm Z 1 P ≤ eLpNorm U 2 P * eLpNorm V 2 P := by
  let : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by rw [inv_one, ENNReal.inv_two_add_inv_two]⟩
  exact (eLpNorm_mono_ae_real hZ (ae_of_all _ fun w => by
    simpa only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Pi.mul_apply] using h w)).trans
    (eLpNorm_smul_le_mul_eLpNorm hU hV)

end FPPFluctuations.Landscape.Rank
