module

public import FPPFluctuations.Landscape.Main.Rank.Partition.Interval
import FPPFluctuations.Landscape.Main.Rank.Partition.InMeasure
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The upgrade from convergence in probability of realized swapped sums to convergence
of their integrals against a fixed coefficient (ls:616–618). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem unifIntegrable_one_of_four_thirds [IsFiniteMeasure P] {f : ℕ → Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbound : ∀ n, eLpNorm (f n) ((4 : ℝ≥0∞) / 3) P ≤ C) :
    UnifIntegrable f 1 P := by
  refine unifIntegrable_iff.mpr fun ε hε => ?_
  have hlim := ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hev := hlim (gt_mem_nhds hε)
  obtain ⟨δ, hδ, hδle⟩ := (ENNReal.nhds_zero_basis_Iic.eventually_iff).mp hev
  refine ⟨δ, hδ, fun n s hs => ?_⟩
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / ((4 : ℝ≥0∞) / 3).toReal = (1 : ℝ) / 4 := by
    rw [ENNReal.toReal_div]
    norm_num
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P.restrict s)
    (p := 1) (q := (4 : ℝ≥0∞) / 3) (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num) |>.mpr
      (by norm_num)) (hf n).restrict
  rw [hexp, Measure.restrict_apply_univ] at h
  refine h.trans ((mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans (hbound n)) le_rfl).trans ?_)
  exact (hδle hs).le

/-- A fixed fourth-integrable coefficient times a uniformly square-integrable sequence
converging to zero in probability converges to zero in first mean. -/
theorem rank_det_fixed_weight_tendsto_L1 [IsFiniteMeasure P] {D : ℕ → Ω → ℝ}
    (hD : ∀ n, MemLp (D n) 2 P) {C : ℝ≥0∞} (hC : C < ∞)
    (hbound : ∀ n, eLpNorm (D n) 2 P ≤ C)
    (hlim : TendstoInMeasure P D atTop 0) {c : Ω → ℝ} (hc : MemLp c 4 P) :
    Tendsto (fun n => eLpNorm (fun w => c w * D n w) 1 P) atTop (𝓝 0) := by
  let f (n : ℕ) (w : Ω) := c w * D n w
  have hf (n : ℕ) : AEStronglyMeasurable (f n) P :=
    hc.aestronglyMeasurable.mul (hD n).aestronglyMeasurable
  let : ENNReal.HolderTriple (4 : ℝ≥0∞) 2 (4 / 3) :=
    ⟨by
      have hfour : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
        have h : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ / 2 := by
          rw [div_eq_mul_inv, ← ENNReal.mul_inv] <;> norm_num
        rw [h, ENNReal.add_halves]
      calc
        (4 : ℝ≥0∞)⁻¹ + 2⁻¹ = 3 * 4⁻¹ := by
          rw [← hfour, ← add_assoc, ← two_mul, ← add_one_mul]
          norm_num
        _ = (4 / 3)⁻¹ := by
          rw [div_eq_mul_inv, ENNReal.mul_inv (by norm_num) (by norm_num), inv_inv, mul_comm]⟩
  have hb (n : ℕ) : eLpNorm (f n) (4 / 3) P ≤ eLpNorm c 4 P * C :=
    (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 2)
      hc.aestronglyMeasurable (hD n).aestronglyMeasurable).trans
      (mul_le_mul' le_rfl (hbound n))
  have hUI : UnifIntegrable f 1 P :=
    unifIntegrable_one_of_four_thirds hf (ENNReal.mul_lt_top hc.eLpNorm_lt_top hC).ne hb
  have hfm : TendstoInMeasure P f atTop (0 : Ω → ℝ) := by
    change TendstoInMeasure P f atTop (fun _ => (0 : ℝ))
    simpa only [Pi.zero_apply, mul_zero] using
      rank_tendstoInMeasure_mul_left hc.aemeasurable hlim
  simpa only [sub_zero] using tendsto_Lp_finite_of_tendstoInMeasure
    (p := 1) le_rfl ENNReal.one_ne_top hf (MemLp.zero : MemLp (0 : Ω → ℝ) 1 P) hUI hfm

/-- A pair of processes with a common covariation has vanishing realized-product difference
in probability, also after completion. -/
theorem rank_det_swapped_tendstoInMeasure {X Y U V Q : ℝ≥0 → Ω → ℝ}
    (hXY : IsRankCovariation P X Y Q) (hUV : IsRankCovariation P U V Q)
    {a b : ℝ≥0} {m : ℕ → ℕ} {π : ∀ n : ℕ, Fin (m n + 2) → ℝ≥0}
    (hπ : RankIntervalPartitions a b m π) :
    TendstoInMeasure P.completion (fun n w => ∑ i : Fin (m n + 1),
      ((X (π n i.succ) w - X (π n i.castSucc) w) *
        (Y (π n i.succ) w - Y (π n i.castSucc) w) -
      (U (π n i.succ) w - U (π n i.castSucc) w) *
        (V (π n i.succ) w - V (π n i.castSucc) w))) atTop 0 := by
  have h := rank_tendstoInMeasure_sub (rank_covariation_interval hXY hπ)
    (rank_covariation_interval hUV hπ)
  simp only [sub_self, ← Finset.sum_sub_distrib] at h
  rw [tendstoInMeasure_iff_norm] at h ⊢
  exact h

end FPPFluctuations.Landscape.Rank
