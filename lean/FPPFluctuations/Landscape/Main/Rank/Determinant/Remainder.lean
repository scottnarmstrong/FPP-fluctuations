module

public import FPPFluctuations.Landscape.Main.Rank.Determinant.Grids
public import FPPFluctuations.Landscape.Main.Rank.Determinant.Energy
public import FPPFluctuations.Landscape.Main.Rank.Expand.Multilinear
import FPPFluctuations.Landscape.Main.Rank.Determinant.Oscillation
import FPPFluctuations.Landscape.Main.Rank.Detalg.Remainder

/-! Control of the terms with at least three increment columns (ls:618). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The sum of the mixed determinants of degree at least three. -/
noncomputable def rankDetHigher {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin k) => 3 ≤ S.card),
    (rankDetMixed A B S).det

/-- Entries change by a common amount tending to zero on the uniform partitions. -/
private theorem uniform_increments {k : ℕ} {a b : ℝ≥0} (hab : a ≤ b)
    {M : ℝ≥0 → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hm : ∀ t i j, AEMeasurable (fun w => M t w i j) P)
    (hc : ∀ i j w, Continuous (fun t => M t w i j))
    {R : Ω → ℝ} (hb : ∀ t ≤ b, ∀ w i j, |M t w i j| ≤ R w) :
    ∃ Z : ℕ → Ω → ℝ, (∀ n, AEMeasurable (Z n) P) ∧ (∀ n w, 0 ≤ Z n w) ∧
      (∀ n w, Z n w ≤ (k : ℝ) ^ 2 * (2 * R w)) ∧
      (∀ n (v : Fin (n + 1)) w i j,
        |M (rankDetGrid a b (n + 1) (v.val + 1)) w i j -
          M (rankDetGrid a b (n + 1) v) w i j| ≤ Z n w) ∧
      ∀ w, Tendsto (fun n => Z n w) atTop (𝓝 0) := by
  let L (n v : ℕ) := rankDetGrid a b (n + 1) (min v (n + 1))
  let U (n v : ℕ) := rankDetGrid a b (n + 1) (min (v + 1) (n + 1))
  have hend (n v : ℕ) (hv : v ≤ n + 1) : rankDetGrid a b (n + 1) v ≤ b :=
    (rank_det_grid_mono _ _ _ hv).trans_eq (rank_det_grid_end hab (Nat.succ_pos n))
  have hmesh (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ v, dist (U n v) (L n v) < ε := by
    have H := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) ((b : ℝ) - a)).comp
      (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)
    filter_upwards [H.eventually (gt_mem_nhds hε)] with n hn v
    by_cases hv : v < n + 1
    · have hvl := min_eq_left (Nat.le_of_lt hv)
      have hvu := min_eq_left (Nat.succ_le_of_lt hv)
      change |(U n v : ℝ) - L n v| < ε
      dsimp only [U, L]
      rw [hvl, hvu, rank_det_grid_span hab (Nat.succ_pos n)]
      simp only [Nat.cast_succ, add_sub_cancel_left, mul_one]
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)) (by positivity))]
      simpa only [Function.comp_def, Nat.cast_succ] using hn
    · have hv' : n + 1 ≤ v := Nat.le_of_not_gt hv
      simp only [U, L, min_eq_right hv', min_eq_right (hv'.trans (Nat.le_succ v)),
        dist_self, hε]
  choose Z hZm hZ0 hZR hZu hZlim using fun (ij : Fin k × Fin k) =>
    rank_det_exists_oscillation (X := fun t w => M t w ij.1 ij.2)
      (fun t => hm t ij.1 ij.2) (hc ij.1 ij.2)
      (fun t ht w => hb t ht w ij.1 ij.2)
      U L (fun n v => hend n _ (min_le_right _ _)) (fun n v => hend n _ (min_le_right _ _)) hmesh
  refine ⟨fun n w => ∑ ij, Z ij n w, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact Finset.aemeasurable_fun_sum Finset.univ (fun ij _ => hZm ij n)
  · intro n w
    exact Finset.sum_nonneg fun ij _ => hZ0 ij n w
  · intro n w
    calc
      _ ≤ ∑ _ij : Fin k × Fin k, 2 * R w := Finset.sum_le_sum fun ij _ => hZR ij n w
      _ = _ := by simp [pow_two]
  · intro n v w i j
    have h := hZu (i, j) n v.val w
    simp only [U, L, min_eq_left (Nat.le_of_lt v.isLt), min_eq_left (Nat.succ_le_of_lt v.isLt)] at h
    exact h.trans (Finset.single_le_sum (fun ij _ => hZ0 ij n w) (Finset.mem_univ (i, j)))
  · intro w
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun ij _ => hZlim ij w)

/-- The higher-degree part of the telescoping determinant increment vanishes in first mean. -/
theorem rank_det_higher_tendsto_L1 [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {k : ℕ}
    {M : ℝ≥0 → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hm : ∀ i j, Martingale (fun t w => M t w i j) ℱ P)
    (hc : ∀ i j w, Continuous (fun t => M t w i j))
    {a b : ℝ≥0} (hab : a ≤ b)
    (hmax : ∀ i j, MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) b, |M t w i j|) 4 P)
    {R : Ω → ℝ} (hR : ∀ w, 1 ≤ R w) (hb : ∀ t ≤ b, ∀ w i j, |M t w i j| ≤ R w)
    (hRm : ∀ r : ℝ≥0∞, r < ∞ → MemLp R r P) :
    Tendsto (fun n : ℕ => eLpNorm (fun w => ∑ v : Fin (n + 1),
      rankDetHigher (M (rankDetGrid a b (n + 1) v) w)
        (M (rankDetGrid a b (n + 1) (v.val + 1)) w - M (rankDetGrid a b (n + 1) v) w))
      1 P) atTop (𝓝 0) := by
  let X (ij : Fin k × Fin k) (t : ℝ≥0) (w : Ω) := M t w ij.1 ij.2
  obtain ⟨C, hC, hE⟩ := rank_det_cellEnergy_uniform (X := X) (fun ij => hm ij.1 ij.2)
    (fun ij => hc ij.1 ij.2) b (fun ij => hmax ij.1 ij.2)
  have hAm (t : ℝ≥0) (i j : Fin k) := (hm i j).integrable t |>.aemeasurable
  obtain ⟨Z, hZm, hZ0, hZb, hZi, hZlim⟩ := uniform_increments hab hAm hc hb
  let K : ℝ := (k.factorial : ℝ) * (2 : ℝ) ^ k
  let W (w : Ω) := (2 * R w) ^ (k - 3)
  let Y (n : ℕ) (w : Ω) := K * Z n w * W w
  have hK : 0 ≤ K := by positivity
  have hRm' (r : ℝ≥0∞) (hr : r < ∞) : MemLp (fun w => 2 * R w) r P :=
    (hRm r hr).const_mul 2
  have hWm (r : ℝ≥0∞) (hr : r < ∞) : MemLp W r P :=
    rank_det_envelope_pow (fun w => mul_nonneg (by norm_num) (zero_le_one.trans (hR w)))
      hRm' _ hr
  have hYW : MemLp (fun w => K * (k : ℝ) ^ 2 * ((2 * R w) * W w)) 2 P :=
    (rank_square_memLp_mul (hRm' 4 (by norm_num)) (hWm 4 (by norm_num))).const_mul _
  have hYm (n : ℕ) : AEStronglyMeasurable (Y n) P :=
    ((hZm n).aestronglyMeasurable.const_mul K).mul (hWm 2 (by norm_num)).aestronglyMeasurable
  have hYlim : Tendsto (fun n => eLpNorm (Y n) 2 P) atTop (𝓝 0) := by
    refine rank_det_dominated_L2 hYW hYm (fun n w => ?_) (fun w => ?_)
    · have hW : 0 ≤ W w := pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (hR w))) _
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hK (hZ0 n w)) hW)]
      calc
        _ ≤ K * ((k : ℝ) ^ 2 * (2 * R w)) * W w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hZb n w) hK) hW
        _ = _ := by ring
    · simpa only [zero_mul, mul_zero] using ((hZlim w).const_mul K).mul_const (W w)
  let g (n v : ℕ) := rankDetGrid a b (n + 1) v
  let F (n : ℕ) (w : Ω) := ∑ v : Fin (n + 1),
    rankDetHigher (M (g n v) w) (M (g n (v.val + 1)) w - M (g n v) w)
  have hg (n v : ℕ) (hv : v ≤ n + 1) : g n v ≤ b :=
    (rank_det_grid_mono _ _ _ hv).trans_eq (rank_det_grid_end hab (Nat.succ_pos n))
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) P := by
    classical
    unfold F rankDetHigher
    refine Finset.aestronglyMeasurable_fun_sum _ fun v _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun S _ => ?_
    simp only [Matrix.det_apply, rankDetMixed, Matrix.of_apply, Matrix.sub_apply]
    apply Finset.aestronglyMeasurable_fun_sum
    intro σ _
    apply AEStronglyMeasurable.const_smul
    apply Finset.aestronglyMeasurable_fun_prod
    intro j _
    by_cases hj : j ∈ S
    · simp only [hj, ite_true]
      exact ((hAm (g n (v.val + 1)) (σ j) j).sub (hAm (g n v) (σ j) j)).aestronglyMeasurable
    · simpa only [hj, ite_false] using (hAm _ _ _).aestronglyMeasurable
  have hbound (n : ℕ) : eLpNorm (F n) 1 P ≤ eLpNorm (Y n) 2 P * C := by
    let En (w : Ω) := ∑ v : Fin (n + 1), rankDetCellEnergy X (g n v) (g n (v.val + 1)) w
    have hEn := hE (n + 1) (fun v => g n v) (fun _ _ h => rank_det_grid_mono _ _ _ h)
      (fun v => hg n v (Nat.le_of_lt_succ v.isLt))
    refine (rank_det_eLpNorm_one_le_mul (hFm n) (hYm n) hEn.1.aestronglyMeasurable
      (V := En) fun w => ?_).trans (mul_le_mul' le_rfl hEn.2)
    rw [show En w = ∑ v : Fin (n + 1), rankDetCellEnergy X (g n v) (g n (v.val + 1)) w from rfl,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hinc (i j : Fin k) := hZi n v w i j
    have hA (i j : Fin k) := hb (g n v) (hg n v (Nat.le_of_lt v.isLt)) w i j
    have hA' (i j : Fin k) := hb (g n (v.val + 1)) (hg n _ v.isLt) w i j
    have hB (i j : Fin k) : |(M (g n (v.val + 1)) w - M (g n v) w) i j| ≤ 2 * R w := by
      rw [Matrix.sub_apply, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hA' i j) (hA i j))
    have h := rank_det_sum_abs_mixed_ge_three_le (M (g n v) w)
      (M (g n (v.val + 1)) w - M (g n v) w) (2 * R w) (Z n w)
      (by have := hR w; positivity) (hZ0 n w)
      (fun i j => (hA i j).trans (by have := hR w; linarith)) hB hinc
    simpa only [rankDetCellEnergy, Fintype.sum_prod_type, X, Matrix.sub_apply, Y, K, W] using h
  have hlim := ENNReal.Tendsto.mul_const hYlim (Or.inr hC.ne)
  rw [zero_mul] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hbound

end FPPFluctuations.Landscape.Rank
