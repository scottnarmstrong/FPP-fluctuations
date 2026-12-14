module

public import FPPFluctuations.Landscape.Main.Rank.Partition.Interval
import Mathlib.Logic.Equiv.Fin.Basic

/-! Uniform subdivisions and their representation as grids of grids. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

noncomputable def rankDetGrid (a b : ℝ≥0) (n i : ℕ) : ℝ≥0 :=
  a + (b - a) * (i : ℝ≥0) / (n : ℝ≥0)

theorem rank_det_grid_mono (a b : ℝ≥0) (n : ℕ) : Monotone (rankDetGrid a b n) := by
  intro i j hij
  unfold rankDetGrid
  gcongr

theorem rank_det_grid_zero (a b : ℝ≥0) (n : ℕ) : rankDetGrid a b n 0 = a := by
  simp [rankDetGrid]

theorem rank_det_grid_end {a b : ℝ≥0} (hab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    rankDetGrid a b n n = b := by
  rw [rankDetGrid, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne'), add_tsub_cancel_of_le hab]

theorem rank_det_grid_span {a b : ℝ≥0} (hab : a ≤ b) {n i j : ℕ} (hn : 0 < n) :
    (rankDetGrid a b n j : ℝ) - rankDetGrid a b n i =
      ((b : ℝ) - a) * ((j : ℝ) - i) / n := by
  simp only [rankDetGrid, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_sub hab]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

theorem rank_det_grid_interval {a b : ℝ≥0} (hab : a ≤ b) :
    RankIntervalPartitions a b id
      (fun n (i : Fin (n + 2)) => rankDetGrid a b (n + 1) i) := by
  constructor
  · intro n
    exact ⟨fun _ _ hij => rank_det_grid_mono a b _ hij, rank_det_grid_zero a b _,
      rank_det_grid_end hab (Nat.succ_pos n)⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (((b : ℝ) - a) / ε)
    filter_upwards [eventually_ge_atTop N] with n hn i
    rw [rank_det_grid_span hab (Nat.succ_pos n)]
    have hi : ((i.succ.val : ℕ) : ℝ) - (i.castSucc.val : ℕ) = 1 := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    rw [hi, mul_one]
    apply (div_le_iff₀ (by positivity)).mpr
    have hN' : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    exact ((div_lt_iff₀ hε).mp hN).le.trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hN' hε.le)

theorem rank_det_grid_refine {a b : ℝ≥0} (hab : a ≤ b) {m n i j : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    rankDetGrid (rankDetGrid a b m i) (rankDetGrid a b m (i + 1)) n j =
      rankDetGrid a b (m * n) (j + n * i) := by
  have hmn : (rankDetGrid a b m i : ℝ≥0) ≤ rankDetGrid a b m (i + 1) :=
    rank_det_grid_mono a b m (Nat.le_succ i)
  apply NNReal.coe_injective
  have hspan := rank_det_grid_span hab hm (i := i) (j := i + 1)
  simp only [rankDetGrid, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_sub hab, Nat.cast_add, Nat.cast_one] at hspan
  change ((rankDetGrid a b m i +
    (rankDetGrid a b m (i + 1) - rankDetGrid a b m i) * (j : ℝ≥0) / (n : ℝ≥0) : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hmn]
  simp only [rankDetGrid, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_sub hab, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  rw [hspan]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

/-- Sums indexed by subinterval and local cell are sums on the combined grid. -/
theorem rank_det_grid_sum_refine {a b : ℝ≥0} (hab : a ≤ b) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (F : ℝ≥0 → ℝ≥0 → ℝ) :
    (∑ i : Fin m, ∑ j : Fin n,
      F (rankDetGrid (rankDetGrid a b m i) (rankDetGrid a b m (i.val + 1)) n j)
        (rankDetGrid (rankDetGrid a b m i) (rankDetGrid a b m (i.val + 1)) n (j.val + 1))) =
      ∑ u : Fin (m * n), F (rankDetGrid a b (m * n) u) (rankDetGrid a b (m * n) (u.val + 1)) := by
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv finProdFinEquiv
  intro ij
  rw [rank_det_grid_refine hab hm hn, rank_det_grid_refine hab hm hn]
  change F (rankDetGrid a b (m * n) (ij.2.val + n * ij.1.val))
      (rankDetGrid a b (m * n) (ij.2.val + 1 + n * ij.1.val)) =
    F (rankDetGrid a b (m * n) (ij.2.val + n * ij.1.val))
      (rankDetGrid a b (m * n) (ij.2.val + n * ij.1.val + 1))
  rw [Nat.add_right_comm ij.2.val]

/-- Telescoping differences on a grid, including a zero-cell grid. -/
theorem rank_det_grid_sum_sub {n : ℕ} (F : ℕ → ℝ) :
    (∑ i : Fin n, (F (i.val + 1) - F i)) = F n - F 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last] at *
    rw [ih]
    ring

end FPPFluctuations.Landscape.Rank
