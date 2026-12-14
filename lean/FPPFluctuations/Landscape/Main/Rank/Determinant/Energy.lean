module

public import FPPFluctuations.Landscape.Main.Rank.Square.FourthIncrements
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Common square energies for finite arrays of martingales. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The sum of squared entry increments across one cell. -/
noncomputable def rankDetCellEnergy [Fintype ι] (X : ι → ℝ≥0 → Ω → ℝ)
    (a b : ℝ≥0) (w : Ω) : ℝ :=
  ∑ e, (X e b w - X e a w) ^ 2

omit [MeasurableSpace Ω] in
theorem rank_det_cellEnergy_nonneg [Fintype ι] (X : ι → ℝ≥0 → Ω → ℝ)
    (a b : ℝ≥0) (w : Ω) : 0 ≤ rankDetCellEnergy X a b w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [MeasurableSpace Ω] in
theorem rank_det_cellEnergy_swap_bound [Fintype ι] (X : ι → ℝ≥0 → Ω → ℝ)
    (a b : ℝ≥0) (w : Ω) (i j k l : ι) :
    |(X i b w - X i a w) * (X j b w - X j a w) -
      (X k b w - X k a w) * (X l b w - X l a w)| ≤ 2 * rankDetCellEnergy X a b w := by
  let d e := X e b w - X e a w
  have hs (e : ι) : d e ^ 2 ≤ rankDetCellEnergy X a b w :=
    Finset.single_le_sum (fun (j : ι) _ => sq_nonneg (d j)) (Finset.mem_univ e)
  have hp (e f : ι) : |d e * d f| ≤ rankDetCellEnergy X a b w := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|d e| - |d f|), sq_abs (d e), sq_abs (d f), hs e, hs f]
  exact (abs_sub _ _).trans (by simpa only [two_mul] using add_le_add (hp i j) (hp k l))

/-- The total square energy of a finite array is uniformly bounded in second mean. -/
theorem rank_det_cellEnergy_uniform [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ e, Martingale (X e) ℱ P) (hcont : ∀ e w, Continuous (fun t => X e t w))
    (T : ℝ≥0) (hmax : ∀ e, MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X e t w|) 4 P) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (n : ℕ) (u : Fin (n + 1) → ℝ≥0),
      Monotone u → (∀ i, u i ≤ T) →
      MemLp (fun w => ∑ i : Fin n, rankDetCellEnergy X (u i.castSucc) (u i.succ) w) 2 P ∧
      eLpNorm (fun w => ∑ i : Fin n, rankDetCellEnergy X (u i.castSucc) (u i.succ) w) 2 P ≤ C := by
  have he (e : ι) := ae_of_all P (hcont e)
  choose C hC hbound using fun e => (rank_partition_squareEnergy P ℱ (X e)
    (hX e) (he e) T (hmax e)).1
  refine ⟨∑ e, C e, ?_, fun n u hu hb => ?_⟩
  · exact ENNReal.sum_lt_top.mpr fun e _ => hC e
  have hLp (e : ι) := rank_square_energy_memLp
    (fun i => rank_square_memLp_eval (hX e) (he e) (hmax e) (hb i))
  have hs : (fun w => ∑ i : Fin n, rankDetCellEnergy X (u i.castSucc) (u i.succ) w) =
      fun w => ∑ e, ∑ i : Fin n, (X e (u i.succ) w - X e (u i.castSucc) w) ^ 2 := by
    funext w
    exact Finset.sum_comm
  rw [hs]
  refine ⟨memLp_finsetSum _ fun e _ => hLp e, ?_⟩
  have hsum : eLpNorm (fun w => ∑ e, ∑ i : Fin n,
      (X e (u i.succ) w - X e (u i.castSucc) w) ^ 2) 2 P ≤
      ∑ e, eLpNorm (fun w => ∑ i : Fin n,
        (X e (u i.succ) w - X e (u i.castSucc) w) ^ 2) 2 P := by
    convert eLpNorm_sum_le (μ := P) (s := Finset.univ)
      (f := fun e w => ∑ i : Fin n, (X e (u i.succ) w - X e (u i.castSucc) w) ^ 2)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) using 2
    funext w
    rw [Finset.sum_apply]
  exact hsum.trans (Finset.sum_le_sum fun e _ => hbound e n u hu hb)

end FPPFluctuations.Landscape.Rank
