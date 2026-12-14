module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
import FPPFluctuations.Landscape.Main.Rank.Square.Orthogonal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Orthogonality of predictable transforms on a finite deterministic grid (ls:616). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}

private theorem rank_partition_integral_predictable_mul [IsProbabilityMeasure P]
    (hX : Martingale X ℱ P) {s t : ℝ≥0} (hst : s ≤ t)
    {f : Ω → ℝ} (hf : StronglyMeasurable[ℱ s] f)
    (hprod : Integrable (fun w => f w * (X t w - X s w)) P) :
    ∫ w, f w * (X t w - X s w) ∂P = 0 := by
  have hinc : Integrable (X t - X s) P := (hX.integrable t).sub (hX.integrable s)
  change Integrable (f * (X t - X s)) P at hprod
  have hc : P[X t - X s | ℱ s] =ᵐ[P] 0 := by
    refine (condExp_sub (hX.integrable t) (hX.integrable s) _).trans ?_
    filter_upwards [hX.condExp_ae_eq hst, hX.condExp_ae_eq (le_refl s)] with w ht hs
    simp [Pi.sub_apply, ht, hs]
  calc
    _ = ∫ w, (P[f * (X t - X s) | ℱ s]) w ∂P := (integral_condExp (ℱ.le s)).symm
    _ = ∫ w, (0 : ℝ) ∂P := by
      apply integral_congr_ae
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hf hprod hinc, hc] with w hw hcw
      rw [hw, Pi.mul_apply, hcw, Pi.zero_apply, mul_zero]
    _ = 0 := integral_zero Ω ℝ

/-- The expected square of the transform is the sum of its diagonal terms. -/
theorem rank_partition_transform_orthogonal {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P) {n : ℕ} {u : Fin (n + 1) → ℝ≥0} (hu : Monotone u)
    (hval : ∀ i, MemLp (X (u i)) 4 P)
    (c : Fin n → Ω → ℝ) (hc : ∀ i, StronglyMeasurable[ℱ (u i.castSucc)] (c i))
    (hc4 : ∀ i, MemLp (c i) 4 P) :
    (∫ w, (∑ i : Fin n, c i w * (X (u i.succ) w - X (u i.castSucc) w)) ^ 2 ∂P)
      = ∑ i : Fin n, ∫ w, (c i w * (X (u i.succ) w - X (u i.castSucc) w)) ^ 2 ∂P := by
  classical
  let A (i : Fin n) (w : Ω) := c i w * (X (u i.succ) w - X (u i.castSucc) w)
  change (∫ w, (∑ i, A i w) ^ 2 ∂P) = ∑ i, ∫ w, (A i w) ^ 2 ∂P
  have hA (i : Fin n) : MemLp (A i) 2 P :=
    rank_square_memLp_mul (hc4 i) ((hval _).sub (hval _))
  have hprod (i j : Fin n) : Integrable (fun w => A i w * A j w) P :=
    rank_square_integrable_mul (hA i) (hA j)
  have hlt (i j : Fin n) (hij : i < j) : (∫ w, A i w * A j w ∂P) = 0 := by
    have htime : u i.succ ≤ u j.castSucc := hu (by simpa using Nat.succ_le_of_lt hij)
    have hstep (i : Fin n) : u i.castSucc ≤ u i.succ := hu (Fin.le_iff_val_le_val.mpr (Nat.le_succ i.val))
    have hi : StronglyMeasurable[ℱ (u j.castSucc)] (A i) :=
      ((hc i).mono (ℱ.mono ((hstep i).trans htime))).mul
        (((hX.stronglyMeasurable _).mono (ℱ.mono htime)).sub
          ((hX.stronglyMeasurable _).mono (ℱ.mono ((hstep i).trans htime))))
    have heq (w : Ω) : A i w * A j w =
        (A i w * c j w) * (X (u j.succ) w - X (u j.castSucc) w) := by
      exact (mul_assoc _ _ _).symm
    simp_rw [heq]
    apply rank_partition_integral_predictable_mul hX (hstep j) (hi.mul (hc j))
    simpa only [Pi.mul_apply, ← heq] using hprod i j
  have hne (i j : Fin n) (hij : i ≠ j) : (∫ w, A i w * A j w ∂P) = 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · simpa only [mul_comm] using hlt j i h
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hprod i j)]
    exact Finset.sum_eq_single i (fun j _ hj => hne i j (Ne.symm hj)) (by simp)
  · intro i _
    exact integrable_finsetSum _ (fun j _ => hprod i j)

end FPPFluctuations.Landscape.Rank
