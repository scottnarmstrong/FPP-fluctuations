module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Topology.Order.Compact

/-! Fourth moments and orthogonality of the discrete martingale transform used at ls:616. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

omit m in
/-- The compact-interval supremum bounds every evaluation on continuous paths. -/
theorem rank_square_abs_le_max (w : Ω) (hw : Continuous (fun t => X t w))
    {t : ℝ≥0} (ht : t ≤ T) :
    |X t w| ≤ ⨆ s : Icc (0 : ℝ≥0) T, |X s w| := by
  refine le_ciSup (f := fun s : Icc (0 : ℝ≥0) T => |X s w|) ?_ ⟨t, bot_le, ht⟩
  have hc : IsCompact ((fun s : ℝ≥0 => |X s w|) '' Icc 0 T) :=
    isCompact_Icc.image hw.abs
  exact hc.bddAbove.mono (by rintro _ ⟨s, rfl⟩; exact ⟨s, s.property, rfl⟩)

/-- Each deterministic evaluation up to the terminal time is in (L^4). -/
theorem rank_square_memLp_eval (hX : Martingale X ℱ P)
    (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hmax : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X t w|) 4 P)
    {t : ℝ≥0} (ht : t ≤ T) : MemLp (X t) 4 P := by
  refine hmax.of_le_mul (c := 1) (hX.integrable t).aestronglyMeasurable ?_
  filter_upwards [hcont] with w hw
  simpa only [one_mul, Real.norm_eq_abs] using
    (rank_square_abs_le_max w hw ht).trans (le_abs_self _)

private instance rank_square_holder_four : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 where
  inv_add_inv_eq_inv := by
    have h : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ / 2 := by
      rw [div_eq_mul_inv, ← ENNReal.mul_inv] <;> norm_num
    rw [h, ENNReal.add_halves]

private instance rank_square_holder_two : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 where
  inv_add_inv_eq_inv := by
    rw [inv_one, ENNReal.inv_two_add_inv_two]

theorem rank_square_memLp_mul {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun w => f w * g w) 2 P :=
  hf.fun_mul hg

theorem rank_square_integrable_mul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun w => f w * g w) P :=
  memLp_one_iff_integrable.mp (hf.fun_mul hg)

private theorem rank_square_integral_predictable_mul [IsProbabilityMeasure P]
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
theorem rank_square_transform_integral [IsProbabilityMeasure P]
    (hX : Martingale X ℱ P) {n : ℕ} {u : Fin (n + 1) → ℝ≥0} (hu : Monotone u)
    (hval : ∀ i, MemLp (X (u i)) 4 P) :
    (∫ w, (∑ i : Fin n, X (u i.castSucc) w * (X (u i.succ) w - X (u i.castSucc) w)) ^ 2 ∂P)
      = ∑ i : Fin n, ∫ w, (X (u i.castSucc) w * (X (u i.succ) w - X (u i.castSucc) w)) ^ 2 ∂P := by
  classical
  let A (i : Fin n) (w : Ω) := X (u i.castSucc) w * (X (u i.succ) w - X (u i.castSucc) w)
  change (∫ w, (∑ i, A i w) ^ 2 ∂P) = ∑ i, ∫ w, (A i w) ^ 2 ∂P
  have hA (i : Fin n) : MemLp (A i) 2 P :=
    rank_square_memLp_mul (hval _) ((hval _).sub (hval _))
  have hprod (i j : Fin n) : Integrable (fun w => A i w * A j w) P :=
    rank_square_integrable_mul (hA i) (hA j)
  have hlt (i j : Fin n) (hij : i < j) : (∫ w, A i w * A j w ∂P) = 0 := by
    have htime : u i.succ ≤ u j.castSucc := hu (by simpa using Nat.succ_le_of_lt hij)
    have hstep (i : Fin n) : u i.castSucc ≤ u i.succ := hu (Fin.le_iff_val_le_val.mpr (Nat.le_succ i.val))
    have hi : StronglyMeasurable[ℱ (u j.castSucc)] (A i) :=
      ((hX.stronglyMeasurable _).mono (ℱ.mono ((hstep i).trans htime))).mul
        (((hX.stronglyMeasurable _).mono (ℱ.mono htime)).sub
          ((hX.stronglyMeasurable _).mono (ℱ.mono ((hstep i).trans htime))))
    have heq (w : Ω) : A i w * A j w =
        (A i w * X (u j.castSucc) w) * (X (u j.succ) w - X (u j.castSucc) w) := by
      exact (mul_assoc _ _ _).symm
    simp_rw [heq]
    apply rank_square_integral_predictable_mul hX (hstep j) (hi.mul (hX.stronglyMeasurable _))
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
