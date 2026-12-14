module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Expansion of a determinant by the set of columns chosen from its increment. -/

open scoped BigOperators

namespace FPPFluctuations.Landscape.Rank

@[expose] public section

/-- Use the columns of `B` on `S` and those of `A` on its complement. -/
def rankDetMixed {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) (S : Finset (Fin k)) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => if j ∈ S then B i j else A i j

/-- The determinant of a sum expanded over every choice of increment columns. -/
theorem rank_det_add_eq_sum_mixed {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    (A + B).det = ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, (rankDetMixed A B S).det := by
  simp only [Matrix.det_apply, Matrix.add_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [add_comm (A (σ _) _) (B (σ _) _)]
  rw [Finset.prod_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  have hin : (Finset.univ.filter fun j => j ∈ S) = S := by simp
  have hout : (Finset.univ.filter fun j => j ∉ S) = Finset.univ \ S := by
    ext j
    simp
  simp only [rankDetMixed, Matrix.of_apply, Finset.prod_ite, hin, hout]

end

end FPPFluctuations.Landscape.Rank
