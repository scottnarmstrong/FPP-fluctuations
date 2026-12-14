module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import KPZDirectedLandscape.Fredholm.Hadamard.Bound
import Mathlib.Probability.Notation

/-! The uniform determinant bound and the factorization of the discount in eq:minors
(ls:600–607). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

/-- A common entry bound gives a common Hadamard bound on the determinant. -/
theorem rank_det_iSup_abs_le {ι : Type*} [Nonempty ι] {k : ℕ}
    (A : ι → Matrix (Fin k) (Fin k) ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ s i j, |A s i j| ≤ R) :
    (⨆ s, |(A s).det|) ≤ (Real.sqrt (k : ℝ) * R) ^ k := by
  refine ciSup_le fun s => ?_
  have hrow (i : Fin k) :
      Real.sqrt (∑ j, ‖A s i j‖ ^ 2) ≤ Real.sqrt (k : ℝ) * R := by
    rw [← Real.sqrt_sq hR, ← Real.sqrt_mul (Nat.cast_nonneg k)]
    apply Real.sqrt_le_sqrt
    calc
      (∑ j, ‖A s i j‖ ^ 2) ≤ ∑ _j : Fin k, R ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hA s i j) 2
      _ = (k : ℝ) * R ^ 2 := by simp
  calc
    |(A s).det| = ‖(A s).det‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∏ i, Real.sqrt (∑ j, ‖A s i j‖ ^ 2) :=
      KPZDirectedLandscape.Fredholm.norm_det_le_prod_row_norm (A s)
    _ ≤ ∏ _i : Fin k, (Real.sqrt (k : ℝ) * R) :=
      Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun i _ => hrow i)
    _ = (Real.sqrt (k : ℝ) * R) ^ k := by simp

/-- The entrywise exponential discount splits into row and column diagonal factors. -/
theorem rank_det_discount_eq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (lam nu : Fin k → ℝ) (t : ℝ) :
    (Matrix.of fun i j => Real.exp (-t * (lam i ^ 3 + nu j ^ 3) / 3) * A i j).det =
      Real.exp (-t / 3 * ∑ i, (lam i ^ 3 + nu i ^ 3)) * A.det := by
  let row : Fin k → ℝ := fun i => -t / 3 * lam i ^ 3
  let col : Fin k → ℝ := fun j => -t / 3 * nu j ^ 3
  have hmatrix :
      (Matrix.of fun i j => Real.exp (-t * (lam i ^ 3 + nu j ^ 3) / 3) * A i j) =
        Matrix.diagonal (fun i => Real.exp (row i)) * A *
          Matrix.diagonal (fun j => Real.exp (col j)) := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hsplit : -t * (lam i ^ 3 + nu j ^ 3) / 3 = row i + col j := by
      dsimp only [row, col]
      ring
    rw [hsplit, Real.exp_add, mul_right_comm]
  rw [hmatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    ← Real.exp_sum, ← Real.exp_sum, mul_right_comm, ← Real.exp_add, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  have hexponent : (∑ i, (row i + col i)) = ∑ i, -t / 3 * (lam i ^ 3 + nu i ^ 3) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (mul_add _ _ _).symm
  rw [hexponent]

end FPPFluctuations.Landscape.Rank
