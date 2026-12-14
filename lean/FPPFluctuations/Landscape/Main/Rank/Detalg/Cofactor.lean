module

public import FPPFluctuations.Landscape.Main.Rank.Expand.Multilinear
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Probability.Notation

/-! The cofactor coefficient for one increment column in the expansion used at ls:618. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

/-- Replacing column `j` pairs the new column with row `j` of the adjugate. -/
theorem rank_det_mixed_singleton_eq_sum_cofactor {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    (rankDetMixed A B {j}).det = ∑ i : Fin k, A.adjugate j i * B i j := by
  have hmixed : rankDetMixed A B {j} = A.updateCol j (fun i => B i j) := by
    ext i l
    by_cases h : l = j
    · subst l
      simp only [rankDetMixed, Matrix.of_apply, Finset.mem_singleton_self, ite_true,
        Matrix.updateCol_self]
    · simp only [rankDetMixed, Matrix.of_apply, Finset.mem_singleton, h, ite_false,
        Matrix.updateCol_ne h]
  rw [hmixed, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

end FPPFluctuations.Landscape.Rank
