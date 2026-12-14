module

public import FPPFluctuations.Landscape.Prereq.TASEP.Reverse.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import FPPFluctuations.Landscape.Prereq.TASEP.Boundary.Degree2

/-! Polynomial representatives for the normalized boundary modes in MQR (2.17). -/

public section

open scoped BigOperators Classical

namespace FPPFluctuations.Landscape.TASEP

theorem polyHit_weighted_boundary_mode_polynomial {N : ℕ} (y : Config N)
    (n j : Fin N) (x : ℤ) :
    ∃ p : Polynomial ℝ, ∀ z : ℤ,
      qPower (j.val + 1) x (y.val j) * boundaryPolynomial
        ((Finset.Ioc j n).sort (· ≥ ·) |>.map y.val) (y.val j) z = p.eval (z : ℝ) := by
  obtain ⟨p, _, hp⟩ :=
    boundaryPolynomial_degree ((Finset.Ioc j n).sort (· ≥ ·) |>.map y.val) (y.val j)
  refine ⟨Polynomial.C (qPower (j.val + 1) x (y.val j)) * p, fun z => ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C, hp]

end FPPFluctuations.Landscape.TASEP
