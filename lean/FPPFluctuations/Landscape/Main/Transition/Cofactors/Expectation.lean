module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Notation
import FPPFluctuations.Landscape.Main.Transition.Cofactors.Expansion

/-! Integrating the complementary-minor expansion in ls:727. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

/-- Adding a deterministic matrix preserves expectation of the determinant
once the expectations of all square minors agree (ls:727). -/
theorem integral_det_add_of_integral_minors {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}
    (A : Ω → Matrix (Fin k) (Fin k) ℝ) (A₀ H : Matrix (Fin k) (Fin k) ℝ)
    (hminor : ∀ (r : ℕ) (u v : Fin r ↪ Fin k),
      Integrable (fun ω => ((A ω).submatrix u v).det) P ∧
      (∫ ω, ((A ω).submatrix u v).det ∂P) = (A₀.submatrix u v).det) :
    Integrable (fun ω => (A ω + H).det) P ∧
      (∫ ω, (A ω + H).det ∂P) = (A₀ + H).det := by
  classical
  let term (s : Finset (Fin k)) (t : {t : Finset (Fin k) // t.card = s.card})
      (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
    cofactorCoefficient H s t.val t.property *
      (M.submatrix (cofactorEmbedding t.val t.property) (cofactorEmbedding s rfl)).det
  have hexpand (M : Matrix (Fin k) (Fin k) ℝ) : (M + H).det = ∑ s, ∑ t, term s t M :=
    det_add_eq_sum_complementary_minors M H
  have hterm (s : Finset (Fin k)) (t : {t : Finset (Fin k) // t.card = s.card}) :
      Integrable (fun ω => term s t (A ω)) P ∧
        (∫ ω, term s t (A ω) ∂P) = term s t A₀ := by
    obtain ⟨hint, hEq⟩ :=
      hminor s.card (cofactorEmbedding t.val t.property) (cofactorEmbedding s rfl)
    refine ⟨hint.const_mul _, ?_⟩
    dsimp only [term]
    rw [integral_const_mul, hEq]
  have hrow (s : Finset (Fin k)) : Integrable (fun ω => ∑ t, term s t (A ω)) P :=
    integrable_finsetSum _ fun t _ => (hterm s t).1
  have hdet : (fun ω => (A ω + H).det) = fun ω => ∑ s, ∑ t, term s t (A ω) :=
    funext fun ω => hexpand (A ω)
  rw [hdet, hexpand A₀]
  refine ⟨integrable_finsetSum _ fun s _ => hrow s, ?_⟩
  rw [integral_finsetSum _ fun s _ => hrow s]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun t _ => (hterm s t).1]
  exact Finset.sum_congr rfl fun t _ => (hterm s t).2

end FPPFluctuations.Landscape.Transition
