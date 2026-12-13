module

public import FPPFluctuations.Landscape.Prereq.TASEP.Config.Coordinates
public import FPPFluctuations.Landscape.Prereq.TASEP.Boundary.Degree
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
import FPPFluctuations.Landscape.Prereq.TASEP.Boundary.Centers2
import FPPFluctuations.Landscape.Prereq.TASEP.Boundary.Solve

/-! MQR (2.14), including the explicit initial row used in (2.15) and (2.17). -/

public section

namespace FPPFluctuations.Landscape.TASEP

theorem phi_boundary_problem {N : ℕ} (y : Config N) (n j : Fin N) (_hjn : j ≤ n) :
    ∃! h : Fin (n.val - j.val + 1) → ℤ → ℝ,
      (∀ z, h (Fin.last _) z = (2 : ℝ) ^ (z - y.val j)) ∧
      (∀ l : Fin (n.val - j.val), h l.castSucc (y.val ⟨n.val - l.val, by omega⟩) = 0) ∧
      (∀ (l : Fin (n.val - j.val)) z,
        2 * h l.castSucc (z - 1) - h l.castSucc z = h l.succ z) ∧
      (∀ z, h 0 z = (2 : ℝ) ^ z * boundaryPolynomial
        ((Finset.Ioc j n).sort (· ≥ ·) |>.map y.val) (y.val j) z) := by
  rw [boundary_particle_centers_eq_ofFn]
  exact boundary_problem_ofFn (fun l : Fin (n.val - j.val) => y.val ⟨n.val - l.val, by omega⟩)
    (y.val j)

end FPPFluctuations.Landscape.TASEP
