module

public import FPPFluctuations.Landscape.Prereq.TASEP.Schutz.Box
public import FPPFluctuations.Landscape.Prereq.TASEP.Initial.Determinant
public import FPPFluctuations.Landscape.Prereq.TASEP.Law.Defs
import FPPFluctuations.Landscape.Prereq.TASEP.Initial.Support2
import FPPFluctuations.Landscape.Prereq.TASEP.Law.Support

/-! A predecessor below the displacement box contributes zero on both sides.
Every predecessor still in the box is covered by the induction hypothesis. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.TASEP

theorem schutz_eq_of_coordinate_lt {N : ℕ} (y x : Config N) (i : Fin N)
    (hi : x.val i < y.val i) (t : ℝ≥0) : (law t y).real {x} = schutzDet t y x.val :=
  (law_real_singleton_eq_zero_of_lt t y x i hi).trans (schutzDet_eq_zero_of_lt t y x i hi).symm

theorem schutz_eq_at_predecessor {N : ℕ} (y x : Config N)
    (ih : ∀ z : Config N, schutzDisplacement y z < schutzDisplacement y x → ∀ t : ℝ≥0,
      (law t y).real {z} = schutzDet t y z.val)
    (i : Fin N) (hmoved : attemptLeft x i ≠ x) (t : ℝ≥0) :
    (law t y).real {attemptLeft x i} = schutzDet t y (attemptLeft x i).val := by
  by_cases hreach : ∀ j, y.val j ≤ (attemptLeft x i).val j
  · have hstep := schutz_displacement_attemptLeft_add_one y x i hmoved hreach
    exact ih (attemptLeft x i) (by omega) t
  · obtain ⟨j, hj⟩ := not_forall.mp hreach
    exact schutz_eq_of_coordinate_lt y (attemptLeft x i) j (lt_of_not_ge hj) t

end FPPFluctuations.Landscape.TASEP
