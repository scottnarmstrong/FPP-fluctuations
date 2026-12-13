module

public import FPPFluctuations.Landscape.Prereq.TASEP.Initial.Determinant
import FPPFluctuations.Landscape.Prereq.TASEP.FDiff.Time
import Mathlib.Probability.ConditionalProbability

/-! Continuity of the Schütz determinant up to and including zero time. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.TASEP

theorem continuous_schutzDet {N : ℕ} (y : Config N) (x : Fin N → ℤ) :
    Continuous (fun t : ℝ≥0 => schutzDet t y x) := by
  let A (t : ℝ≥0) : Matrix (Fin N) (Fin N) ℝ := fun i j =>
    schutzF ((i.val : ℤ) - j.val) t (x i.rev - y.val j.rev)
  change Continuous (fun t => (A t).det)
  simp_rw [Matrix.det_apply']
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ =>
      continuous_schutzF ((σ i).val - (i.val : ℤ)) (x (σ i).rev - y.val i.rev))

end FPPFluctuations.Landscape.TASEP
