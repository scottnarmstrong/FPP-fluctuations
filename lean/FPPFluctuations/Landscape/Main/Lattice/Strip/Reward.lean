module

public import FPPFluctuations.Frozen.Landscape.Defs.LatticeReward
public import FPPFluctuations.Lattice.Strip.Defs
import FPPFluctuations.Landscape.Main.Lattice.Point.Finiteness
import FPPFluctuations.Lattice.Strip.Fields
import FPPFluctuations.Lattice.Strip.PassageTime

/-! The strip reward of landscape.tex, line 897. On its domain the strip cost is finite. -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory CurvatureVariance FPPLattice
open scoped ENNReal

/-- Replace unrestricted passage time by passage time within the two face columns. -/
noncomputable def stripReward (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (w : Config 1) (u v : Vertex 1) (_h : u.1 + 2 ≤ v.1) : ℝ :=
  (tangentCost g θ (v - u) - (stripTime u.1 v.1 w u v).toReal) /
    (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))

theorem km4_measurable_stripReward (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (u v : Vertex 1) (h : u.1 + 2 ≤ v.1) :
    Measurable (fun w => stripReward n g θ U w u v h) := by
  exact (measurable_const.sub ((measurable_stripTime _ _ _ _).ennreal_toReal)).div_const _

theorem km4_abs_stripReward_sub (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (w : Config 1) (u v : Vertex 1) (h : u.1 + 2 ≤ v.1) :
    |stripReward n g θ U w u v h - latticeReward n g θ U w u v| =
      ((stripTime u.1 v.1 w u v).toReal - (passageTime w u v : ℝ)) /
        (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hle : (passageTime w u v : ℝ) ≤ (stripTime u.1 v.1 w u v).toReal := by
    exact ENNReal.toReal_mono (km4_strip_time_finite w u v h).ne
      (passageTime_le_stripTime _ _ _ _ _)
  have hden : 0 < U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
    mul_pos U.height_pos (Real.rpow_pos_of_pos (by positivity) _)
  rw [stripReward, latticeReward, ← sub_div, abs_div, abs_of_pos hden]
  congr 1
  rw [show tangentCost g θ (v - u) - (stripTime u.1 v.1 w u v).toReal -
      (tangentCost g θ (v - u) - (passageTime w u v : ℝ)) =
        -((stripTime u.1 v.1 w u v).toReal - (passageTime w u v : ℝ)) by ring,
    abs_neg, abs_of_nonneg (sub_nonneg.mpr hle)]

end FPPFluctuations.Landscape.Lattice
