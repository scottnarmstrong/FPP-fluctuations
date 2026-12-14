module

public import FPPFluctuations.Lattice.Strip.Defs
import FPPFluctuations.Lattice.Strip.PassageTime

/-! Finiteness of passage time across the strips of landscape.tex §7.1. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open CurvatureVariance FPPLattice
open scoped ENNReal

/-- The two sites on opposite faces of a strip of width at least two are connected. -/
theorem km4_strip_time_finite (w : Config 1) (u v : Vertex 1)
    (h : u.1 + 2 ≤ v.1) : stripTime u.1 v.1 w u v < (⊤ : ℝ≥0∞) := by
  have huv : u.1 ≤ v.1 := by omega
  exact stripTime_lt_top h w ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩

end FPPFluctuations.Landscape.Lattice
