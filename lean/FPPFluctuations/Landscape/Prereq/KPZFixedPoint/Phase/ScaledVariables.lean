module

public import FPPFluctuations.Landscape.Prereq.TASEP.Pack.Wedge
public import Mathlib.Data.PNat.Defs
public import Mathlib.Analysis.Real.Sqrt

/-! Physical spatial and height coordinates for the scaled MQR contour factors. -/

@[expose] public section

namespace FPPFluctuations.Landscape.KPZFixedPoint

/-- Position difference on the spatial mesh of width `ε / 2`. -/
noncomputable def airySpatialCoord (ε : TASEP.Positive) (y p : ℤ) : ℝ :=
  ε.val * ((p - y : ℤ) : ℝ) / 2

/-- Height difference on the mesh of width `√ε`, with the time drift removed. -/
noncomputable def airyHeightCoord (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ) : ℝ :=
  Real.sqrt ε.val * (2 * (n.val : ℝ) + ((p - y : ℤ) : ℝ) -
    r.val / (ε.val * Real.sqrt ε.val))

end FPPFluctuations.Landscape.KPZFixedPoint
