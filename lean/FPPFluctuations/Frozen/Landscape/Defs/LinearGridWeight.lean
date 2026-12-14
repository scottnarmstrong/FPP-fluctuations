module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The linear interpolation weight of one integer grid point
(landscape.tex line 121). -/
noncomputable def linearGridWeight (i : ℤ) (x : ℝ) : ℝ := max 0 (1 - |x - i|)

end FPPFluctuations.Landscape

end
