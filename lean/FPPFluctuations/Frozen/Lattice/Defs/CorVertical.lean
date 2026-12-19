module

public import CurvatureVariance.Statements.Space.Point
public import FPPFluctuations.Frozen.Lattice.Defs.CorVtx

/-! The vertical cost `μ(e₂)` in a corridor chart (corridors.tex, lines 94 and 563). -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- `μ(e₂)` (`\mt`, corridors.tex l.94) in chart `k`: the norm of the physical vector
corresponding to the chart step `(0, 1)` (Cor oblique, l.563). For `k = 0`,
`corVtx 0 0 1 = (0, 1)`, so this is `μ(e₂)`. -/
@[expose] noncomputable def corVertical (μ : PtNorm 1) (k : ℤ) : ℝ :=
  μ.1 (point (corVtx k 0 1))

end FPPLattice

end
