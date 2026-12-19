module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Tactic.FunProp
public import KPZDirectedLandscape.Frozen.Defs.Field

/-! Landscape campaign frozen instance (D-32, landscape.tex Corollary 10.3). -/

@[expose] public section

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape

/-- `R4up` is open in `ℝ⁴`. It makes
`Field` second countable, which gives the weak topology on laws of pairs of fields. -/
@[instance] abbrev instLocallyCompactSpaceR4up : LocallyCompactSpace R4up :=
  (isOpen_lt (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ × ℝ => z.2.1)
    (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2)).locallyCompactSpace

end FPPFluctuations.Landscape

end
