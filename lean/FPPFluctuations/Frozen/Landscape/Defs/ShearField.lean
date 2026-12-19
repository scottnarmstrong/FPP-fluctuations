module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Tactic.FunProp
public import KPZDirectedLandscape.Frozen.Defs.Field

/-! Landscape campaign frozen definition (D-32, landscape.tex Corollary 10.3). -/

@[expose] public section

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape

/-- The shear `𝓛_c` of `eq:shear` (landscape.tex line 1145):
`𝓛_c(x,s;y,t) = 𝓛(x+cs,s;y+ct,t) + 2c(y-x) + c²(t-s)`. -/
def shearField (c : ℝ) (K : Field) : Field :=
  K.comp ⟨fun z => ⟨(z.1.1 + c * z.1.2.1, z.1.2.1, z.1.2.2.1 + c * z.1.2.2.2, z.1.2.2.2), z.2⟩,
      by fun_prop⟩ +
    ⟨fun z => 2 * c * (z.1.2.2.1 - z.1.1) + c ^ 2 * (z.1.2.2.2 - z.1.2.1), by fun_prop⟩

end FPPFluctuations.Landscape

end
