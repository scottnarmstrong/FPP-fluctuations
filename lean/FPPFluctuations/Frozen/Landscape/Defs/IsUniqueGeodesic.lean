module

public import KPZDirectedLandscape.Frozen.Defs.FieldAt

/-! Landscape campaign frozen definition (D-32, landscape.tex Corollary 10.2). -/

@[expose] public section

open Set KPZDirectedLandscape

namespace FPPFluctuations.Landscape

/-- `π` is the unique landscape geodesic from `(x,s)` to `(y,t)` for the
field `K`: continuous on `[s,t]`, with the given endpoints, and at each intermediate time
`π r` is the only point at which the two-step sum attains `K(x,s;y,t)`. -/
def IsUniqueGeodesic (K : Field) (x s y t : ℝ) (hst : s < t) (π : ℝ → ℝ) : Prop :=
  ContinuousOn π (Icc s t) ∧ π s = x ∧ π t = y ∧
    ∀ (r : ℝ) (hr : r ∈ Ioo s t) (z : ℝ),
      fieldAt K s t hst x y = fieldAt K s r hr.1 x z + fieldAt K r t hr.2 z y ↔ z = π r

end FPPFluctuations.Landscape

end
