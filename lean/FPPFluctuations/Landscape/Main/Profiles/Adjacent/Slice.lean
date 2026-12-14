module

public import KPZDirectedLandscape.Frozen.Defs.Field
import Mathlib.Topology.CompactOpen

/-!
# Spatial slices at ordered time pairs

The slice of a field is continuous in the field for fixed endpoints, and in the
ordered pair of endpoints for a fixed field.
-/

public section

open scoped Topology

namespace FPPFluctuations.Landscape.Profiles

open KPZDirectedLandscape

/-- A fixed two-time spatial slice in the carrier of root increment independence. -/
@[expose] def profileSlice (s t : ℝ) (hst : s < t) (K : Field) : C(ℝ × ℝ, ℝ) :=
  K.comp ⟨fun z => ⟨(z.1, s, z.2, t), hst⟩, by fun_prop⟩

/-- At fixed times, taking a spatial slice is continuous in the field. -/
theorem continuous_profileSlice (s t : ℝ) (hst : s < t) :
    Continuous (profileSlice s t hst) :=
  ContinuousMap.continuous_precomp _

/-- For a fixed field, spatial slices vary continuously in the ordered time pair. -/
theorem continuous_profileSlice_endpoints (K : Field) :
    Continuous (fun p : {p : ℝ × ℝ // p.1 < p.2} =>
      profileSlice p.val.1 p.val.2 p.property K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let embed (q : {p : ℝ × ℝ // p.1 < p.2} × (ℝ × ℝ)) : R4up :=
    ⟨(q.2.1, q.1.val.1, q.2.2, q.1.val.2), q.1.property⟩
  have hembed : Continuous embed := by
    apply Continuous.subtype_mk
    change Continuous (fun q : {p : ℝ × ℝ // p.1 < p.2} × (ℝ × ℝ) =>
      (q.2.1, q.1.val.1, q.2.2, q.1.val.2))
    fun_prop
  exact K.continuous.comp hembed

end FPPFluctuations.Landscape.Profiles
