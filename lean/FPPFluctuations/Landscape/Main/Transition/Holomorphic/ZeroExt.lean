module

public import FPPFluctuations.Landscape.Main.Transition.Window.WindowAnalytic
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Zero extension of functions on the right half-plane, and `halfPlaneHolomorphic` as complex
differentiability of the zero extension on the open set `{z | 0 < z.re}`. -/

public section

open Filter Set
open scoped Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- Extend a function on the right half-plane by zero to all of `ℂ`. -/
@[expose] noncomputable def rightHalfPlaneZeroExt (f : RightHalfPlane → ℂ) (z : ℂ) : ℂ :=
  if hz : 0 < z.re then f ⟨z, hz⟩ else 0

theorem rightHalfPlaneZeroExt_coe (f : RightHalfPlane → ℂ) (z : RightHalfPlane) :
    rightHalfPlaneZeroExt f z = f z := dite_eq_left z.property

theorem rightHalfPlaneZeroExt_of_re_pos (f : RightHalfPlane → ℂ) {z : ℂ} (hz : 0 < z.re) :
    rightHalfPlaneZeroExt f z = f ⟨z, hz⟩ := dite_eq_left hz

/-- The carrier of the right half-plane is open in `ℂ`. -/
theorem isOpen_rightHalfPlane_carrier : IsOpen {z : ℂ | 0 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Holomorphy on the right half-plane is complex differentiability of the zero extension on the
open half-plane. -/
theorem halfPlaneHolomorphic_iff_differentiableOn_zeroExt (f : RightHalfPlane → ℂ) :
    halfPlaneHolomorphic f ↔
      DifferentiableOn ℂ (rightHalfPlaneZeroExt f) {z : ℂ | 0 < z.re} := by
  constructor
  · intro hf z hz
    obtain ⟨g, hg, he⟩ := hf ⟨z, hz⟩
    have hge : g =ᶠ[𝓝 ((⟨z, hz⟩ : RightHalfPlane) : ℂ)] rightHalfPlaneZeroExt f := by
      rw [← isOpen_rightHalfPlane_carrier.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨z, hz⟩,
        eventuallyEq_map]
      exact he.trans (Eventually.of_forall fun w => (rightHalfPlaneZeroExt_coe f w).symm)
    exact (hg.congr hge).differentiableAt.differentiableWithinAt
  · intro hd z
    exact ⟨_, hd.analyticOnNhd isOpen_rightHalfPlane_carrier z z.2,
      Eventually.of_forall fun w => rightHalfPlaneZeroExt_coe f w⟩

/-- The zero extension of a half-plane holomorphic function is analytic on the open half-plane. -/
theorem halfPlaneHolomorphic.analyticOnNhd_zeroExt {f : RightHalfPlane → ℂ}
    (hf : halfPlaneHolomorphic f) :
    AnalyticOnNhd ℂ (rightHalfPlaneZeroExt f) {z : ℂ | 0 < z.re} :=
  ((halfPlaneHolomorphic_iff_differentiableOn_zeroExt f).1 hf).analyticOnNhd
    isOpen_rightHalfPlane_carrier

end FPPFluctuations.Landscape.Transition

end
