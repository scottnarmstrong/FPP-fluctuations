module

public import FPPFluctuations.Landscape.Main.Transition.Contour.Barrier
public import FPPFluctuations.Landscape.Main.Transition.Window.WindowAnalytic
import FPPFluctuations.Landscape.Main.Transition.Tail.WindowBounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The series of spatial window increments and its separate holomorphy (ls:653–663). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- The extension is obtained by adding the successive spatial window increments. -/
@[expose] noncomputable def profileTransform (h : ParabolicBarrier) (lam mu : RightHalfPlane) : ℂ :=
  windowTransform h.val 0 lam mu + ∑' n : ℕ,
    (windowTransform h.val (n + 1) lam mu - windowTransform h.val n lam mu)

private theorem profileTransform_eq_nat_series (h : ParabolicBarrier) (lam mu : RightHalfPlane) :
    profileTransform h lam mu = windowTransform h.val (↑(0 : ℕ)) lam mu + ∑' n : ℕ,
      (windowTransform h.val (↑(n + 1)) lam mu - windowTransform h.val (↑n) lam mu) := by
  simp only [profileTransform, Nat.cast_zero, Nat.cast_add, Nat.cast_one]

/-- The window series telescopes to the limit of the integer-radius windows. -/
theorem tendsto_windowTransform_profileTransform (h : ParabolicBarrier) (lam mu : RightHalfPlane) :
    Tendsto (fun n : ℕ => windowTransform h.val n lam mu) atTop (𝓝 (profileTransform h lam mu)) := by
  obtain ⟨M, c, hc, hh⟩ := h.property
  obtain ⟨E, hE, hbound⟩ := norm_windowTransform_increment_le (M := M) hc
    {lam} {mu} isCompact_singleton isCompact_singleton
  let W (n : ℕ) := windowTransform h.val n lam mu
  have hs : Summable (fun n => W (n + 1) - W n) :=
    hE.of_norm_bounded fun n => by
      simpa only [W, Nat.cast_add, Nat.cast_one] using
        hbound h.val hh lam (mem_singleton _) mu (mem_singleton _) n
  have ht := tendsto_const_nhds (x := W 0) |>.add hs.hasSum.tendsto_sum_nat
  have hlim : Tendsto W atTop (𝓝 (W 0 + ∑' n, (W (n + 1) - W n))) := by
    refine ht.congr fun n => ?_
    rw [Finset.sum_range_sub, add_sub_cancel]
  simpa only [profileTransform, W, Nat.cast_zero, Nat.cast_add, Nat.cast_one] using hlim

private theorem isOpen_profile_right_half_plane : IsOpen {z : ℂ | 0 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private noncomputable def profileTiltExtension (f : RightHalfPlane → ℂ) (z : ℂ) : ℂ :=
  if hz : 0 < z.re then f ⟨z, hz⟩ else 0

private theorem profileTiltExtension_coe (f : RightHalfPlane → ℂ) (z : RightHalfPlane) :
    profileTiltExtension f z = f z := dite_eq_left z.property

private theorem analyticAt_profileTiltExtension {f : RightHalfPlane → ℂ}
    (hf : halfPlaneHolomorphic f) (z : RightHalfPlane) :
    AnalyticAt ℂ (profileTiltExtension f) (z : ℂ) := by
  obtain ⟨g, hg, he⟩ := hf z
  apply hg.congr
  rw [← isOpen_profile_right_half_plane.isOpenEmbedding_subtypeVal.map_nhds_eq z,
    eventuallyEq_map]
  exact he.trans (Eventually.of_forall fun w => (profileTiltExtension_coe f w).symm)

private theorem halfPlaneHolomorphic_profile_window_series
    (W : ℕ → RightHalfPlane → ℂ) (hW : ∀ n, halfPlaneHolomorphic (W n))
    (hbound : ∀ K : Set RightHalfPlane, IsCompact K →
      ∃ E : ℕ → ℝ, Summable E ∧
        ∀ z ∈ K, ∀ n, ‖W (n + 1) z - W n z‖ ≤ E n) :
    halfPlaneHolomorphic (fun z => W 0 z + ∑' n, (W (n + 1) z - W n z)) := by
  let : LocallyCompactSpace RightHalfPlane := isOpen_profile_right_half_plane.locallyCompactSpace
  intro z
  obtain ⟨K, hK, hzK⟩ := exists_compact_mem_nhds z
  obtain ⟨E, hE, hle⟩ := hbound K hK
  let V : Set ℂ := Subtype.val '' interior K
  have hV : IsOpen V := isOpen_profile_right_half_plane.isOpenMap_subtype_val _ isOpen_interior
  have hzV : (z : ℂ) ∈ V := ⟨z, mem_interior_iff_mem_nhds.mpr hzK, rfl⟩
  let F (n : ℕ) := profileTiltExtension (W n)
  have hd n : DifferentiableOn ℂ (F n) V := by
    rintro _ ⟨w, _, rfl⟩
    exact (analyticAt_profileTiltExtension (hW n) w).differentiableAt.differentiableWithinAt
  have hs : DifferentiableOn ℂ (fun w => ∑' n, (F (n + 1) w - F n w)) V := by
    refine Complex.differentiableOn_tsum_of_summable_norm hE (fun n => (hd (n + 1)).sub (hd n))
      hV ?_
    rintro n _ ⟨w, hw, rfl⟩
    simpa only [F, profileTiltExtension_coe] using hle w (interior_subset hw) n
  refine ⟨_, ((hd 0).add hs).analyticOnNhd hV _ hzV, Eventually.of_forall fun w => ?_⟩
  simp only [Pi.add_apply, F, profileTiltExtension_coe]

/-- The window extension is holomorphic in either tilt with the other fixed. -/
theorem profileTransform_halfPlaneHolomorphic (h : ParabolicBarrier) (lam mu : RightHalfPlane) :
    halfPlaneHolomorphic (fun z => profileTransform h z mu) ∧
      halfPlaneHolomorphic (profileTransform h lam) := by
  obtain ⟨M, c, hc, hh⟩ := h.property
  constructor
  · simp_rw [profileTransform_eq_nat_series]
    refine halfPlaneHolomorphic_profile_window_series (fun n z => windowTransform h.val n z mu)
      (fun n => (windowTransform_halfPlaneHolomorphic h.val n lam mu).1) ?_
    intro K hK
    obtain ⟨E, hE, he⟩ := norm_windowTransform_increment_le (M := M) hc
      K {mu} hK isCompact_singleton
    exact ⟨E, hE, fun z hz n => by
      simpa only [Nat.cast_add, Nat.cast_one] using he h.val hh z hz mu (mem_singleton _) n⟩
  · change halfPlaneHolomorphic (fun z => profileTransform h lam z)
    simp_rw [profileTransform_eq_nat_series]
    refine halfPlaneHolomorphic_profile_window_series (fun n z => windowTransform h.val n lam z)
      (fun n => (windowTransform_halfPlaneHolomorphic h.val n lam mu).2) ?_
    intro K hK
    obtain ⟨E, hE, he⟩ := norm_windowTransform_increment_le (M := M) hc
      {lam} K isCompact_singleton hK
    exact ⟨E, hE, fun z hz n => by
      simpa only [Nat.cast_add, Nat.cast_one] using he h.val hh lam (mem_singleton _) z hz n⟩

end FPPFluctuations.Landscape.Transition
