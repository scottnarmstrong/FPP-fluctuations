module

public import FPPFluctuations.Landscape.Main.Transition.Extend.RealAxis
public import FPPFluctuations.Landscape.Main.Transition.Stop.StopTime
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedgeProfile
import FPPFluctuations.Landscape.Main.Transition.Extend.GraphLimit
import FPPFluctuations.Landscape.Main.Transition.Tail.WedgeAnalytic
import FPPFluctuations.Landscape.Main.Rank.Step.TestIdentities
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# The stopped barrier

The profile at the capped parabola crossing, the remaining time, and the joint
measurability of the stopped transform (landscape.tex lines 713–724).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private theorem stopped_insert_bddBelow (K : Field) (f : FiniteWedge) (c D T : ℝ) :
    BddBelow (insert T {t | ∃ ht : 0 < t, t ≤ T ∧
      ∃ x, D < evolveWedge K f 0 t ht x + c * x ^ 2}) := by
  refine ⟨min 0 T, ?_⟩
  rintro t (rfl | ⟨ht, _, _⟩)
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans ht.le

private theorem stopped_parabolaStop_le_cap (K : Field) (f : FiniteWedge) (c D T : ℝ) :
    parabolaStop K f c D T ≤ T :=
  csInf_le (stopped_insert_bddBelow K f c D T) (mem_insert _ _)

/-- At a positive capped crossing time the profile has not overshot the parabola. -/
theorem parabolaStop_below_parabola (K : Field) (f : FiniteWedge) (c D T : ℝ)
    (ht : 0 < parabolaStop K f c D T) (x : ℝ) :
    evolveWedge K f 0 _ ht x ≤ D - c * x ^ 2 := by
  by_contra! h
  obtain ⟨q, hq, hqt, y, hy⟩ := exists_rat_lt_of_stop_crossing K f c D ht x
    (sub_lt_iff_lt_add.mp h)
  have hmem : (q : ℝ) ∈ insert T {t | ∃ ht : 0 < t, t ≤ T ∧
      ∃ x, D < evolveWedge K f 0 t ht x + c * x ^ 2} :=
    mem_insert_of_mem _ ⟨hq, hqt.le.trans (stopped_parabolaStop_le_cap K f c D T), y, hy⟩
  exact hqt.not_ge (csInf_le (stopped_insert_bddBelow K f c D T) hmem)

/-- The profile at the stop, as a parabolic barrier; the initial wedge if the stop is zero. -/
@[expose] noncomputable def stoppedBarrier (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (D T : ℝ)
    (K : Field) : FiniteWedge ⊕ ParabolicBarrier :=
  if ht : 0 < parabolaStop K f c D T then
    .inr ⟨evolveWedgeProfile f 0 _ ht K, ⟨D, c, c.2, parabolaStop_below_parabola K f c D T ht⟩⟩
  else .inl f

/-- The remaining time `T + η - σ ≥ η` after the stop. -/
@[expose] noncomputable def stopRemaining (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (D T η : ℝ)
    (hT : 0 < T) (hη : 0 < η) (K : Field) : Set.Ioi (0 : ℝ) :=
  ⟨T + η - parabolaStop K f c D T,
    mem_Ioi.mpr (by linarith [(parabolaStop_mem_Icc K f c D T hT).2])⟩

theorem stopRemaining_coe (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (D T η : ℝ)
    (hT : 0 < T) (hη : 0 < η) (K : Field) :
    (stopRemaining f c D T η hT hη K : ℝ) = T + η - parabolaStop K f c D T := rfl

theorem le_stopRemaining (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (D T η : ℝ)
    (hT : 0 < T) (hη : 0 < η) (K : Field) :
    η ≤ (stopRemaining f c D T η hT hη K : ℝ) := by
  rw [stopRemaining_coe]
  linarith [(parabolaStop_mem_Icc K f c D T hT).2]

theorem stoppedBarrier_of_pos {f : FiniteWedge} {c : Set.Ioi (0 : ℝ)} {D T : ℝ} {K : Field}
    (ht : 0 < parabolaStop K f c D T) :
    stoppedBarrier f c D T K =
      .inr ⟨evolveWedgeProfile f 0 _ ht K, ⟨D, c, c.2, parabolaStop_below_parabola K f c D T ht⟩⟩ :=
  dite_eq_left ht

theorem stoppedBarrier_of_not_pos {f : FiniteWedge} {c : Set.Ioi (0 : ℝ)} {D T : ℝ} {K : Field}
    (ht : ¬ 0 < parabolaStop K f c D T) : stoppedBarrier f c D T K = .inl f :=
  dite_eq_right ht

/-- At real parameters the stopped transform is the real rank test of the stopped profile. -/
theorem barrierTransform_stoppedBarrier_at_real (f : FiniteWedge) (c : Set.Ioi (0 : ℝ))
    (D T : ℝ) (K : Field) (lam mu : Ioi (0 : ℝ)) :
    barrierTransform (stoppedBarrier f c D T K)
        ⟨((lam : ℝ) : ℂ), lam.property⟩ ⟨((mu : ℝ) : ℂ), mu.property⟩ =
      (((if ht : 0 < parabolaStop K f c D T then
          (Rank.rankProfileTest lam mu (evolveWedgeProfile f 0 _ ht K)).toReal
        else (Rank.rankGridTest lam mu f.sites f.height).toReal : ℝ)) : ℂ) := by
  by_cases ht : 0 < parabolaStop K f c D T
  · rw [stoppedBarrier_of_pos ht, dite_eq_left ht]
    exact profileTransform_eq_rankProfileTest_at_real _ lam mu
  · rw [stoppedBarrier_of_not_pos ht, dite_eq_right ht]
    exact Rank.rank_wedgeTransform_eq_gridTest f lam mu

/-! ### Joint measurability -/

private theorem stopped_continuous_of_halfPlaneHolomorphic {g : RightHalfPlane → ℂ}
    (hg : halfPlaneHolomorphic g) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  obtain ⟨G, hG, he⟩ := hg z
  exact (hG.continuousAt.comp continuous_subtype_val.continuousAt).congr he

private theorem stopped_measurable_wedgeTransform (f : FiniteWedge) :
    Measurable (fun q : RightHalfPlane × RightHalfPlane => wedgeTransform f q.1 q.2) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun l m => wedgeTransform f l m)
    (fun m => stopped_continuous_of_halfPlaneHolomorphic
      (wedgeTransform_tail_holomorphic f m m).1)
    (fun l => (stopped_continuous_of_halfPlaneHolomorphic
      (wedgeTransform_tail_holomorphic f l l).2).measurable)

/-- A positive time equal to the stop when the stop is positive. -/
private noncomputable def stoppedAuxTime (f : FiniteWedge) (c D T : ℝ) (K : Field) :
    Ioi (0 : ℝ) :=
  ⟨if 0 < parabolaStop K f c D T then parabolaStop K f c D T else 1, by
    split_ifs with h
    · exact h
    · exact one_pos⟩

private theorem measurable_stoppedAuxTime (f : FiniteWedge) (c D T : ℝ) :
    Measurable (stoppedAuxTime f c D T) :=
  (Measurable.ite (measurableSet_lt measurable_const (measurable_parabolaStop f c D T))
    (measurable_parabolaStop f c D T) measurable_const).subtype_mk

private theorem measurable_stoppedAuxProfile (f : FiniteWedge) (c D T : ℝ) :
    Measurable (fun K : Field =>
      evolveWedgeProfile f 0 _ (stoppedAuxTime f c D T K).property K) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro y
  let u : Ioi (0 : ℝ) → Field → ℝ := fun t K => evolveWedge K f 0 t.val t.property y
  have hu : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun K => (continuous_stop_wedge_eval f).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (fun t => ((continuous_stop_wedge_eval f).comp
        (continuous_id.prodMk (continuous_const (y := (t, y))))).measurable)
  exact hu.comp ((measurable_stoppedAuxTime f c D T).prodMk measurable_id)

/-- A total parabolic barrier agreeing with the stopped profile at a positive stop. -/
private noncomputable def stoppedAuxBarrier (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (D T : ℝ)
    (K : Field) : ParabolicBarrier :=
  if ht : 0 < parabolaStop K f c D T then
    ⟨evolveWedgeProfile f 0 _ ht K, ⟨D, c, c.2, parabolaStop_below_parabola K f c D T ht⟩⟩
  else ⟨⟨fun x => -x ^ 2, by fun_prop⟩, ⟨0, 1, one_pos, fun x => by simp⟩⟩

private theorem measurable_stoppedAuxBarrier (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (D T : ℝ) :
    Measurable (stoppedAuxBarrier f c D T) := by
  have hval : (fun K => (stoppedAuxBarrier f c D T K).val) = fun K =>
      if 0 < parabolaStop K f c D T then
        evolveWedgeProfile f 0 _ (stoppedAuxTime f c D T K).property K
      else (⟨fun x => -x ^ 2, by fun_prop⟩ : C(ℝ, ℝ)) := by
    funext K
    by_cases ht : 0 < parabolaStop K f c D T
    · have htime : stoppedAuxTime f c D T K = ⟨_, ht⟩ := Subtype.ext (ite_eq_left ht)
      simp only [stoppedAuxBarrier, dite_eq_left ht, ite_eq_left ht, htime]
    · simp only [stoppedAuxBarrier, dite_eq_right ht, ite_eq_right ht]
  have hm : Measurable (fun K => (stoppedAuxBarrier f c D T K).val) := by
    rw [hval]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_parabolaStop f c D T))
      (measurable_stoppedAuxProfile f c D T) measurable_const
  exact hm.subtype_mk

theorem measurable_stoppedBarrierTransform (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (D T : ℝ)
    (_hT : 0 < T) :
    Measurable (fun p : Field × RightHalfPlane × RightHalfPlane =>
      barrierTransform (stoppedBarrier f c D T p.1) p.2.1 p.2.2) := by
  have heq : (fun p : Field × RightHalfPlane × RightHalfPlane =>
      barrierTransform (stoppedBarrier f c D T p.1) p.2.1 p.2.2) = fun p =>
      if 0 < parabolaStop p.1 f c D T then
        profileTransform (stoppedAuxBarrier f c D T p.1) p.2.1 p.2.2
      else wedgeTransform f p.2.1 p.2.2 := by
    funext p
    by_cases ht : 0 < parabolaStop p.1 f c D T
    · rw [stoppedBarrier_of_pos ht, ite_eq_left ht, stoppedAuxBarrier, dite_eq_left ht]
      rfl
    · rw [stoppedBarrier_of_not_pos ht, ite_eq_right ht]
      rfl
  rw [heq]
  exact Measurable.ite
    (measurableSet_lt measurable_const ((measurable_parabolaStop f c D T).comp measurable_fst))
    (measurable_profileTransform.comp
      (((measurable_stoppedAuxBarrier f c D T).comp measurable_fst).prodMk measurable_snd))
    ((stopped_measurable_wedgeTransform f).comp measurable_snd)

end FPPFluctuations.Landscape.Transition
