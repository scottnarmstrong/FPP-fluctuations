module

public import FPPFluctuations.Landscape.Main.Transition.Contour.Barrier
public import FPPFluctuations.Landscape.Main.Transition.Stop.EvolutionLocus
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedgeProfile
import FPPFluctuations.Landscape.Main.Transition.Stop.StopTime

/-! Reading out a finite wedge at zero and a continuous profile at positive times (ls:713–717). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- The initial wedge or its positive-time profile on the parabolically bounded locus. -/
noncomputable def profileAtBoundedTime (f : FiniteWedge) (T : ℝ) (c : Ioi (0 : ℝ))
    (K : boundedEvolution f c T) (t : Icc 0 T) : FiniteWedge ⊕ ParabolicBarrier :=
  if ht : 0 < t.val then
    .inr ⟨evolveWedgeProfile f 0 t.val ht K.val, by
      obtain ⟨M, hM⟩ := K.property
      exact ⟨M, c, c.property, hM t.val ht t.property.2⟩⟩
  else .inl f

theorem measurable_profileAtBoundedTime_pos (f : FiniteWedge) (T : ℝ)
    (c : Ioi (0 : ℝ)) :
    Measurable (fun p : boundedEvolution f c T × Ioc 0 T =>
      (⟨evolveWedgeProfile f 0 p.2.val p.2.property.1 p.1.val, by
        obtain ⟨M, hM⟩ := p.1.property
        exact ⟨M, c, c.property, hM p.2.val p.2.property.1 p.2.property.2⟩⟩ :
        ParabolicBarrier)) := by
  apply Measurable.subtype_mk
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  let input (p : (boundedEvolution f c T × Ioc 0 T) × ℝ) : Field × Ioi (0 : ℝ) × ℝ :=
    (p.1.1.val, ⟨p.1.2.val, p.1.2.property.1⟩, p.2)
  have hfield : Continuous (fun p : (boundedEvolution f c T × Ioc 0 T) × ℝ => p.1.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have htime : Continuous
      (fun p : (boundedEvolution f c T × Ioc 0 T) × ℝ =>
        (⟨p.1.2.val, p.1.2.property.1⟩ : Ioi (0 : ℝ))) :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).subtype_mk _
  have hinput : Continuous input := hfield.prodMk (htime.prodMk continuous_snd)
  exact (continuous_stop_wedge_eval f).comp hinput

end FPPFluctuations.Landscape.Transition

end
