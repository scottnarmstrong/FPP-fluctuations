module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedge
import FPPFluctuations.Landscape.Main.Single.Output.Output
import FPPFluctuations.Landscape.Main.Transition.Stop.StopTime

/-! The measurable locus of uniform parabolic bounds and its measure (ls:237–242, 713). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- Fields for which every positive-time profile through the cap lies under a common parabola. -/
def boundedEvolution (f : FiniteWedge) (c T : ℝ) : Set Field :=
  {K | ∃ M : ℝ, ∀ (t : ℝ) (ht : 0 < t), t ≤ T →
    ∀ x, evolveWedge K f 0 t ht x ≤ M - c * x ^ 2}

private theorem boundedEvolution_eq_rat_tests (f : FiniteWedge) (c T : ℝ) :
    boundedEvolution f c T =
      ⋃ (n : ℤ), ⋂ (q : {q : ℚ // 0 < (q : ℝ)}) (_ : (q.val : ℝ) ≤ T) (x : ℚ),
        {K : Field | evolveWedge K f 0 q.val q.property x + c * (x : ℝ) ^ 2 ≤ (n : ℝ)} := by
  ext K
  simp only [boundedEvolution, mem_ofPred_eq, mem_iUnion, mem_iInter]
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_int_gt M
    exact ⟨n, fun q hqT x => (le_sub_iff_add_le.mp (hM q.val q.property hqT x)).trans hn.le⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, fun t ht htT x => ?_⟩
    by_contra! h
    obtain ⟨q, hq, hqt, y, hy⟩ := exists_rat_lt_of_stop_crossing K f c n ht x
      (sub_lt_iff_lt_add.mp h)
    exact hy.not_ge (hn ⟨q, hq⟩ (hqt.le.trans htT) y)

theorem measurableSet_boundedEvolution (f : FiniteWedge) (c T : ℝ) :
    MeasurableSet (boundedEvolution f c T) := by
  rw [boundedEvolution_eq_rat_tests f c T]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun x => ?_
  let t : Ioi (0 : ℝ) := ⟨q.val, q.property⟩
  have hcont : Continuous (fun K : Field => evolveWedge K f 0 q.val q.property x) :=
    (continuous_stop_wedge_eval f).comp
      (continuous_id.prodMk (continuous_const (y := (t, (x : ℝ)))))
  exact measurableSet_le (hcont.measurable.add measurable_const) measurable_const

private theorem wedgeBarrier_le_slope_one (f : FiniteWedge) :
    ∃ M : ℝ, ∀ x : ℝ, Single.wedgeBarrier f x ≤ ((M - 1 * x ^ 2 : ℝ) : EReal) := by
  classical
  let value (x : f.sites) := f.height x + (x : ℝ) ^ 2
  refine ⟨f.sites.attach.sup' (Finset.attach_nonempty_iff.mpr f.nonempty) value, fun x => ?_⟩
  by_cases hx : x ∈ f.sites
  · rw [Single.wedgeBarrier, dite_eq_left hx, EReal.coe_le_coe_iff, one_mul, le_sub_iff_add_le]
    exact Finset.le_sup' value (Finset.mem_attach f.sites ⟨x, hx⟩)
  · rw [Single.wedgeBarrier, dite_eq_right hx]
    exact bot_le

theorem ae_boundedEvolution (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (T : ℝ) (hT : 0 < T) :
    ∃ c : Ioi (0 : ℝ), ∀ᵐ K ∂(μ : Measure Field), K ∈ boundedEvolution f c T := by
  obtain ⟨M, hM⟩ := wedgeBarrier_le_slope_one f
  obtain ⟨b, C, hb, _, V, _, _, _, henv⟩ :=
    Single.exists_single_output_envelope μ hμ.2.2.2.1 1 T zero_lt_one hT
  refine ⟨⟨b, hb⟩, ?_⟩
  filter_upwards [henv] with K hK
  refine ⟨M + C * (1 + V K), fun t ht htT x => ?_⟩
  have h := hK t ht htT (Single.wedgeBarrier f) M hM x
  rwa [Single.forwardAction_wedgeBarrier, EReal.coe_le_coe_iff] at h

/-- The pullback of the field law to the locus of the uniform parabolic bound. -/
noncomputable def boundedEvolutionMeasure (μ : FieldLaw) (f : FiniteWedge) (c T : ℝ) :
    Measure (boundedEvolution f c T) :=
  (μ : Measure Field).comap Subtype.val

theorem map_boundedEvolutionMeasure (μ : FieldLaw) (f : FiniteWedge) (c T : ℝ) :
    (boundedEvolutionMeasure μ f c T).map Subtype.val =
      (μ : Measure Field).restrict (boundedEvolution f c T) :=
  _root_.map_comap_subtype_coe (measurableSet_boundedEvolution f c T) _

/-- On a full-measure locus the restricted field law recovers the original law. -/
theorem map_boundedEvolutionMeasure_of_ae (μ : FieldLaw) (f : FiniteWedge) (c T : ℝ)
    (h : ∀ᵐ K ∂(μ : Measure Field), K ∈ boundedEvolution f c T) :
    (boundedEvolutionMeasure μ f c T).map Subtype.val = (μ : Measure Field) := by
  rw [map_boundedEvolutionMeasure, Measure.restrict_eq_self_of_ae_mem h]

end FPPFluctuations.Landscape.Transition

end
