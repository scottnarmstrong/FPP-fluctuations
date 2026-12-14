module

public import Mathlib.Probability.Process.Stopping
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedge
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.Lattice

/-! The capped strict parabola crossing and its rational tests (ls:713–717). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- Finite-wedge evolution is jointly continuous in the field, positive time and site. -/
theorem continuous_stop_wedge_eval (f : FiniteWedge) :
    Continuous (fun p : Field × Ioi (0 : ℝ) × ℝ =>
      evolveWedge p.1 f 0 p.2.1.val p.2.1.property p.2.2) := by
  unfold evolveWedge
  refine Continuous.finset_sup'_apply _ fun x _ => continuous_const.add ?_
  have hpoint : Continuous (fun p : Field × Ioi (0 : ℝ) × ℝ =>
      (⟨((x : ℝ), 0, p.2.2, p.2.1.val), p.2.1.property⟩ : R4up)) :=
    (continuous_const.prodMk (continuous_const.prodMk
      ((continuous_snd.comp continuous_snd).prodMk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))).subtype_mk _
  have hopen : IsOpen {z : ℝ × ℝ × ℝ × ℝ | z.2.1 < z.2.2.2} :=
    isOpen_lt (continuous_fst.comp continuous_snd)
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  let _ : LocallyCompactSpace R4up := hopen.locallyCompactSpace
  exact continuous_fst.eval hpoint

private theorem continuous_stop_height (K : Field) (f : FiniteWedge) (c : ℝ) :
    Continuous (fun p : Ioi (0 : ℝ) × ℝ =>
      evolveWedge K f 0 p.1.val p.1.property p.2 + c * p.2 ^ 2) :=
  ((continuous_stop_wedge_eval f).comp (continuous_const.prodMk continuous_id)).add
    (continuous_const.mul (continuous_snd.pow 2))

/-- A strict crossing persists at a positive rational time strictly earlier and at a
rational site. The time can be chosen earlier even at the terminal endpoint. -/
theorem exists_rat_lt_of_stop_crossing (K : Field) (f : FiniteWedge) (c D : ℝ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (hx : D < evolveWedge K f 0 t ht x + c * x ^ 2) :
    ∃ (q : ℚ) (hq : 0 < (q : ℝ)), (q : ℝ) < t ∧
      ∃ y : ℚ, D < evolveWedge K f 0 q hq y + c * (y : ℝ) ^ 2 := by
  let height (p : Ioi (0 : ℝ) × ℝ) := evolveWedge K f 0 p.1.val p.1.property p.2 + c * p.2 ^ 2
  have htime : Continuous (fun u : Ioi (0 : ℝ) => height (u, x)) :=
    (continuous_stop_height K f c).comp (continuous_id.prodMk continuous_const)
  let U := (fun u : Ioi (0 : ℝ) => height (u, x)) ⁻¹' Ioi D
  have hopen : IsOpen (Subtype.val '' U : Set ℝ) :=
    isOpen_Ioi.isOpenMap_subtype_val U (isOpen_Ioi.preimage htime)
  have hmem : t ∈ (Subtype.val '' U : Set ℝ) := ⟨⟨t, ht⟩, hx, rfl⟩
  obtain ⟨l, r, htr, hin⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hmem)
  obtain ⟨q, hlq, hqt⟩ := exists_rat_btwn (max_lt ht htr.1)
  have hq : 0 < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlq
  obtain ⟨u, hu, heq⟩ := hin
    (show (q : ℝ) ∈ Ioo l r from ⟨(le_max_right 0 l).trans_lt hlq, hqt.trans htr.2⟩)
  have huq : u = (⟨(q : ℝ), hq⟩ : Ioi (0 : ℝ)) := Subtype.ext heq
  subst u
  have hspace : Continuous (fun y : ℝ => height (⟨(q : ℝ), hq⟩, y)) :=
    (continuous_stop_height K f c).comp (continuous_const.prodMk continuous_id)
  obtain ⟨y, hy⟩ := Rat.denseRange_cast.exists_mem_open
    (isOpen_Ioi.preimage hspace) ⟨x, hu⟩
  exact ⟨q, hq, hqt, y, hy⟩

/-- The infimum of strict crossing times with the terminal cap inserted. -/
noncomputable def parabolaStop (K : Field) (f : FiniteWedge) (c D T : ℝ) : ℝ :=
  sInf (insert T {t | ∃ ht : 0 < t, t ≤ T ∧
    ∃ x, D < evolveWedge K f 0 t ht x + c * x ^ 2})

private theorem stop_insert_bddBelow (K : Field) (f : FiniteWedge) (c D T : ℝ) :
    BddBelow (insert T {t | ∃ ht : 0 < t, t ≤ T ∧
      ∃ x, D < evolveWedge K f 0 t ht x + c * x ^ 2}) := by
  refine ⟨min 0 T, ?_⟩
  rintro t (rfl | ⟨ht, _, _⟩)
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans ht.le

private theorem parabolaStop_le_cap (K : Field) (f : FiniteWedge) (c D T : ℝ) :
    parabolaStop K f c D T ≤ T :=
  csInf_le (stop_insert_bddBelow K f c D T) (mem_insert _ _)

theorem parabolaStop_mem_Icc (K : Field) (f : FiniteWedge) (c D T : ℝ)
    (hT : 0 < T) : parabolaStop K f c D T ∈ Icc 0 T := by
  refine ⟨le_csInf ⟨T, mem_insert _ _⟩ ?_, parabolaStop_le_cap K f c D T⟩
  rintro t (rfl | ⟨ht, _, _⟩)
  · exact hT.le
  · exact ht.le

private theorem parabolaStop_lt_eq_rat_tests (f : FiniteWedge) (c D T s : ℝ) (hs : s ≤ T) :
    {K : Field | parabolaStop K f c D T < s} =
      ⋃ (q : {q : ℚ // 0 < (q : ℝ)}) (_ : (q.val : ℝ) < s) (x : ℚ),
        {K : Field | D < evolveWedge K f 0 q.val q.property x + c * (x : ℝ) ^ 2} := by
  ext K
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · intro h
    obtain ⟨t, ht, hts⟩ :=
      (csInf_lt_iff (stop_insert_bddBelow K f c D T) ⟨T, mem_insert _ _⟩).mp h
    rcases ht with rfl | ⟨ht, _, x, hx⟩
    · exact (hts.not_ge hs).elim
    · obtain ⟨q, hq, hqt, y, hy⟩ := exists_rat_lt_of_stop_crossing K f c D ht x hx
      exact ⟨⟨q, hq⟩, hqt.trans hts, y, hy⟩
  · rintro ⟨q, hqs, x, hx⟩
    exact (csInf_le (stop_insert_bddBelow K f c D T)
      (mem_insert_of_mem _ ⟨q.property, hqs.le.trans hs, x, hx⟩)).trans_lt hqs

theorem measurable_parabolaStop (f : FiniteWedge) (c D T : ℝ) :
    Measurable (fun K : Field => parabolaStop K f c D T) := by
  apply measurable_of_Iio
  intro s
  change MeasurableSet {K : Field | parabolaStop K f c D T < s}
  by_cases hs : s ≤ T
  · rw [parabolaStop_lt_eq_rat_tests f c D T s hs]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun x => ?_
    let t : Ioi (0 : ℝ) := ⟨q.val, q.property⟩
    have hcont : Continuous (fun K : Field => evolveWedge K f 0 q.val q.property x) :=
      (continuous_stop_wedge_eval f).comp
        (continuous_id.prodMk (continuous_const (y := (t, (x : ℝ)))))
    exact measurableSet_lt measurable_const (hcont.measurable.add measurable_const)
  · have heq : {K : Field | parabolaStop K f c D T < s} = univ :=
      eq_univ_of_forall fun K => (parabolaStop_le_cap K f c D T).trans_lt (lt_of_not_ge hs)
    rw [heq]
    exact MeasurableSet.univ

private theorem parabolaStop_no_overshoot (K : Field) (f : FiniteWedge) (c D T : ℝ)
    (ht : 0 < parabolaStop K f c D T) (x : ℝ) :
    evolveWedge K f 0 _ ht x ≤ D - c * x ^ 2 := by
  by_contra! h
  obtain ⟨q, hq, hqt, y, hy⟩ := exists_rat_lt_of_stop_crossing K f c D ht x
    (sub_lt_iff_lt_add.mp h)
  have hmem : (q : ℝ) ∈ insert T {t | ∃ ht : 0 < t, t ≤ T ∧
      ∃ x, D < evolveWedge K f 0 t ht x + c * x ^ 2} :=
    mem_insert_of_mem _ ⟨hq, hqt.le.trans (parabolaStop_le_cap K f c D T), y, hy⟩
  exact hqt.not_ge (csInf_le (stop_insert_bddBelow K f c D T) hmem)

theorem parabolaStop_spec (μ : FieldLaw) (f : FiniteWedge) (c D T : ℝ) (hT : 0 < T)
    (ℱ : Filtration ℝ≥0
      (inferInstance : MeasurableSpace (NullMeasurableSpace Field (μ : Measure Field))))
    [ℱ.IsRightContinuous]
    (hadapt : ∀ (t : ℝ≥0) (ht : 0 < (t : ℝ)) (x : ℝ),
      @Measurable Field ℝ (ℱ t) _ (fun K => evolveWedge K f 0 t ht x)) :
    IsStoppingTime ℱ (fun K => (Real.toNNReal (parabolaStop K f c D T) : WithTop ℝ≥0)) ∧
    (∀ K, parabolaStop K f c D T ∈ Icc 0 T) ∧
    (∀ K (ht : 0 < parabolaStop K f c D T) x,
      evolveWedge K f 0 _ ht x ≤ D - c * x ^ 2) := by
  refine ⟨?_, fun K => parabolaStop_mem_Icc K f c D T hT, fun K => parabolaStop_no_overshoot K f c D T⟩
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro s
  have heq : {K : Field | (Real.toNNReal (parabolaStop K f c D T) : WithTop ℝ≥0) < s} =
      {K : Field | parabolaStop K f c D T < (s : ℝ)} := by
    ext K
    exact WithTop.coe_lt_coe.trans
      (Real.toNNReal_lt_iff_lt_coe (parabolaStop_mem_Icc K f c D T hT).1)
  change @MeasurableSet Field (ℱ s)
    {K : Field | (Real.toNNReal (parabolaStop K f c D T) : WithTop ℝ≥0) < s}
  rw [heq]
  by_cases hs : (s : ℝ) ≤ T
  · rw [parabolaStop_lt_eq_rat_tests f c D T s hs]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hqs =>
      MeasurableSet.iUnion fun x => ?_
    let u : ℝ≥0 := ⟨q.val, q.property.le⟩
    have hus : u ≤ s := hqs.le
    exact ℱ.mono hus _ (measurableSet_lt measurable_const
      ((hadapt u q.property x).add measurable_const))
  · have hall : {K : Field | parabolaStop K f c D T < (s : ℝ)} = univ :=
      eq_univ_of_forall fun K => (parabolaStop_le_cap K f c D T).trans_lt (lt_of_not_ge hs)
    rw [hall]
    exact MeasurableSet.univ

end FPPFluctuations.Landscape.Transition

end
