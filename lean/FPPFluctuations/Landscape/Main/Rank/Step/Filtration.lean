module

public import FPPFluctuations.Landscape.Main.Single.Filtration.Defs

/-! The completed past used by the rank tests agrees with the single-entry past (ls:387). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

def rankSlabPast (t : ℝ≥0) : MeasurableSpace Field :=
  (inferInstance : MeasurableSpace C(SlabPoints 0 t, ℝ)).comap (restrictSlab 0 t)

theorem rankSlabPast_le (t : ℝ≥0) :
    rankSlabPast t ≤ (inferInstance : MeasurableSpace Field) :=
  (Single.single_measurable_restrictSlab 0 t).comap_le

def rankAugmentedPast (μ : FieldLaw) (t : ℝ≥0) : MeasurableSpace Field :=
  (⨆ (u : ℝ≥0) (_ : u ≤ t), rankSlabPast u) ⊔
    MeasurableSpace.generateFrom {s | (μ : Measure Field) s = 0}

private theorem rank_iSup_slabPast (t : ℝ≥0) :
    (⨆ (u : ℝ≥0) (_ : u ≤ t), rankSlabPast u) = rankSlabPast t := by
  apply le_antisymm
  · exact iSup₂_le fun _ h => Single.single_slab_comap_le le_rfl h
  · exact le_iSup_of_le t (le_iSup (fun _ : t ≤ t => rankSlabPast t) le_rfl)

theorem rankAugmentedPast_mono (μ : FieldLaw) : Monotone (rankAugmentedPast μ) := by
  intro s t hst
  simp only [rankAugmentedPast, rank_iSup_slabPast]
  exact sup_le_sup_right (Single.single_slab_comap_le le_rfl hst) _

theorem rankAugmentedPast_le (μ : FieldLaw) (t : ℝ≥0) :
    rankAugmentedPast μ t ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace Field (μ : Measure Field))) := by
  rw [rankAugmentedPast, rank_iSup_slabPast]
  exact sup_le (fun _ hS => (rankSlabPast_le t _ hS).nullMeasurableSet)
    (MeasurableSpace.generateFrom_le fun _ hS => NullMeasurableSet.of_null hS)

noncomputable def rankFieldFiltration (μ : FieldLaw) :
    @Filtration (NullMeasurableSpace Field (μ : Measure Field)) ℝ≥0 _ inferInstance :=
  Filtration.rightCont {
    seq := rankAugmentedPast μ
    mono' := rankAugmentedPast_mono μ
    le' := rankAugmentedPast_le μ }

theorem rank_fieldFiltration_eq_singleUsualFiltration (μ : FieldLaw) :
    rankFieldFiltration μ = Single.singleUsualFiltration μ := by
  unfold rankFieldFiltration Single.singleUsualFiltration
  congr 1
  apply Filtration.ext
  funext t
  exact congrArg (· ⊔ MeasurableSpace.generateFrom {s | (μ : Measure Field) s = 0})
    (rank_iSup_slabPast t)

end FPPFluctuations.Landscape.Rank
