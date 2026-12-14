module

public import KPZDirectedLandscape.Frozen.Defs.SlabIndependent
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Probability.Process.Filtration

/-! The completed past-slab filtration and its right-continuous modification. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- Slab restriction is measurable by continuous precomposition. -/
theorem single_measurable_restrictSlab (s t : ℝ) : Measurable (restrictSlab s t) :=
  (ContinuousMap.continuous_precomp _).measurable

/-- Restricting a slab to a smaller time interval decreases its σ-algebra. -/
theorem single_slab_comap_le {a b c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) :
    MeasurableSpace.comap (restrictSlab a b) inferInstance ≤
      MeasurableSpace.comap (restrictSlab c d) inferInstance := by
  let embed : C(SlabPoints a b, SlabPoints c d) :=
    ⟨fun z => ⟨z.val, hca.trans z.property.1, z.property.2.trans hbd⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hpre : Measurable (fun g : C(SlabPoints c d, ℝ) => g.comp embed) :=
    (ContinuousMap.continuous_precomp embed).measurable
  have hcomp : restrictSlab a b =
      (fun g : C(SlabPoints c d, ℝ) => g.comp embed) ∘ restrictSlab c d := by
    funext K
    ext z
    rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hpre.comap_le

/-- The raw slab σ-algebra with all ambient null sets adjoined (ls:387). -/
def singleAugmentedSlab (μ : FieldLaw) (t : ℝ≥0) : MeasurableSpace Field :=
  MeasurableSpace.comap (restrictSlab 0 t) inferInstance ⊔
    MeasurableSpace.generateFrom {S | (μ : Measure Field) S = 0}

/-- The usual augmentation of the filtration on the completed field space (ls:387). -/
noncomputable def singleUsualFiltration (μ : FieldLaw) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Field (μ : Measure Field))) :=
  Filtration.rightCont
    { seq := singleAugmentedSlab μ
      mono' := by
        intro s t hst
        exact sup_le_sup_right (single_slab_comap_le le_rfl hst) _
      le' := by
        intro t
        apply sup_le
        · intro S hS
          exact ((single_measurable_restrictSlab 0 t).comap_le S hS).nullMeasurableSet
        · exact MeasurableSpace.generateFrom_le fun _ hS => NullMeasurableSet.of_null hS }

/-- At time `s`, the usual filtration is contained in the augmented raw past at any later time. -/
theorem single_usualFiltration_le_augmentedSlab (μ : FieldLaw) {s u : ℝ≥0} (hsu : s < u) :
    singleUsualFiltration μ s ≤ singleAugmentedSlab μ u := by
  unfold singleUsualFiltration
  rw [Filtration.rightCont_apply]
  rw [ite_eq_left (inferInstance : (𝓝[>] s).NeBot)]
  exact iInf₂_le u hsu

end FPPFluctuations.Landscape.Single
