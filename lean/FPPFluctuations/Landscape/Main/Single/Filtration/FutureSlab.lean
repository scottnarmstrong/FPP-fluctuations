module

public import FPPFluctuations.Landscape.Main.Single.Filtration.Defs

import FPPFluctuations.Landscape.Main.Single.Filtration.Augmentation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Order.DenselyOrdered

/-! Continuity recovers the future slab from the increasing family of strictly later slabs. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem slab_locallyCompact (s t : ℝ) : LocallyCompactSpace (SlabPoints s t) := by
  have hopen : IsOpen {z : ℝ × ℝ × ℝ × ℝ | z.2.1 < z.2.2.2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  let : LocallyCompactSpace R4up := hopen.locallyCompactSpace
  have hstart : Continuous fun z : R4up => z.val.2.1 := by fun_prop
  have hend : Continuous fun z : R4up => z.val.2.2.2 := by fun_prop
  have hclosed : IsClosed {z : R4up | s ≤ z.1.2.1 ∧ z.1.2.2.2 ≤ t} :=
    (isClosed_le (g := fun z : R4up => z.val.2.1) continuous_const hstart).inter
      (isClosed_le hend continuous_const)
  exact hclosed.locallyCompactSpace

private noncomputable def squeezeTime (s t u r : ℝ) : ℝ :=
  t - (t - u) / (t - s) * (t - r)

private theorem squeezeTime_start {s t : ℝ} (hst : s < t) (u : ℝ) :
    squeezeTime s t u s = u := by
  unfold squeezeTime
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hst.ne.symm), sub_sub_cancel]

private theorem squeezeTime_strictMono {s t u : ℝ} (hst : s < t) (hut : u < t) :
    StrictMono (squeezeTime s t u) := by
  intro a b hab
  unfold squeezeTime
  have hpos : 0 < (t - u) / (t - s) := div_pos (sub_pos.mpr hut) (sub_pos.mpr hst)
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (sub_lt_sub_left hab _) hpos) _

/-- Apply the same increasing affine map to both time coordinates while fixing space. -/
private noncomputable def squeezePoint {s t : ℝ} (hst : s < t) (u : Ioo s t) (z : SlabPoints s t) :
    SlabPoints u t := by
  let w := z.val.val
  have hmono := squeezeTime_strictMono hst u.property.2
  refine ⟨⟨(w.1, squeezeTime s t u w.2.1, w.2.2.1, squeezeTime s t u w.2.2.2),
    hmono z.val.property⟩, ?_, ?_⟩
  · change (u : ℝ) ≤ squeezeTime s t u w.2.1
    calc
      (u : ℝ) = squeezeTime s t u s := (squeezeTime_start hst u).symm
      _ ≤ squeezeTime s t u w.2.1 := hmono.monotone z.property.1
  · calc
      squeezeTime s t u w.2.2.2 ≤ squeezeTime s t u t := hmono.monotone z.property.2
      _ = t := by simp [squeezeTime]

private theorem squeezePoint_tendsto {s t : ℝ} (hst : s < t) (z : SlabPoints s t) :
    Tendsto (fun u : Ioo s t => (squeezePoint hst u z).val)
      (comap (Subtype.val : Ioo s t → ℝ) (𝓝 s)) (𝓝 z.val) := by
  let w := z.val.val
  have hcont : Continuous fun u : ℝ =>
      (w.1, squeezeTime s t u w.2.1, w.2.2.1, squeezeTime s t u w.2.2.2) := by
    unfold squeezeTime
    fun_prop
  have hs (r : ℝ) : squeezeTime s t s r = r := by
    simp [squeezeTime, div_self (sub_ne_zero.mpr hst.ne.symm)]
  apply tendsto_subtype_rng.2
  have hlim := (hcont.tendsto s).comp
    (tendsto_comap : Tendsto (Subtype.val : Ioo s t → ℝ) _ (𝓝 s))
  change Tendsto (fun u : Ioo s t =>
    (w.1, squeezeTime s t u w.2.1, w.2.2.1, squeezeTime s t u w.2.2.2)) _ (𝓝 w)
  simpa only [Function.comp_def, hs, Prod.mk.eta] using hlim

private theorem slab_comap_le_iSup_later {s t : ℝ} (hst : s < t) :
    MeasurableSpace.comap (restrictSlab s t) inferInstance ≤
      ⨆ u : Ioo s t, MeasurableSpace.comap (restrictSlab u t) inferInstance := by
  let := slab_locallyCompact s t
  let m : MeasurableSpace Field :=
    ⨆ u : Ioo s t, MeasurableSpace.comap (restrictSlab u t) inferInstance
  change MeasurableSpace.comap (restrictSlab s t) inferInstance ≤ m
  rw [← measurable_iff_comap_le, ContinuousMap.measurable_iff_eval]
  intro z
  -- Each squeezed evaluation is measurable in the join, and the original evaluation is its limit.
  let l := comap (Subtype.val : Ioo s t → ℝ) (𝓝 s)
  have : NeBot l := mem_closure_iff_comap_neBot.mp (by
    rw [closure_Ioo hst.ne]
    exact ⟨le_rfl, hst.le⟩)
  have : l.IsCountablyGenerated := inferInstanceAs
    (comap (Subtype.val : Ioo s t → ℝ) (𝓝 s)).IsCountablyGenerated
  refine measurable_of_tendsto_metrizable' l
    (f := fun (u : Ioo s t) (K : Field) => restrictSlab u t K (squeezePoint hst u z)) (fun u => ?_)
    (tendsto_pi_nhds.mpr fun K => ?_)
  · exact ((ContinuousMap.measurable_eval (squeezePoint hst u z)).comp
      (comap_measurable (restrictSlab u t))).le
        (le_iSup (fun u : Ioo s t => MeasurableSpace.comap (restrictSlab u t) inferInstance) u)
  · exact (K.continuous.tendsto z.val).comp (squeezePoint_tendsto hst z)

theorem single_slab_indep_usualFiltration (μ : FieldLaw) (hμ : slab_independent μ)
    (s t : ℝ≥0) (hst : s < t) :
    Indep (singleUsualFiltration μ s)
      (MeasurableSpace.comap (restrictSlab s t) inferInstance) (μ : Measure Field).completion := by
  have hst' : (s : ℝ) < t := hst
  let m (u : Ioo (s : ℝ) t) := MeasurableSpace.comap (restrictSlab u t) inferInstance
  have hind (u : Ioo (s : ℝ) t) :
      Indep (m u) (singleUsualFiltration μ s) (μ : Measure Field).completion := by
    let v : ℝ≥0 := ⟨u, s.coe_nonneg.trans u.property.1.le⟩
    exact (indep_of_indep_of_le_left
      (single_augmentedSlab_indep_next μ hμ v t u.property.2)
      (single_usualFiltration_le_augmentedSlab μ u.property.1)).symm
  have hle (u : Ioo (s : ℝ) t) :
      m u ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Field (μ : Measure Field))) :=
    fun A hA => ((single_measurable_restrictSlab u t).comap_le A hA).nullMeasurableSet
  -- The earlier of two left endpoints gives a slab containing both.
  have hdir : Directed (· ≤ ·) m := by
    intro u v
    exact ⟨min u v, single_slab_comap_le (min_le_left u v) le_rfl,
      single_slab_comap_le (min_le_right u v) le_rfl⟩
  have : IsZeroOrProbabilityMeasure (μ : Measure Field).completion :=
    ⟨Or.inr (show (μ : Measure Field) Set.univ = 1 from measure_univ)⟩
  have hjoin := indep_iSup_of_directed_le
    (μ := (μ : Measure Field).completion) hind hle ((singleUsualFiltration μ).le s) hdir
  exact indep_of_indep_of_le_right hjoin.symm (slab_comap_le_iSup_later hst')

end FPPFluctuations.Landscape.Single
