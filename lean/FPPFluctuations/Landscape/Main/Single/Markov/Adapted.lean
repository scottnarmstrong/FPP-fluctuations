module

public import FPPFluctuations.Landscape.Main.Single.Markov.Defs
public import FPPFluctuations.Landscape.Main.Single.Filtration.Defs
public import Mathlib.Probability.Process.Adapted
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedgeProfile
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-! Borel tests on continuous profiles and adaptation to the completed past. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem borelMeasurable_singleTest_continuousBarrier (W : ProbabilityMeasure C(ℝ, ℝ))
    (lam mu : Set.Ioi (0 : ℝ)) :
    Measurable (fun h : C(ℝ, ℝ) => singleTest W lam mu (fun y => (h y : EReal))) := by
  let a := (lam : ℝ) + mu
  have ha : 0 ≤ (a : EReal) := EReal.coe_nonneg.mpr (add_pos lam.property mu.property).le
  let value (x : ℝ) (p : C(ℝ, ℝ) × C(ℝ, ℝ)) : ℝ := p.1 x - outwardPath p.2 lam mu x
  have hc (x : ℝ) : Continuous (value x) := by
    unfold value outwardPath
    exact ((continuous_eval_const x).comp continuous_fst).sub
      ((((continuous_eval_const x).comp continuous_snd).add_const _).add_const _)
  have hsup : Measurable (fun p => ⨆ x, (value x p : EReal)) :=
    (lowerSemicontinuous_iSup fun x =>
      (continuous_coe_real_ereal.comp (hc x)).lowerSemicontinuous).measurable
  have hexp : Measurable (fun r : EReal => EReal.exp ((a : EReal) * r)) :=
    (EReal.exp_monotone.comp fun _ _ hle => mul_le_mul_of_nonneg_left hle ha).measurable
  simp only [singleTest, ← EReal.coe_sub]
  exact measurable_const.mul ((hexp.comp hsup).lintegral_prod_right')

/-- Extend the endpoint slice of a slab by using the same spatial kernel at every time pair. -/
def singleSlabEndpointField {s t : ℝ} (hst : s < t) (G : C(SlabPoints s t, ℝ)) : Field :=
  G.comp ⟨fun z => ⟨⟨(z.1.1, s, z.1.2.2.1, t), hst⟩, le_rfl, le_rfl⟩, by fun_prop⟩

theorem continuous_singleSlabEndpointField {s t : ℝ} (hst : s < t) :
    Continuous (singleSlabEndpointField hst) :=
  ContinuousMap.continuous_precomp _

theorem singleSlabEndpointField_fieldAt {s t : ℝ} (hst : s < t) (K : Field) (x y : ℝ) :
    fieldAt (singleSlabEndpointField hst (restrictSlab s t K)) s t hst x y =
      fieldAt K s t hst x y := rfl

theorem measurable_single_markovProfile (f : FiniteWedge) {s t : ℝ} (hst : s < t) :
    Measurable (evolveWedgeProfile f s t hst) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro y
  change Measurable (fun K => evolveWedge K f s t hst y)
  unfold evolveWedge
  apply Continuous.measurable
  exact Continuous.finset_sup'_apply _ fun x _ =>
    continuous_const.add (continuous_eval_const (⟨((x : ℝ), s, y, t), hst⟩ : R4up))

theorem measurable_single_markovProfile_usual (μ : FieldLaw) (f : FiniteWedge)
    (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    Measurable[singleUsualFiltration μ t] (evolveWedgeProfile f 0 t ht) := by
  have hf : evolveWedgeProfile f 0 t ht =
      (evolveWedgeProfile f 0 t ht ∘ singleSlabEndpointField ht) ∘ restrictSlab 0 t := by
    funext K
    ext y
    rfl
  have hraw : Measurable[MeasurableSpace.comap (restrictSlab 0 t) inferInstance]
      (evolveWedgeProfile f 0 t ht) := by
    rw [hf]
    exact ((measurable_single_markovProfile f ht).comp
      (continuous_singleSlabEndpointField ht).measurable).comp
      (comap_measurable (restrictSlab 0 t))
  have hle : singleAugmentedSlab μ t ≤ singleUsualFiltration μ t := by
    unfold singleUsualFiltration
    rw [Filtration.rightCont_eq]
    exact le_iInf₂ fun u htu => sup_le_sup_right (single_slab_comap_le le_rfl htu.le) _
  exact hraw.le (le_sup_left.trans hle)

theorem stronglyAdapted_singleTestProcess (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) :
    StronglyAdapted (singleUsualFiltration μ)
      (fun t K => (singleTestProcess W f lam mu t K).toReal) := by
  intro t
  apply Measurable.stronglyMeasurable
  suffices h : Measurable[singleUsualFiltration μ t] (singleTestProcess W f lam mu t) from
    h.ennreal_toReal
  by_cases ht : 0 < (t : ℝ)
  · let c := ENNReal.ofReal (Real.exp (-(t : ℝ) * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3))
    let Z (h : C(ℝ, ℝ)) := singleTest W lam mu (fun y => (h y : EReal))
    have heq : singleTestProcess W f lam mu t =
        fun K => c * Z (evolveWedgeProfile f 0 t ht K) := by
      funext K
      rw [singleTestProcess, singleWedgeEvolution, dite_eq_left ht]
      rfl
    rw [heq]
    have hm : Measurable[singleUsualFiltration μ t]
        (fun K => Z (evolveWedgeProfile f 0 t ht K)) :=
      (borelMeasurable_singleTest_continuousBarrier W lam mu).comp
        (measurable_single_markovProfile_usual μ f t ht)
    exact measurable_const.mul hm
  · have heq : singleTestProcess W f lam mu t = fun _ =>
        ENNReal.ofReal (Real.exp (-(t : ℝ) * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3)) *
          singleTest W lam mu (wedgeBarrier f) := by
      funext K
      rw [singleTestProcess, singleWedgeEvolution, dite_eq_right ht]
    rw [heq]
    exact measurable_const

end FPPFluctuations.Landscape.Single
