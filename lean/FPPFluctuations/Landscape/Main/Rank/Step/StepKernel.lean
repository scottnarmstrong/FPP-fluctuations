module

public import FPPFluctuations.Landscape.Main.Rank.Step.Filtration
public import FPPFluctuations.Landscape.Main.Rank.Step.TestIdentities
public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import FPPFluctuations.Landscape.Main.Single.Action.Composition
import FPPFluctuations.Landscape.Main.Single.Filtration.FutureSlab
public import FPPFluctuations.Landscape.Main.Single.Markov.Adapted
import FPPFluctuations.Landscape.Main.Single.Test.Measurable
import Mathlib.MeasureTheory.Integral.Prod

/-! The current profile, its independent future slab, and the conditional integration formula
used at the left endpoint of a partition interval (ls:610). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

theorem rank_step_condExp_kernel {Ω X Y : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Ω} [IsFiniteMeasure ν] (hm : m ≤ mΩ)
    {P : Ω → X} {Q : Ω → Y} (hP : Measurable[m] P) (hQ : Measurable Q)
    (hind : Indep m (MeasurableSpace.comap Q inferInstance) ν)
    {J : X × Y → ℝ} (hJ : Measurable J)
    (hint : Integrable (fun ω => J (P ω, Q ω)) ν) :
    ν[(fun ω => J (P ω, Q ω)) | m] =ᵐ[ν] fun ω => ∫ y, J (P ω, y) ∂ν.map Q := by
  have hP₀ : Measurable P := hP.le hm
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hP₀.aemeasurable hQ.aemeasurable).mp
    (indep_of_indep_of_le_left hind hP.comap_le)
  have hpair := hP₀.prodMk hQ
  have hJint : Integrable J ((ν.map P).prod (ν.map Q)) := by
    rw [← hprod]
    exact (integrable_map_measure hJ.aestronglyMeasurable hpair.aemeasurable).mpr hint
  have hinner : StronglyMeasurable (fun x => ∫ y, J (x, y) ∂ν.map Q) :=
    hJ.stronglyMeasurable.integral_prod_right'
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint
    (fun _ _ _ => ((integrable_map_measure hinner.aestronglyMeasurable hP₀.aemeasurable).mp
      hJint.integral_prod_left).integrableOn) (fun A hA _ => ?_)
    (hinner.comp_measurable hP).aestronglyMeasurable).symm
  let I : Ω → ℝ := A.indicator (fun _ => 1)
  have hI : Measurable[m] I := measurable_const.indicator hA
  let P' : Ω → X × ℝ := fun ω => (P ω, I ω)
  have hP' : Measurable[m] P' := hP.prodMk hI
  have hP'₀ : Measurable P' := hP'.le hm
  have hpair' := hP'₀.prodMk hQ
  have hprod' := (indepFun_iff_map_prod_eq_prod_map_map hP'₀.aemeasurable hQ.aemeasurable).mp
    (indep_of_indep_of_le_left hind hP'.comap_le)
  let L : (X × ℝ) × Y → ℝ := fun p => p.1.2 * J (p.1.1, p.2)
  have hL : Measurable L := (measurable_snd.comp measurable_fst).mul
    (hJ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hindicator (g : Ω → ℝ) (ω : Ω) : A.indicator g ω = I ω * g ω := by
    by_cases h : ω ∈ A <;> simp [I, h]
  have hLint : Integrable L ((ν.map P').prod (ν.map Q)) := by
    rw [← hprod']
    apply (integrable_map_measure hL.aestronglyMeasurable hpair'.aemeasurable).mpr
    change Integrable (fun ω => I ω * J (P ω, Q ω)) ν
    rw [← funext (hindicator (fun ω => J (P ω, Q ω)))]
    exact hint.indicator (hm A hA)
  rw [← integral_indicator (hm A hA), ← integral_indicator (hm A hA)]
  calc
    _ = ∫ ω, ∫ y, L (P' ω, y) ∂ν.map Q ∂ν := by
      simp only [Function.comp_def, hindicator, P', L, integral_const_mul]
    _ = ∫ x, ∫ y, L (x, y) ∂ν.map Q ∂ν.map P' :=
      (integral_map hP'₀.aemeasurable
        hL.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable).symm
    _ = ∫ p, L p ∂(ν.map P').prod (ν.map Q) := (integral_prod L hLint).symm
    _ = ∫ ω, L (P' ω, Q ω) ∂ν := by rw [← hprod', integral_map hpair'.aemeasurable
      hL.aestronglyMeasurable]
    _ = _ := by simp only [hindicator, P', L]

/-- Passing from the completed space to the Borel space preserves the original law. -/
theorem rank_step_map_completion (μ : FieldLaw) {X : Type*} [MeasurableSpace X]
    {Q : Field → X} (hQ : Measurable Q) :
    (μ : Measure Field).completion.map
      (fun K : NullMeasurableSpace Field (μ : Measure Field) => Q K) = (μ : Measure Field).map Q := by
  have hQc : Measurable (fun K : NullMeasurableSpace Field (μ : Measure Field) => Q K) :=
    fun A hA => (hQ hA).nullMeasurableSet
  ext A hA
  rw [Measure.map_apply hQc hA, Measure.map_apply hQ hA]
  rfl

theorem rank_step_profile_measurable (μ : FieldLaw) (f : FiniteWedge) (s : ℝ≥0)
    (hs : 0 < s) : Measurable[rankFieldFiltration μ s] (evolveWedgeProfile f 0 s hs) := by
  rw [rank_fieldFiltration_eq_singleUsualFiltration]
  exact Single.measurable_single_markovProfile_usual μ f s hs

/-- Translating the future slab to start at zero uses only its restriction to `[s,t]`. -/
theorem rank_step_shifted_slab_comap_le (s t : ℝ) :
    MeasurableSpace.comap (restrictSlab 0 (t - s) ∘ shiftField 0 s) inferInstance ≤
      MeasurableSpace.comap (restrictSlab s t) inferInstance := by
  let e : C(SlabPoints 0 (t - s), SlabPoints s t) :=
    ⟨fun z => ⟨⟨(z.1.1.1 + 0, z.1.1.2.1 + s, z.1.1.2.2.1 + 0, z.1.1.2.2.2 + s),
      add_lt_add_left z.1.property s⟩, by linarith [z.property.1],
      by linarith [z.property.2]⟩, by fun_prop⟩
  have he : restrictSlab 0 (t - s) ∘ shiftField 0 s =
      (fun g : C(SlabPoints s t, ℝ) => g.comp e) ∘ restrictSlab s t := by
    funext K
    ext z
    rfl
  rw [he, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (ContinuousMap.continuous_precomp e).measurable.comap_le

theorem rank_step_shifted_slab_indep (μ : FieldLaw) (hμ : continuum_criterion μ)
    (s t : ℝ≥0) (hst : s < t) :
    Indep (rankFieldFiltration μ s)
      (MeasurableSpace.comap (restrictSlab 0 ((t : ℝ) - s) ∘ shiftField 0 s) inferInstance)
      (μ : Measure Field).completion := by
  rw [rank_fieldFiltration_eq_singleUsualFiltration]
  exact indep_of_indep_of_le_right (Single.single_slab_indep_usualFiltration μ hμ.2.1 s t hst)
    (rank_step_shifted_slab_comap_le s t)

theorem rank_step_shifted_slab_law (μ : FieldLaw) (hμ : continuum_criterion μ)
    (s t : ℝ) :
    (μ : Measure Field).completion.map
      (fun K : NullMeasurableSpace Field (μ : Measure Field) =>
        restrictSlab 0 (t - s) (shiftField 0 s K)) =
      (μ : Measure Field).map (restrictSlab 0 (t - s)) := by
  have hshift : Measurable (shiftField 0 s) := (ContinuousMap.continuous_precomp _).measurable
  have hres := Single.single_measurable_restrictSlab 0 (t - s)
  calc
    _ = (μ : Measure Field).map (restrictSlab 0 (t - s) ∘ shiftField 0 s) :=
      rank_step_map_completion μ (hres.comp hshift)
    _ = _ := by rw [← Measure.map_map hres hshift, hμ.1]

/-- Evaluate the step test from the slab's endpoint spatial kernel. -/
noncomputable def rankStepSlabTest (lam nu : PositiveParameter) {τ : ℝ} (hτ : 0 < τ)
    (p : C(ℝ, ℝ) × C(SlabPoints 0 τ, ℝ)) : ℝ :=
  (rankStepTest lam nu p.1 τ hτ (Single.singleSlabEndpointField hτ p.2)).toReal

theorem rank_stepSlabTest_measurable (lam nu : PositiveParameter) {τ : ℝ} (hτ : 0 < τ) :
    Measurable (rankStepSlabTest lam nu hτ) := by
  unfold rankStepSlabTest
  simp only [rank_stepTest_eq_singleTest]
  exact ((Single.measurable_singleTest_forwardAction_profile _ lam nu 0 τ hτ).comp
    (((Single.continuous_singleSlabEndpointField hτ).measurable.comp measurable_snd).prodMk
      measurable_fst)).ennreal_toReal

theorem rank_stepSlabTest_restrict (lam nu : PositiveParameter) {τ : ℝ} (hτ : 0 < τ)
    (h : C(ℝ, ℝ)) (K : Field) :
    rankStepSlabTest lam nu hτ (h, restrictSlab 0 τ K) =
      (rankStepTest lam nu h τ hτ K).toReal := by
  simp only [rankStepSlabTest, rankStepTest, Single.singleSlabEndpointField_fieldAt]

theorem rank_step_ae_composition (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (s t : ℝ≥0) (hs : 0 < s) (hst : s < t)
    (lam nu : PositiveParameter) :
    let τ : ℝ := (t : ℝ) - s
    let hτ : 0 < τ := sub_pos.mpr (show (s : ℝ) < (t : ℝ) from hst)
    let d := Real.exp (-(t : ℝ) * (lam.1 ^ 3 + nu.1 ^ 3) / 3)
    (fun K => (rankWedgeTest lam nu f t K).toReal) =ᵐ[(μ : Measure Field).completion] fun K =>
      d * rankStepSlabTest lam nu hτ (evolveWedgeProfile f 0 s hs K,
        restrictSlab 0 τ (shiftField 0 s K)) := by
  dsimp only
  change _ =ᵐ[(μ : Measure Field)] _
  have hst' : (s : ℝ) < t := NNReal.coe_lt_coe.mpr hst
  have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  have ht : 0 < (t : ℝ) := hs'.trans hst'
  filter_upwards [hμ.2.2.1] with K hK
  rw [rank_stepSlabTest_restrict, rank_stepTest_eq_singleTest, rankWedgeTest, dite_eq_left ht,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), rank_profileTest_eq_singleTest]
  have hshift (x y : ℝ) :
      fieldAt (shiftField 0 s K) 0 ((t : ℝ) - s) (sub_pos.mpr hst') x y =
        fieldAt K s t hst' x y := by
    unfold fieldAt shiftField
    rw [ContinuousMap.comp_apply]
    congr 1
    apply Subtype.ext
    change (x + 0, 0 + (s : ℝ), y + 0, ((t : ℝ) - s) + s) = (x, (s : ℝ), y, (t : ℝ))
    simp only [add_zero, zero_add, sub_add_cancel]
  apply congrArg (fun h => Real.exp (-(t : ℝ) * (lam.1 ^ 3 + nu.1 ^ 3) / 3) * (Single.singleTest (Brownian.brownianLaw 2 0) lam nu h).toReal)
  have he (r : ℝ) (hr : 0 < r) :
      (fun x => (evolveWedgeProfile f 0 r hr K x : EReal)) =
        Single.forwardAction K 0 r hr (Single.wedgeBarrier f) :=
    funext fun x => (Single.forwardAction_wedgeBarrier K f 0 r hr x).symm
  calc
    _ = Single.forwardAction K s t hst' (Single.forwardAction K 0 s hs' (Single.wedgeBarrier f)) :=
      (he t ht).trans (Single.forwardAction_compose_of_isLUB K 0 s t hs' hst'
        (fun x y => hK 0 s t x y hs' hst') (Single.wedgeBarrier f)).symm
    _ = Single.forwardAction (shiftField 0 s K) 0 ((t : ℝ) - s) (sub_pos.mpr hst')
          (Single.forwardAction K 0 s hs' (Single.wedgeBarrier f)) := by
      funext y
      exact congrArg iSup (funext fun x => congrArg
        (fun z : ℝ => Single.forwardAction K 0 s hs' (Single.wedgeBarrier f) x + (z : EReal))
        (hshift x y).symm)
    _ = _ := congrArg (Single.forwardAction (shiftField 0 s K) 0 ((t : ℝ) - s) (sub_pos.mpr hst'))
      (he s hs').symm

end FPPFluctuations.Landscape.Rank
