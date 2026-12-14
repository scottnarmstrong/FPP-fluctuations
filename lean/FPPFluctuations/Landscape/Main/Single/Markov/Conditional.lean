module

public import FPPFluctuations.Landscape.Main.Single.Markov.Adapted
public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import FPPFluctuations.Landscape.Main.Single.Action.Composition
import FPPFluctuations.Landscape.Main.Single.Class.Membership
import FPPFluctuations.Landscape.Main.Single.Filtration.FutureSlab
import FPPFluctuations.Landscape.Main.Single.Test.Measurable

/-! Conditional expectations of the finite-wedge test process (ls:387–390). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem markov_lintegral_restrict {Ω X Y : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Ω} [IsFiniteMeasure ν] (hm : m ≤ mΩ)
    {P : Ω → X} {Q : Ω → Y} (hP : Measurable[m] P) (hQ : Measurable[mΩ] Q)
    (hind : Indep m (MeasurableSpace.comap Q inferInstance) ν)
    {J : X × Y → ℝ≥0∞} (hJ : Measurable J)
    {F G : Ω → ℝ≥0∞} (hF : F =ᵐ[ν] fun ω => J (P ω, Q ω))
    (hG : (fun ω => ∫⁻ y, J (P ω, y) ∂ν.map Q) =ᵐ[ν] G)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    (∫⁻ ω in A, F ω ∂ν) = ∫⁻ ω in A, G ω ∂ν := by
  let I : Ω → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hI : Measurable[m] I := measurable_const.indicator hA
  let P' : Ω → X × ℝ≥0∞ := fun ω => (P ω, I ω)
  have hP' : Measurable[m] P' := hP.prodMk hI
  have hP'₀ : Measurable[mΩ] P' := hP'.le hm
  have hind' : P' ⟂ᵢ[ν] Q :=
    indep_of_indep_of_le_left hind hP'.comap_le
  let L : (X × ℝ≥0∞) × Y → ℝ≥0∞ := fun p => p.1.2 * J (p.1.1, p.2)
  have hL : Measurable L :=
    (measurable_snd.comp measurable_fst).mul
      (hJ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hP'₀.aemeasurable hQ.aemeasurable).mp hind'
  have hindicator (g : Ω → ℝ≥0∞) (ω : Ω) : A.indicator g ω = I ω * g ω := by
    by_cases h : ω ∈ A <;> simp [I, h]
  rw [← lintegral_indicator (hm A hA), ← lintegral_indicator (hm A hA)]
  calc
    (∫⁻ ω, A.indicator F ω ∂ν) = ∫⁻ ω, L (P' ω, Q ω) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hF] with ω hω
      rw [hindicator, hω]
    _ = ∫⁻ p, L p ∂(ν.map P').prod (ν.map Q) := by
      rw [← hprod, lintegral_map hL (hP'₀.prodMk hQ)]
    _ = ∫⁻ x, ∫⁻ y, L (x, y) ∂ν.map Q ∂ν.map P' :=
      lintegral_prod L hL.aemeasurable
    _ = ∫⁻ ω, ∫⁻ y, L (P' ω, y) ∂ν.map Q ∂ν :=
      lintegral_map hL.lintegral_prod_right' hP'₀
    _ = ∫⁻ ω, A.indicator G ω ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hG] with ω hω
      rw [hindicator, ← hω]
      exact lintegral_const_mul _ (hJ.comp (measurable_const.prodMk measurable_id))

private theorem markov_map_completion (μ : FieldLaw) {X : Type*} [MeasurableSpace X]
    {Q : Field → X} (hQ : Measurable Q) :
    (μ : Measure Field).completion.map (fun K : NullMeasurableSpace Field (μ : Measure Field) => Q K) = (μ : Measure Field).map Q := by
  have hQc : Measurable (fun K : NullMeasurableSpace Field (μ : Measure Field) => Q K) :=
    fun A hA => (hQ hA).nullMeasurableSet
  ext A hA
  rw [Measure.map_apply hQc hA, Measure.map_apply hQ hA]
  rfl

private theorem markov_lintegral_completion (μ : FieldLaw) {g : Field → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ K, g K ∂(μ : Measure Field).completion) = ∫⁻ K, g K ∂(μ : Measure Field) := by
  have hgc : Measurable (fun K : NullMeasurableSpace Field (μ : Measure Field) => g K) :=
    fun A hA => (hg hA).nullMeasurableSet
  calc
    _ = ∫⁻ x, id x ∂(μ : Measure Field).completion.map (fun K :
        NullMeasurableSpace Field (μ : Measure Field) => g K) :=
      (lintegral_map measurable_id hgc).symm
    _ = ∫⁻ x, id x ∂(μ : Measure Field).map g := by rw [markov_map_completion μ hg]
    _ = _ := lintegral_map measurable_id hg

private theorem markov_lintegral_stationary (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (lam mu : Set.Ioi (0 : ℝ)) {s t : ℝ} (hst : s < t)
    (h : Barrier) :
    (∫⁻ K, singleTest W lam mu (forwardAction K s t hst h) ∂(μ : Measure Field)) =
      ∫⁻ K, singleTest W lam mu (forwardAction K 0 (t - s) (sub_pos.mpr hst) h) ∂(μ : Measure Field) := by
  have hshift : Measurable (shiftField 0 s) := (ContinuousMap.continuous_precomp _).measurable
  nth_rewrite 2 [← hμ.1 0 s]
  rw [lintegral_map
    (measurable_singleTest_forwardAction W lam mu 0 (t - s) (sub_pos.mpr hst) h) hshift]
  apply lintegral_congr
  intro K
  congr 1
  funext y
  unfold forwardAction
  congr 1
  funext x
  congr 2
  unfold fieldAt shiftField
  rw [ContinuousMap.comp_apply]
  congr 1
  apply Subtype.ext
  change (x, s, y, t) = (x + 0, 0 + s, y + 0, t - s + s)
  simp only [add_zero, zero_add, sub_add_cancel]

private noncomputable def markovDiscount (lam mu : Set.Ioi (0 : ℝ)) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(t * (((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3))))

private theorem markov_discount_mul_growth (lam mu : Set.Ioi (0 : ℝ)) (s t : ℝ) :
    markovDiscount lam mu t *
        ENNReal.ofReal (Real.exp ((t - s) * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3)) =
      markovDiscount lam mu s := by
  unfold markovDiscount
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

private theorem markov_process_eq (W : ProbabilityMeasure C(ℝ, ℝ)) (f : FiniteWedge)
    (lam mu : Set.Ioi (0 : ℝ)) (t : ℝ≥0) (K : Field) :
    singleTestProcess W f lam mu t K =
      markovDiscount lam mu t * singleTest W lam mu (singleWedgeEvolution f t K) := by
  unfold singleTestProcess markovDiscount
  congr 3
  ring

private theorem markov_process_zero (W : ProbabilityMeasure C(ℝ, ℝ)) (f : FiniteWedge)
    (lam mu : Set.Ioi (0 : ℝ)) (K : Field) :
    singleTestProcess W f lam mu 0 K = singleTest W lam mu (wedgeBarrier f) := by
  simp [singleTestProcess, singleWedgeEvolution]

private theorem markov_evolution_eq_action (f : FiniteWedge) (t : ℝ≥0)
    (ht : 0 < (t : ℝ)) (K : Field) :
    singleWedgeEvolution f t K = forwardAction K 0 t ht (wedgeBarrier f) := by
  rw [singleWedgeEvolution, dite_eq_left ht]
  exact funext fun y => (forwardAction_wedgeBarrier K f 0 t ht y).symm

private theorem markov_process_borel (W : ProbabilityMeasure C(ℝ, ℝ)) (f : FiniteWedge)
    (lam mu : Set.Ioi (0 : ℝ)) (t : ℝ≥0) : Measurable (singleTestProcess W f lam mu t) := by
  by_cases ht : 0 < (t : ℝ)
  · have heq : singleTestProcess W f lam mu t = fun K =>
        markovDiscount lam mu t * singleTest W lam mu (forwardAction K 0 t ht (wedgeBarrier f)) :=
      funext fun K => by rw [markov_process_eq, markov_evolution_eq_action f t ht K]
    rw [heq]
    exact measurable_const.mul (measurable_singleTest_forwardAction W lam mu 0 t ht _)
  · have ht₀ : t = 0 := NNReal.coe_eq_zero.mp (le_antisymm (le_of_not_gt ht) t.coe_nonneg)
    subst t
    rw [show singleTestProcess W f lam mu 0 = fun _ => singleTest W lam mu (wedgeBarrier f) from
      funext (markov_process_zero W f lam mu)]
    exact measurable_const

private theorem markov_ae_profile_parabolic (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (s : ℝ≥0) (hs : 0 < (s : ℝ)) :
    ∀ᵐ K ∂(μ : Measure Field).completion, parabolic_barrier (singleWedgeEvolution f s K) := by
  obtain ⟨γ, m, _, _, hclass⟩ := ae_evolveWedgeProfile_mem_holderClass μ hμ.2.2.2.1
  have hwindow : (s : ℝ) < (s : ℝ) + 1 := lt_add_of_pos_right _ zero_lt_one
  change ∀ᵐ K ∂(μ : Measure Field), _
  filter_upwards [hclass f s ((s : ℝ) + 1) hs hwindow] with K hK
  obtain ⟨A, hA⟩ := hK
  let H := evolveWedgeProfile f 0 s hs K
  have hbound : ∀ y, H y ≤ (A : ℝ) - y ^ 2 / (A : ℝ) :=
    (hA s hs le_rfl hwindow.le).1
  rw [singleWedgeEvolution, dite_eq_left hs]
  change parabolic_barrier (fun y => (H y : EReal))
  refine ⟨(continuous_coe_real_ereal.comp H.continuous).upperSemicontinuous, ⟨0, H 0, rfl⟩,
    A, 1 / (A : ℝ), one_div_pos.mpr (zero_lt_one.trans_le A.property), fun y => ?_⟩
  apply EReal.coe_le_coe
  simpa only [div_eq_mul_inv, one_mul, mul_comm ((A : ℝ)⁻¹)] using hbound y

private theorem markov_ae_composition (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (s t : ℝ≥0) (hst : (s : ℝ) < t) :
    ∀ᵐ K ∂(μ : Measure Field).completion,
      forwardAction K s t hst (singleWedgeEvolution f s K) = singleWedgeEvolution f t K := by
  have ht : 0 < (t : ℝ) := s.coe_nonneg.trans_lt hst
  by_cases hs : 0 < (s : ℝ)
  · change ∀ᵐ K ∂(μ : Measure Field), _
    filter_upwards [hμ.2.2.1] with K hK
    rw [markov_evolution_eq_action f s hs, markov_evolution_eq_action f t ht]
    exact forwardAction_compose_of_isLUB K 0 s t hs hst (fun x y => hK 0 s t x y hs hst) _
  · have hs₀ : s = 0 := NNReal.coe_eq_zero.mp (le_antisymm (le_of_not_gt hs) s.coe_nonneg)
    subst s
    exact Filter.Eventually.of_forall fun K => by
      rw [singleWedgeEvolution, dite_eq_right hs, markov_evolution_eq_action f t ht]
      rfl

section OneTimeInput

variable (h_lin : ∀ (μ : FieldLaw) (_hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (_hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (h : Barrier) (_hh : parabolic_barrier h)
    (lam mu : Set.Ioi (0 : ℝ)),
    let E := ∫⁻ K, singleTest W lam mu (forwardAction K 0 t ht h) ∂(μ : Measure Field)
    E < ⊤ ∧ E = ENNReal.ofReal (Real.exp (t * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3)) *
      singleTest W lam mu h)

include h_lin

private theorem markov_mean_action (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (lam mu : Set.Ioi (0 : ℝ)) {s t : ℝ} (hst : s < t)
    (h : Barrier) (hh : parabolic_barrier h) :
    let E := ∫⁻ K, markovDiscount lam mu t * singleTest W lam mu (forwardAction K s t hst h)
      ∂(μ : Measure Field)
    E < ⊤ ∧ E = markovDiscount lam mu s * singleTest W lam mu h := by
  dsimp only
  rw [lintegral_const_mul _ (measurable_singleTest_forwardAction W lam mu s t hst h),
    markov_lintegral_stationary μ hμ W lam mu hst h]
  obtain ⟨hfin, heq⟩ := h_lin μ hμ W hW (t - s) (sub_pos.mpr hst) h hh lam mu
  exact ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin, by
    rw [heq, ← mul_assoc, markov_discount_mul_growth]⟩

private theorem markov_mean_positive (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    let E := ∫⁻ K, singleTestProcess W f lam mu t K ∂(μ : Measure Field)
    E < ⊤ ∧ E = singleTest W lam mu (wedgeBarrier f) := by
  dsimp only
  simp_rw [markov_process_eq, markov_evolution_eq_action f t ht]
  simpa [markovDiscount] using
    markov_mean_action h_lin μ hμ W hW lam mu ht (wedgeBarrier f) (wedgeBarrier_parabolic f)

private theorem markov_mean_finite (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) (t : ℝ≥0) :
    (∫⁻ K, singleTestProcess W f lam mu t K ∂(μ : Measure Field).completion) < ⊤ := by
  rw [markov_lintegral_completion μ (markov_process_borel W f lam mu t)]
  by_cases ht : 0 < (t : ℝ)
  · exact (markov_mean_positive h_lin μ hμ W hW f lam mu t ht).1
  · have ht₀ : t = 0 := NNReal.coe_eq_zero.mp (le_antisymm (le_of_not_gt ht) t.coe_nonneg)
    subst t
    simp_rw [markov_process_zero, lintegral_const, measure_univ, mul_one]
    obtain ⟨hfin, heq⟩ := markov_mean_positive h_lin μ hμ W hW f lam mu 1 zero_lt_one
    exact heq ▸ hfin

private theorem markov_restrict_eq (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) (s t : ℝ≥0) (hst : s < t)
    {A : Set Field} (hA : MeasurableSet[singleUsualFiltration μ s] A) :
    (∫⁻ K in A, singleTestProcess W f lam mu t K ∂(μ : Measure Field).completion) =
      ∫⁻ K in A, singleTestProcess W f lam mu s K ∂(μ : Measure Field).completion := by
  let Ω := NullMeasurableSpace Field (μ : Measure Field)
  let ν : Measure Ω := (μ : Measure Field).completion
  let : IsProbabilityMeasure ν := ⟨show (μ : Measure Field) Set.univ = 1 from measure_univ⟩
  have hst' : (s : ℝ) < t := hst
  let Q : Ω → C(SlabPoints s t, ℝ) := fun K => restrictSlab s t K
  have hQ : Measurable Q := fun B hB => (single_measurable_restrictSlab s t hB).nullMeasurableSet
  let P : Ω → C(ℝ, ℝ) := if hs : 0 < (s : ℝ) then
    fun K => evolveWedgeProfile f 0 s hs K else fun _ => 0
  let b (H : C(ℝ, ℝ)) : Barrier :=
    if 0 < (s : ℝ) then fun y => (H y : EReal) else wedgeBarrier f
  have hb (K : Ω) : b (P K) = singleWedgeEvolution f s K := by
    by_cases hs : 0 < (s : ℝ)
    · simp only [b, P, singleWedgeEvolution, ite_eq_left hs, dite_eq_left hs]
      rfl
    · simp only [b, singleWedgeEvolution, ite_eq_right hs, dite_eq_right hs]
  have hP : Measurable[singleUsualFiltration μ s] P := by
    by_cases hs : 0 < (s : ℝ)
    · simpa only [P, dite_eq_left hs] using measurable_single_markovProfile_usual μ f s hs
    · simp only [P, dite_eq_right hs]
      exact measurable_const
  have hind : Indep (singleUsualFiltration μ s) (MeasurableSpace.comap Q inferInstance) ν :=
    single_slab_indep_usualFiltration μ hμ.2.1 s t hst
  let J (p : C(ℝ, ℝ) × C(SlabPoints s t, ℝ)) : ℝ≥0∞ :=
    markovDiscount lam mu t * singleTest W lam mu (forwardAction
      (singleSlabEndpointField hst' p.2) s t hst' (b p.1))
  have hJ : Measurable J := by
    by_cases hs : 0 < (s : ℝ)
    · have hpair : Measurable (fun p : C(ℝ, ℝ) × C(SlabPoints s t, ℝ) =>
          (singleSlabEndpointField hst' p.2, p.1)) :=
        ((continuous_singleSlabEndpointField hst').measurable.comp measurable_snd).prodMk
          measurable_fst
      exact measurable_const.mul (by
        simpa only [b, ite_eq_left hs, Function.comp_def] using
          (measurable_singleTest_forwardAction_profile W lam mu s t hst').comp hpair)
    · exact measurable_const.mul (by
        simpa only [b, ite_eq_right hs, Function.comp_def] using
          (measurable_singleTest_forwardAction W lam mu s t hst' (wedgeBarrier f)).comp
            ((continuous_singleSlabEndpointField hst').measurable.comp measurable_snd))
  have hslice (K : Ω) (h : Barrier) :
      forwardAction (singleSlabEndpointField hst' (Q K)) s t hst' h =
        forwardAction K s t hst' h := by
    funext y
    unfold forwardAction
    exact congrArg iSup (funext fun x => congrArg (fun r : ℝ => h x + (r : EReal))
      (singleSlabEndpointField_fieldAt hst' K x y))
  have hcomp : (fun K : Ω => singleTestProcess W f lam mu t K) =ᵐ[ν]
      fun K => J (P K, Q K) := by
    filter_upwards [markov_ae_composition μ hμ f s t hst'] with K hK
    have hK' : forwardAction K s t hst' (singleWedgeEvolution f s K) =
        singleWedgeEvolution f t K := hK
    calc
      _ = markovDiscount lam mu t * singleTest W lam mu (singleWedgeEvolution f t K) :=
        markov_process_eq W f lam mu t K
      _ = J (P K, Q K) := by
        have hkernel : forwardAction (singleSlabEndpointField hst' (Q K)) s t hst' (b (P K)) =
            singleWedgeEvolution f t K :=
          (hslice K _).trans ((congrArg (forwardAction K s t hst') (hb K)).trans hK')
        exact congrArg (fun h => markovDiscount lam mu t * singleTest W lam mu h) hkernel.symm
  have hbar : ∀ᵐ K ∂ν, parabolic_barrier (singleWedgeEvolution f s K) := by
    by_cases hs : 0 < (s : ℝ)
    · exact markov_ae_profile_parabolic μ hμ f s hs
    · exact Filter.Eventually.of_forall fun K => by
        rw [singleWedgeEvolution, dite_eq_right hs]
        exact wedgeBarrier_parabolic f
  have hinner : (fun K => ∫⁻ y, J (P K, y) ∂ν.map Q) =ᵐ[ν]
      fun K => singleTestProcess W f lam mu s K := by
    filter_upwards [hbar] with K hK
    have hg : Measurable (fun L : Field => markovDiscount lam mu t *
        singleTest W lam mu (forwardAction L s t hst' (singleWedgeEvolution f s K))) :=
      measurable_const.mul (measurable_singleTest_forwardAction W lam mu s t hst' _)
    have hsec : Measurable (fun y : C(SlabPoints s t, ℝ) => J (P K, y)) :=
      hJ.comp (measurable_const.prodMk measurable_id)
    calc
      _ = ∫⁻ L, J (P K, Q L) ∂ν :=
        lintegral_map (f := fun y => J (P K, y)) (g := Q) hsec hQ
      _ = ∫⁻ L, markovDiscount lam mu t *
          singleTest W lam mu (forwardAction L s t hst' (singleWedgeEvolution f s K)) ∂ν :=
        lintegral_congr fun L => by
          change _ * singleTest W lam mu (forwardAction
            (singleSlabEndpointField hst' (Q L)) s t hst' (b (P K))) = _
          exact congrArg (fun h => markovDiscount lam mu t * singleTest W lam mu h)
            ((hslice L _).trans (congrArg (forwardAction L s t hst') (hb K)))
      _ = ∫⁻ L, markovDiscount lam mu t *
          singleTest W lam mu (forwardAction L s t hst' (singleWedgeEvolution f s K))
            ∂(μ : Measure Field) := markov_lintegral_completion μ hg
      _ = _ := (markov_mean_action h_lin μ hμ W hW lam mu hst' _ hK).2.trans
        (markov_process_eq W f lam mu s K).symm
  exact markov_lintegral_restrict ((singleUsualFiltration μ).le s) hP hQ hind hJ hcomp hinner hA

end OneTimeInput

/-- The discounted Brownian test satisfies the martingale conditional expectation (ls:387–390). -/
theorem singleTestProcess_ae_condExp_of_inputs
    (h_lintegral_singleTest_forwardAction : ∀ (μ : FieldLaw) (_hμ : continuum_criterion μ)
      (W : ProbabilityMeasure C(ℝ, ℝ)) (_hW : isTwoSidedWienerVar2 W)
      (t : ℝ) (ht : 0 < t) (h : Barrier) (_hh : parabolic_barrier h)
      (lam mu : Set.Ioi (0 : ℝ)),
      let E := ∫⁻ K, singleTest W lam mu (forwardAction K 0 t ht h) ∂(μ : Measure Field)
      E < ⊤ ∧ E = ENNReal.ofReal (Real.exp (t * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3)) *
        singleTest W lam mu h)
    (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) (s t : ℝ≥0) (hst : s ≤ t) :
    let M := fun q K => (singleTestProcess W f lam mu q K).toReal
    Integrable (M t) (μ : Measure Field).completion ∧
      (μ : Measure Field).completion[M t | singleUsualFiltration μ s] =ᵐ[(μ : Measure Field).completion]
        M s := by
  dsimp only
  let Ω := NullMeasurableSpace Field (μ : Measure Field)
  let ν : Measure Ω := (μ : Measure Field).completion
  let : IsProbabilityMeasure ν := ⟨show (μ : Measure Field) Set.univ = 1 from measure_univ⟩
  let F (q : ℝ≥0) (K : Ω) := singleTestProcess W f lam mu q K
  let M (q : ℝ≥0) (K : Ω) := (F q K).toReal
  have hF (q : ℝ≥0) : Measurable (F q) :=
    fun A hA => (markov_process_borel W f lam mu q hA).nullMeasurableSet
  have hfin (q : ℝ≥0) : (∫⁻ K, F q K ∂ν) ≠ ⊤ :=
    (markov_mean_finite h_lintegral_singleTest_forwardAction μ hμ W hW f lam mu q).ne
  have hint (q : ℝ≥0) : Integrable (M q) ν :=
    integrable_toReal_of_lintegral_ne_top (hF q).aemeasurable (hfin q)
  have had := stronglyAdapted_singleTestProcess μ W f lam mu
  have hm := (singleUsualFiltration μ).le s
  change Integrable (M t) ν ∧ ν[M t | singleUsualFiltration μ s] =ᵐ[ν] M s
  refine ⟨hint t, ?_⟩
  rcases hst.eq_or_lt with rfl | hst
  · exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm (had s) (hint s))
  · refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hint t)
      (fun A _ _ => (hint s).integrableOn) (fun A hA _ => ?_)
      (had s).aestronglyMeasurable).symm
    have htop (q : ℝ≥0) : ∀ᵐ K ∂ν.restrict A, F q K < ⊤ :=
      ae_restrict_of_ae (ae_lt_top (hF q) (hfin q))
    rw [integral_toReal (hF s).aemeasurable.restrict (htop s),
      integral_toReal (hF t).aemeasurable.restrict (htop t)]
    exact congrArg ENNReal.toReal
      (markov_restrict_eq h_lintegral_singleTest_forwardAction μ hμ W hW f lam mu s t hst hA).symm

end FPPFluctuations.Landscape.Single
