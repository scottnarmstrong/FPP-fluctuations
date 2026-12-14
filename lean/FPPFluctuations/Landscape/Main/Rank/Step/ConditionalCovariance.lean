module

public import FPPFluctuations.Landscape.Main.Rank.Step.StepKernel
public import Mathlib.Probability.Moments.Covariance
public import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import FPPFluctuations.Landscape.Main.Single.Output.Output
import FPPFluctuations.Landscape.Main.Single.Test.Measurable
import FPPFluctuations.Landscape.Main.Single.TestTail.Tail
import Mathlib.MeasureTheory.Integral.Prod

/-! Conditional covariance of the discounted test increments (ls:610–614). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

private theorem rank_step_wiener : isTwoSidedWienerVar2 (Brownian.brownianLaw 2 0) :=
  (Single.isTwoSidedWienerVar2_iff_kp2 _).mpr (Brownian.is_two_sided_brownian_brownianLaw 2 0)

private theorem rank_step_action_memLp (μ : FieldLaw) (hμ : continuum_criterion μ)
    (r : ℝ) (hr : 0 < r) (h : Single.Barrier) (hh : Single.parabolic_barrier h)
    (a b : PositiveParameter) :
    MemLp (fun K => (Single.singleTest (Brownian.brownianLaw 2 0) a b
      (Single.forwardAction K 0 r hr h)).toReal) 2 (μ : Measure Field) := by
  let W := Brownian.brownianLaw 2 0
  let F (K : Field) := Single.singleTest W a b (Single.forwardAction K 0 r hr h)
  let A : ℝ := a.1 + b.1
  have hA : 0 < A := add_pos a.property b.property
  obtain ⟨M, c, hc, hbar⟩ := hh.2.2
  obtain ⟨c', D, hc', hD, V, _hV, _hV₀, hVint, hbound⟩ :=
    Single.exists_single_output_envelope μ hμ.2.2.2.1 c r hc hr
  obtain ⟨_, C, _, hC, htail⟩ := Single.singleTest_tail W rank_step_wiener a b c' hc'
  have hF : Measurable F := Single.measurable_singleTest_forwardAction W a b 0 r hr h
  apply (memLp_two_iff_integrable_sq hF.ennreal_toReal.aestronglyMeasurable).mpr
  let L : ℝ := (C * Real.exp (A * (M + D))) ^ 2
  have hmajor : Integrable (fun K => L * Real.exp ((2 * A * D) * V K)) (μ : Measure Field) :=
    (hVint _ (by positivity)).const_mul L
  apply hmajor.mono_nonneg (hF.ennreal_toReal.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)
  filter_upwards [hbound] with K hK
  have hle := (htail (M + D * (1 + V K)) _ (hK r hr le_rfl h M hbar)).1
  have hreal : (F K).toReal ≤ C * Real.exp (A * (M + D * (1 + V K))) :=
    (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
      ENNReal.ofReal_ne_top).mpr hle |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
  calc
    (F K).toReal ^ 2 ≤ (C * Real.exp (A * (M + D * (1 + V K)))) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
    _ = L * Real.exp ((2 * A * D) * V K) := by
      have hexp : Real.exp (A * D * V K) ^ 2 = Real.exp (2 * A * D * V K) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [show A * (M + D * (1 + V K)) = A * (M + D) + A * D * V K by ring, Real.exp_add]
      rw [← mul_assoc, mul_pow, hexp]

private theorem rank_step_wedge_memLp (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (r : ℝ≥0) (hr : 0 < r) (a b : PositiveParameter) :
    MemLp (fun K => (rankWedgeTest a b f r K).toReal) 2 (μ : Measure Field).completion := by
  let F (K : Field) := (rankWedgeTest a b f r K).toReal
  let d := Real.exp (-(r : ℝ) * (a.1 ^ 3 + b.1 ^ 3) / 3)
  have hr' : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  have he (K : Field) :
      F K = d * (Single.singleTest (Brownian.brownianLaw 2 0) a b
        (Single.forwardAction K 0 r hr (Single.wedgeBarrier f))).toReal := by
    have hevol :
        (fun x => (evolveWedgeProfile f 0 r hr K x : EReal)) =
          Single.forwardAction K 0 r hr (Single.wedgeBarrier f) :=
      funext fun x => (Single.forwardAction_wedgeBarrier K f 0 r hr x).symm
    simp only [F, d, rankWedgeTest, dite_eq_left hr', rank_profileTest_eq_singleTest,
      hevol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hLp : MemLp F 2 (μ : Measure Field) := by
    rw [funext he]
    exact (rank_step_action_memLp μ hμ r hr _ (Single.wedgeBarrier_parabolic f) a b).const_mul d
  let idBorel : NullMeasurableSpace Field (μ : Measure Field) → Field := fun K => K
  have hid : Measurable idBorel := fun _ h => h.nullMeasurableSet
  have hmap : (μ : Measure Field).completion.map idBorel = (μ : Measure Field) :=
    (rank_step_map_completion μ measurable_id).trans Measure.map_id
  exact (hmap.symm ▸ hLp).comp_of_map hid.aemeasurable

private theorem rank_step_covariance_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {Q : X → Y} (hQ : Measurable Q) {U V : Y → ℝ}
    (hU : Measurable U) (hV : Measurable V) :
    cov[U, V; ν.map Q] = cov[U ∘ Q, V ∘ Q; ν] := by
  rw [covariance, covariance, integral_map hQ.aemeasurable hU.aestronglyMeasurable,
    integral_map hQ.aemeasurable hV.aestronglyMeasurable]
  exact integral_map hQ.aemeasurable
    ((hU.sub measurable_const).mul (hV.sub measurable_const)).aestronglyMeasurable

theorem rank_condExp_stepCovariance_of_inputs
    (h_singleTestProcess_ae_condExp : ∀ (μ : FieldLaw) (_hμ : continuum_criterion μ)
      (W : ProbabilityMeasure C(ℝ, ℝ)) (_hW : isTwoSidedWienerVar2 W)
      (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) (s t : ℝ≥0) (_hst : s ≤ t),
      let M := fun q K => (Single.singleTestProcess W f lam mu q K).toReal
      Integrable (M t) (μ : Measure Field).completion ∧
        (μ : Measure Field).completion[M t | Single.singleUsualFiltration μ s]
          =ᵐ[(μ : Measure Field).completion] M s)
    {p q : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (lam : Fin p → PositiveParameter) (nu : Fin q → PositiveParameter)
    (M : ℝ≥0 → Field → Matrix (Fin p) (Fin q) ℝ) (hM : IsRankWedgeTestVersion μ f lam nu M)
    (s t : ℝ≥0) (hs : 0 < s) (hst : s < t)
    (i k : Fin p) (j l : Fin q) :
    let τ : ℝ := (t : ℝ) - s
    let hτ : 0 < τ := sub_pos.mpr (show (s : ℝ) < (t : ℝ) from hst)
    let H := fun K => evolveWedgeProfile f 0 s hs K
    let Z := fun a b K K' => (rankStepTest a b (H K) τ hτ K').toReal
    let d := fun a b : PositiveParameter => Real.exp (-(t : ℝ) * (a.1 ^ 3 + b.1 ^ 3) / 3)
    let Δ := fun K i j => M t K i j - M s K i j
    (μ : Measure Field).completion[(fun K => Δ K i j * Δ K k l) | rankFieldFiltration μ s]
      =ᵐ[(μ : Measure Field).completion] fun K =>
        (d (lam i) (nu j) * d (lam k) (nu l)) *
          cov[Z (lam i) (nu j) K, Z (lam k) (nu l) K; (μ : Measure Field)] := by
  dsimp only
  let Ω := NullMeasurableSpace Field (μ : Measure Field)
  let ν : Measure Ω := (μ : Measure Field).completion
  let : IsProbabilityMeasure ν := ⟨show (μ : Measure Field) Set.univ = 1 from measure_univ⟩
  have hm := (rankFieldFiltration μ).le s
  let τ : ℝ := (t : ℝ) - s
  let hτ : 0 < τ := sub_pos.mpr (show (s : ℝ) < (t : ℝ) from hst)
  let Y := C(SlabPoints 0 τ, ℝ)
  let P (K : Ω) := evolveWedgeProfile f 0 s hs K
  let Q₀ : Field → Y := restrictSlab 0 τ
  let Q (K : Ω) : Y := Q₀ (shiftField 0 s K)
  let d (a b : PositiveParameter) := Real.exp (-(t : ℝ) * (a.1 ^ 3 + b.1 ^ 3) / 3)
  let J (a b : PositiveParameter) (z : C(ℝ, ℝ) × Y) := d a b * rankStepSlabTest a b hτ z
  let S (r : ℝ≥0) (a b : PositiveParameter) (K : Ω) := (rankWedgeTest a b f r K).toReal
  let B (a b : PositiveParameter) (h : C(ℝ, ℝ)) := ∫ y, J a b (h, y) ∂ν.map Q
  have hP : Measurable[rankFieldFiltration μ s] P := rank_step_profile_measurable μ f s hs
  have hQ₀ : Measurable Q₀ := Single.single_measurable_restrictSlab 0 τ
  have hshift : Measurable (shiftField 0 s) := (ContinuousMap.continuous_precomp _).measurable
  have hQ : Measurable Q := fun A hA =>
    ((hQ₀.comp hshift) hA).nullMeasurableSet (μ := (μ : Measure Field))
  have hind : Indep (rankFieldFiltration μ s) (MeasurableSpace.comap Q inferInstance) ν :=
    rank_step_shifted_slab_indep μ hμ s t hst
  have hQlaw : ν.map Q = (μ : Measure Field).map Q₀ :=
    rank_step_shifted_slab_law μ hμ s t
  have hJ (a b : PositiveParameter) : Measurable (J a b) :=
    measurable_const.mul (rank_stepSlabTest_measurable a b hτ)
  have hB (a b : PositiveParameter) : Measurable (B a b) :=
    (hJ a b).stronglyMeasurable.integral_prod_right'.measurable
  have hS (r : ℝ≥0) (hr : 0 < r) (a b : PositiveParameter) : MemLp (S r a b) 2 ν :=
    rank_step_wedge_memLp μ hμ f r hr a b
  have hST (a b : PositiveParameter) : S t a b =ᵐ[ν] fun K => J a b (P K, Q K) :=
    rank_step_ae_composition μ hμ f s t hs hst a b
  have hMean (a b : PositiveParameter) : (fun K => B a b (P K)) =ᵐ[ν] S s a b := by
    have hMarkov := (h_singleTestProcess_ae_condExp μ hμ _ rank_step_wiener f a b s t hst.le).2
    simp only [← rank_wedgeTest_eq_singleTestProcess, ← rank_fieldFiltration_eq_singleUsualFiltration] at hMarkov
    have hint : Integrable (fun K => J a b (P K, Q K)) ν :=
      ((hS t (hs.trans hst) a b).integrable (by norm_num)).congr (hST a b)
    exact (rank_step_condExp_kernel hm hP hQ hind (hJ a b) hint).symm.trans
      ((condExp_congr_ae (hST a b).symm).trans hMarkov)
  let L (z : C(ℝ, ℝ) × Y) :=
    (J (lam i) (nu j) z - B (lam i) (nu j) z.1) *
      (J (lam k) (nu l) z - B (lam k) (nu l) z.1)
  have hL : Measurable L :=
    ((hJ _ _).sub ((hB _ _).comp measurable_fst)).mul
      ((hJ _ _).sub ((hB _ _).comp measurable_fst))
  have hdiff : (fun K : Ω => L (P K, Q K)) =ᵐ[ν] fun K =>
      (S t (lam i) (nu j) K - S s (lam i) (nu j) K) *
        (S t (lam k) (nu l) K - S s (lam k) (nu l) K) := by
    filter_upwards [hST (lam i) (nu j), hST (lam k) (nu l),
      hMean (lam i) (nu j), hMean (lam k) (nu l)] with K h₁ h₂ h₃ h₄
    simp only [L, ← h₁, ← h₂, h₃, h₄]
  have hLint : Integrable (fun K : Ω => L (P K, Q K)) ν :=
    (((hS t (hs.trans hst) (lam i) (nu j)).sub (hS s hs (lam i) (nu j))).integrable_mul
      ((hS t (hs.trans hst) (lam k) (nu l)).sub (hS s hs (lam k) (nu l)))).congr hdiff.symm
  have hversion : ∀ᵐ K ∂ν, ∀ r i j, M r K i j = S r (lam i) (nu j) K := by
    change ∀ᵐ K ∂(μ : Measure Field), _
    filter_upwards [hM] with K hK r i j
    exact (ENNReal.toReal_ofReal (hK r i j).1).symm.trans (congrArg ENNReal.toReal (hK r i j).2)
  have hΔ : (fun K : Ω => (M t K i j - M s K i j) * (M t K k l - M s K k l))
      =ᵐ[ν] fun K => L (P K, Q K) := by
    apply EventuallyEq.trans _ hdiff.symm
    filter_upwards [hversion] with K hK
    rw [hK t i j, hK s i j, hK t k l, hK s k l]
  refine (condExp_congr_ae hΔ).trans ((rank_step_condExp_kernel hm hP hQ hind hL hLint).trans ?_)
  apply Eventually.of_forall
  intro K
  have hj (a b : PositiveParameter) : Measurable (fun y => J a b (P K, y)) :=
    (hJ a b).comp (measurable_const.prodMk measurable_id)
  change cov[(fun y => J (lam i) (nu j) (P K, y)),
    (fun y => J (lam k) (nu l) (P K, y)); ν.map Q] = _
  rw [hQlaw, rank_step_covariance_map hQ₀ (hj _ _) (hj _ _)]
  have hsection (a b : PositiveParameter) :
      (fun K' : Field => rankStepSlabTest a b hτ (P K, restrictSlab 0 τ K')) =
        (fun K' : Field => (rankStepTest a b (P K) τ hτ K').toReal) :=
    funext fun K' => rank_stepSlabTest_restrict a b hτ (P K) K'
  simp only [Function.comp_def, J, Q₀, covariance_const_mul_left, covariance_const_mul_right]
  rw [hsection (lam i) (nu j), hsection (lam k) (nu l)]
  change d (lam k) (nu l) * (d (lam i) (nu j) * _) = (d (lam i) (nu j) * d (lam k) (nu l)) * _
  rw [← mul_assoc, mul_comm (d (lam k) (nu l)) (d (lam i) (nu j))]

end FPPFluctuations.Landscape.Rank
