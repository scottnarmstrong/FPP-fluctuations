module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import FPPFluctuations.Landscape.Main.Single.Filtration.Defs
public import FPPFluctuations.Landscape.Main.Single.Markov.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import FPPFluctuations.Landscape.Main.Single.Zero.LowerTest
import FPPFluctuations.Landscape.Main.Single.Zero.Moments
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Continuity in L¹ at the initial wedge (ls:391). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem single_zero_integral_completion (μ : FieldLaw) {g : Field → ℝ}
    (hg : AEStronglyMeasurable g (μ : Measure Field)) :
    (∫ K, g K ∂(μ : Measure Field).completion) = ∫ K, g K ∂(μ : Measure Field) := by
  let g' := hg.mk g
  have hgc : g =ᵐ[(μ : Measure Field).completion] g' := by
    rw [Measure.ae_completion]
    exact hg.ae_eq_mk
  rw [integral_congr_ae hgc, integral_congr_ae hg.ae_eq_mk]
  let forget : NullMeasurableSpace Field (μ : Measure Field) → Field := fun K => K
  have hm : Measurable forget := fun A hA => hA.nullMeasurableSet
  have hmap : (μ : Measure Field).completion.map forget = (μ : Measure Field) := by
    ext A hA
    rw [Measure.map_apply hm hA]
    rfl
  simpa only [forget, hmap] using (integral_map_of_stronglyMeasurable
    (μ := (μ : Measure Field).completion) hm hg.stronglyMeasurable_mk).symm

private theorem single_zero_tendsto_bounded_mean {ι α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {l : Filter ι} {N : ι → α → ℝ} {m : ℝ}
    (hm : ∀ t, Measurable (N t)) (hb : ∀ t K, 0 ≤ N t K ∧ N t K ≤ m)
    (hprob : ∀ ε > (0 : ℝ), Tendsto (fun t => ν {K | ε < N t K}) l (𝓝 0)) :
    Tendsto (fun t => ∫ K, N t K ∂ν) l (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb' => Eventually.of_forall fun t => hb'.trans_le
    (integral_nonneg fun K => (hb t K).1), fun b hb' => ?_⟩
  let ε := b / 2
  let D (t : ι) := {K | ε < N t K}
  have hD (t : ι) : MeasurableSet (D t) := measurableSet_lt measurable_const (hm t)
  have hmass : Tendsto (fun t => ν.real (D t)) l (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).mpr (hprob ε (half_pos hb'))
  have hlim : Tendsto (fun t => ε + ν.real (D t) * m) l (𝓝 ε) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hmass.mul_const m)
  filter_upwards [hlim.eventually (gt_mem_nhds (half_lt_self hb'))] with t ht
  have hi : Integrable (N t) ν := (integrable_const m).mono' (hm t).aestronglyMeasurable
    (ae_of_all _ fun K => by rw [Real.norm_of_nonneg (hb t K).1]; exact (hb t K).2)
  have hj : Integrable ((D t).indicator (fun _ : α => m)) ν :=
    (integrable_const m).indicator (hD t)
  refine lt_of_le_of_lt ?_ ht
  have hJ : (∫ K, (D t).indicator (fun _ => m) K ∂ν) = ν.real (D t) * m := by
    exact integral_indicator_const m (hD t)
  calc
    _ ≤ ∫ K, (fun _ => ε) K + (D t).indicator (fun _ => m) K ∂ν := ?_
    _ = _ := by
      rw [integral_add (integrable_const ε) hj, integral_const, probReal_univ, one_smul, hJ]
  refine integral_mono hi ((integrable_const ε).add hj) fun K => ?_
  by_cases hK : K ∈ D t
  · rw [indicator_of_mem hK]
    exact (hb t K).2.trans (le_add_of_nonneg_left (half_pos hb').le)
  · rw [indicator_of_notMem hK, add_zero]
    exact le_of_not_gt hK

private theorem single_zero_tendsto_loss_probability (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ))
    (hfin : ∀ᶠ t : ℝ≥0 in 𝓝 0, ∀ᵐ K ∂(μ : Measure Field),
      singleTestProcess W f lam mu t K ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ≥0 => (μ : Measure Field) {K | ε <
      max ((singleTest W lam mu (wedgeBarrier f)).toReal -
        (singleTestProcess W f lam mu t K).toReal) 0}) (𝓝 0) (𝓝 0) := by
  let m := (singleTest W lam mu (wedgeBarrier f)).toReal
  let a := (lam : ℝ) + mu
  let b := ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3
  have hδcontinuity : Continuous (fun δ : ℝ => m - Real.exp (-a * δ) * m) := by fun_prop
  have hδsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, m - Real.exp (-a * δ) * m < ε := by
    have ht : Tendsto (fun δ : ℝ => m - Real.exp (-a * δ) * m) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hδcontinuity.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    exact ht.eventually (gt_mem_nhds hε)
  have hδpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hsmall⟩ := (hδpos.and hδsmall).exists
  have htcontinuity : Continuous (fun t : ℝ≥0 =>
      m - Real.exp (-(t : ℝ) * b) * (Real.exp (-a * δ) * m)) := by fun_prop
  have htsmall : ∀ᶠ t : ℝ≥0 in 𝓝 0,
      m - Real.exp (-(t : ℝ) * b) * (Real.exp (-a * δ) * m) < ε := by
    have ht : Tendsto (fun t : ℝ≥0 => m - Real.exp (-(t : ℝ) * b) *
        (Real.exp (-a * δ) * m)) (𝓝 0) (𝓝 (m - Real.exp (-a * δ) * m)) := by
      simpa using (htcontinuity.continuousAt (x := 0)).tendsto
    exact ht.eventually (gt_mem_nhds hsmall)
  refine tendsto_const_nhds.squeeze' (tendsto_single_wedge_low_diagonal μ hμ f hδ)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [htsmall, hfin] with t ht htop
  apply measure_mono_ae
  filter_upwards [htop] with K hK
  intro hloss
  by_contra hgood
  by_cases htpos : 0 < (t : ℝ)
  · have hdiag : ∀ x ∈ f.sites, -δ ≤ fieldAt K 0 t htpos x x :=
      fun x hx => le_of_not_gt (fun h => hgood ⟨htpos, x, hx, h⟩)
    have hlow := ENNReal.toReal_mono hK (singleTestProcess_lower_of_diagonal W f lam mu
      t htpos K δ hdiag)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hlow
    have hexponent : -(t : ℝ) * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3 = -(t : ℝ) * b := by
      dsimp only [b]
      ring
    rw [hexponent] at hlow
    exact (not_lt_of_ge (max_le
      ((sub_le_sub_left hlow m).trans ht.le) hε.le)) hloss
  · have hz : t = 0 := NNReal.coe_eq_zero.mp (le_antisymm (not_lt.mp htpos) t.coe_nonneg)
    subst t
    exact hε.not_ge (by simpa [singleTestProcess_zero_value] using hloss.le)

private theorem abs_single_zero_sub (a b : ℝ) :
    |a - b| = 2 * max (b - a) 0 + (a - b) := by
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), mul_zero, zero_add]
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring

/-- The nonnegative test process is continuous in L¹ at its prescribed initial value (ls:391). -/
theorem tendsto_singleTestProcess_zero_L1_of_inputs
    (h_singleTestProcess_ae_condExp : ∀ (μ : FieldLaw) (_hμ : continuum_criterion μ)
      (W : ProbabilityMeasure C(ℝ, ℝ)) (_hW : isTwoSidedWienerVar2 W)
      (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) (s t : ℝ≥0) (_hst : s ≤ t),
      let M := fun q K => (singleTestProcess W f lam mu q K).toReal
      Integrable (M t) (μ : Measure Field).completion ∧
        (μ : Measure Field).completion[M t | singleUsualFiltration μ s] =ᵐ[(μ : Measure Field).completion]
          M s)
    (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) :
    Tendsto (fun t : ℝ≥0 => eLpNorm
      (fun K => (singleTestProcess W f lam mu t K).toReal -
        (singleTestProcess W f lam mu 0 K).toReal) 1 (μ : Measure Field))
      (𝓝 0) (𝓝 0) := by
  let ν := (μ : Measure Field)
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ : Measure Field))
  let M (t : ℝ≥0) (K : Field) := (singleTestProcess W f lam mu t K).toReal
  let m := (singleTest W lam mu (wedgeBarrier f)).toReal
  let N (t : ℝ≥0) (K : Field) := max (m - M t K) 0
  have hm (K : Field) : M 0 K = m := congrArg ENNReal.toReal (singleTestProcess_zero_value W f lam mu K)
  have hM (t : ℝ≥0) : Measurable (M t) :=
    (measurable_singleTestProcess_borel W f lam mu t).ennreal_toReal
  have hN (t : ℝ≥0) : Measurable (N t) := (measurable_const.sub (hM t)).max measurable_const
  have hNbound (t : ℝ≥0) (K : Field) : 0 ≤ N t K ∧ N t K ≤ m :=
    ⟨le_max_right _ _, max_le (sub_le_self _ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg⟩
  have hNint (t : ℝ≥0) : Integrable (N t) ν :=
    (integrable_const m).mono' (hN t).aestronglyMeasurable (ae_of_all _ fun K => by
      rw [Real.norm_of_nonneg (hNbound t K).1]
      exact (hNbound t K).2)
  obtain ⟨G, _, hGnonneg, hG, henv⟩ :=
    exists_singleTestProcess_moment_envelope μ hμ.2.2.2.1 W hW f lam mu 1 zero_lt_one
  have hnear : ∀ᶠ t : ℝ≥0 in 𝓝 0, (t : ℝ) ≤ 1 :=
    (NNReal.continuous_coe.continuousAt.tendsto.eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))).mono fun _ ht => ht.le
  have hfin : ∀ᶠ t : ℝ≥0 in 𝓝 0, ∀ᵐ K ∂ν, singleTestProcess W f lam mu t K ≠ ⊤ := by
    filter_upwards [hnear] with t ht
    filter_upwards [henv] with K hK
    exact ((hK t ht).trans_lt ENNReal.ofReal_lt_top).ne
  have hn := single_zero_tendsto_bounded_mean hN hNbound
    (fun ε hε => single_zero_tendsto_loss_probability μ hμ.2.2.2.1 W f lam mu hfin hε)
  have hmean (t : ℝ≥0) : (∫ K, M t K ∂ν) = ∫ K, M 0 K ∂ν := by
    let νc := ν.completion
    let : IsProbabilityMeasure νc := ⟨show ν univ = 1 from measure_univ⟩
    have hcond := (h_singleTestProcess_ae_condExp μ hμ W hW f lam mu 0 t zero_le).2
    rw [← single_zero_integral_completion μ (hM t).aestronglyMeasurable,
      ← single_zero_integral_completion μ (hM 0).aestronglyMeasurable]
    exact (integral_condExp ((singleUsualFiltration μ).le 0)).symm.trans (integral_congr_ae hcond)
  have hintG : Integrable G ν := by simpa only [Real.rpow_one] using hG 1 zero_lt_one
  have hMt (t : ℝ≥0) (ht : (t : ℝ) ≤ 1) : Integrable (M t) ν := by
    refine hintG.mono' (hM t).aestronglyMeasurable ?_
    filter_upwards [henv] with K hK
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (hGnonneg K) (hK t ht)
  have heq : ∀ᶠ t : ℝ≥0 in 𝓝 0,
      eLpNorm (fun K => M t K - M 0 K) 1 ν =
        ENNReal.ofReal (2 * ∫ K, N t K ∂ν) := by
    filter_upwards [hnear] with t ht
    have h0 := hMt 0 (by simp)
    have hdiff : Integrable (fun K => M t K - M 0 K) ν := (hMt t ht).sub h0
    rw [eLpNorm_one_eq_lintegral_enorm hdiff.aestronglyMeasurable]
    simp_rw [Real.enorm_eq_ofReal_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff.abs (ae_of_all _ fun _ => abs_nonneg _)]
    congr 1
    have habs : (fun K => |M t K - M 0 K|) = fun K => 2 * N t K + (M t K - M 0 K) := by
      funext K
      rw [abs_single_zero_sub]
      simp only [N, hm]
    rw [habs, integral_add ((hNint t).const_mul 2) hdiff, integral_const_mul,
      integral_sub (hMt t ht) h0, hmean, sub_self, add_zero]
  have hlim : Tendsto (fun t => ENNReal.ofReal (2 * ∫ K, N t K ∂ν)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hn.const_mul (2 : ℝ))
  exact hlim.congr' (EventuallyEq.symm heq)

end FPPFluctuations.Landscape.Single
