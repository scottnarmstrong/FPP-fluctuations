module

public import FPPFluctuations.Landscape.Main.Single.Martingale.PositiveTime
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import FPPFluctuations.Landscape.Main.Single.Martingale.Upcrossings
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! The continuous real version and its maximum moments on compact time intervals (ls:387–391). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem single_integrable_completion (μ : FieldLaw) {g : Field → ℝ}
    (hg : Integrable g (μ : Measure Field)) : Integrable g (μ : Measure Field).completion := by
  let m₀ : MeasurableSpace Field := inferInstance
  let m₁ : MeasurableSpace (NullMeasurableSpace Field (μ : Measure Field)) := inferInstance
  let ν : @Measure Field m₁ := (μ : Measure Field).completion
  have hle : m₀ ≤ m₁ := fun _ hs => hs.nullMeasurableSet
  have htrim : ν.trim hle = (μ : Measure Field) := by
    apply Measure.ext
    intro s hs
    rw [trim_measurableSet_eq hle hs]
    rfl
  exact integrable_of_integrable_trim hle (htrim.symm ▸ hg)

private theorem measurableSet_single_usual_null (μ : FieldLaw) (t : ℝ≥0)
    {s : Set Field} (hs : (μ : Measure Field).completion s = 0) :
    MeasurableSet[singleUsualFiltration μ t] s := by
  unfold singleUsualFiltration
  rw [Filtration.rightCont_eq]
  have hle : MeasurableSpace.generateFrom {S | (μ : Measure Field) S = 0} ≤
      ⨅ u > t, singleAugmentedSlab μ u := le_iInf₂ fun _ _ => le_sup_right
  exact hle s (MeasurableSpace.measurableSet_generateFrom hs)

private theorem measurable_single_compact_maximum {Ω : Type*} [MeasurableSpace Ω]
    {M : ℝ≥0 → Ω → ℝ} (hM : ∀ t, Measurable (M t))
    (hcont : ∀ ω, Continuous (fun t => M t ω)) (T : ℝ≥0) :
    Measurable (fun ω => ⨆ t : Icc (0 : ℝ≥0) T, M t ω) := by
  let S := Icc (0 : ℝ≥0) T
  have : Nonempty S := ⟨⟨0, le_rfl, zero_le⟩⟩
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq S
  have hEq (ω : Ω) : (⨆ t : S, M t ω) = ⨆ n, M (d n) ω := by
    let g (t : S) := M t ω
    have hg : Continuous g := (hcont ω).comp continuous_subtype_val
    have hB : BddAbove (range g) := (isCompact_range hg).bddAbove
    have hD : BddAbove (range (fun n => g (d n))) := hB.mono (by
      rintro _ ⟨n, rfl⟩
      exact mem_range_self (d n))
    apply le_antisymm
    · apply ciSup_le
      intro t
      have hclosed : IsClosed {s : S | g s ≤ ⨆ n, g (d n)} :=
        isClosed_le hg continuous_const
      have hsubset : range d ⊆ {s : S | g s ≤ ⨆ n, g (d n)} := by
        rintro _ ⟨n, rfl⟩
        exact le_ciSup hD n
      exact closure_minimal hsubset hclosed (hd t)
    · exact ciSup_le fun n => le_ciSup hB (d n)
  change Measurable (fun ω => ⨆ t : S, M t ω)
  rw [funext hEq]
  exact Measurable.iSup fun n => hM (d n)

/-- The continuous real martingale version and its finite maximum moments (ls:387–391),
conditional on the prescribed KM1-MARKOV and KM1-ZERO theorems. -/
theorem exists_continuous_singleTest_martingale_of_inputs
    (h_singleTestProcess_ae_condExp :
      ∀ (μ : FieldLaw) (_hμ : continuum_criterion μ)
        (W : ProbabilityMeasure C(ℝ, ℝ)) (_hW : isTwoSidedWienerVar2 W)
        (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) (s t : ℝ≥0) (_hst : s ≤ t),
        let M := fun q K => (singleTestProcess W f lam mu q K).toReal
        Integrable (M t) (μ : Measure Field).completion ∧
          (μ : Measure Field).completion[M t | singleUsualFiltration μ s]
            =ᵐ[(μ : Measure Field).completion] M s)
    (h_tendsto_singleTestProcess_zero_L1 :
      ∀ (μ : FieldLaw) (_hμ : continuum_criterion μ)
        (W : ProbabilityMeasure C(ℝ, ℝ)) (_hW : isTwoSidedWienerVar2 W)
        (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)),
        Tendsto (fun t : ℝ≥0 => eLpNorm
          (fun K => (singleTestProcess W f lam mu t K).toReal -
            (singleTestProcess W f lam mu 0 K).toReal) 1 (μ : Measure Field))
          (𝓝 0) (𝓝 0))
    (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) :
    ∃ M : ℝ≥0 → Field → ℝ,
      Martingale M (singleUsualFiltration μ) (μ : Measure Field).completion ∧
      (∀ K, Continuous (fun t => M t K)) ∧ (∀ t K, 0 ≤ M t K) ∧
      (∀ᵐ K ∂(μ : Measure Field).completion, ∀ t,
        ENNReal.ofReal (M t K) = singleTestProcess W f lam mu t K) ∧
      ∀ (T : ℝ≥0) (p : ℝ), 0 < p →
        Integrable (fun K => (⨆ t : Icc (0 : ℝ≥0) T, M t K) ^ p)
          (μ : Measure Field).completion := by
  classical
  let ν := (μ : Measure Field).completion
  have hν : IsFiniteMeasure ν := ⟨measure_lt_top (μ : Measure Field) univ⟩
  let X (t : ℝ≥0) (K : Field) := (singleTestProcess W f lam mu t K).toReal
  have hgeo := hμ.2.2.2.1
  have hX : Martingale X (singleUsualFiltration μ) ν :=
    ⟨stronglyAdapted_singleTestProcess μ W f lam mu,
      fun s t hst => (h_singleTestProcess_ae_condExp μ hμ W hW f lam mu s t hst).2⟩
  have hX₀ (t : ℝ≥0) (K : Field) : 0 ≤ X t K := ENNReal.toReal_nonneg
  have hpos : ∀ᵐ K ∂ν, (∀ t, singleTestProcess W f lam mu t K ≠ ⊤) ∧
      ContinuousOn (fun t => X t K) (Ioi 0) :=
    ae_single_martingale_positiveTime μ hgeo W hW f lam mu
  obtain ⟨B, _, hB₀, hB, hwindow⟩ := exists_single_martingale_window μ hgeo W hW f lam mu
    1 zero_lt_one
  have hBint : Integrable B ν :=
    single_integrable_completion μ (by simpa only [Real.rpow_one] using hB 1 zero_lt_one)
  have hbound : ∀ᵐ K ∂ν, ∀ t ≤ 1, X t K ≤ B K := by
    filter_upwards [show ∀ᵐ K ∂ν, _ from hwindow] with K hK
    intro t ht
    simpa only [ENNReal.toReal_ofReal (hB₀ K)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK.1 t ht)
  have hright := @ae_single_martingale_rightLimit _ _ _ hν _ _ hX hX₀
    (hpos.mono fun _ h => h.2) B hBint hbound
  have hmeasure : TendstoInMeasure ν X (𝓝[>] 0) (X 0) := by
    have hraw : TendstoInMeasure (μ : Measure Field) X (𝓝 0) (X 0) :=
      tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
        (h_tendsto_singleTestProcess_zero_L1 μ hμ W hW f lam mu)
    intro ε hε
    exact (hraw ε hε).mono_left nhdsWithin_le_nhds
  obtain ⟨q, hq, hqX⟩ := hmeasure.exists_seq_tendsto_ae'
  let good : Set Field := {K | (∀ t, singleTestProcess W f lam mu t K ≠ ⊤) ∧
      Continuous (fun t => X t K)}
  have hgood : ∀ᵐ K ∂ν, K ∈ good := by
    filter_upwards [hpos, hright, hqX] with K hK hlimit hseq
    obtain ⟨v, hv⟩ := hlimit
    have heq : v = X 0 K := tendsto_nhds_unique (hv.comp hq) hseq
    refine ⟨hK.1, continuous_iff_continuousAt.mpr fun t => ?_⟩
    by_cases ht : t = 0
    · subst t
      have hz : ContinuousWithinAt (fun t => X t K) (Ioi 0) 0 := by
        change Tendsto (fun t => X t K) (𝓝[>] 0) (𝓝 (X 0 K))
        rwa [heq] at hv
      have hu : insert (0 : ℝ≥0) (Ioi 0) = univ := by
        ext t
        simp only [mem_insert_iff, mem_Ioi, mem_univ, iff_true]
        exact eq_or_lt_of_le (zero_le (a := t)) |>.elim (fun h => Or.inl h.symm) Or.inr
      simpa only [hu, continuousWithinAt_univ] using hz.insert
    · have hp : (0 : ℝ≥0) < t := pos_iff_ne_zero.mpr ht
      exact (hK.2 t hp).continuousAt (Ioi_mem_nhds hp)
  have hnull : ν goodᶜ = 0 :=
    (ae_iff (μ := ν) (p := fun K => K ∈ good)).mp hgood
  let M (t : ℝ≥0) (K : Field) := if K ∈ good then X t K else 0
  have hMeq (t : ℝ≥0) : M t =ᵐ[ν] X t :=
    hgood.mono fun _ h => ite_eq_left h
  have hMcont (K : Field) : Continuous (fun t => M t K) := by
    by_cases h : K ∈ good
    · simpa only [M, ite_eq_left h] using h.2
    · simpa only [M, ite_eq_right h] using
        (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  have hM₀ (t : ℝ≥0) (K : Field) : 0 ≤ M t K := by
    by_cases h : K ∈ good
    · simp only [M, ite_eq_left h, hX₀]
    · simp only [M, ite_eq_right h, le_rfl]
  have hadapted : StronglyAdapted (singleUsualFiltration μ) M := by
    intro t
    have hgc : MeasurableSet[singleUsualFiltration μ 0] goodᶜ :=
      measurableSet_single_usual_null μ 0 hnull
    have hg₀ : MeasurableSet[singleUsualFiltration μ 0] good := by
      rw [← compl_compl good]
      exact hgc.compl
    have hg : MeasurableSet[singleUsualFiltration μ t] good :=
      (singleUsualFiltration μ).mono (zero_le (a := t)) good hg₀
    exact (Measurable.ite hg (hX.stronglyAdapted t).measurable
      (measurable_const (a := (0 : ℝ)))).stronglyMeasurable
  have hM : Martingale M (singleUsualFiltration μ) ν := by
    apply martingale_iff.mpr
    have he (s t : ℝ≥0) (hst : s ≤ t) :
        ν[M t | singleUsualFiltration μ s] =ᵐ[ν] M s :=
      (condExp_congr_ae (hMeq t)).trans ((hX.2 s t hst).trans (hMeq s).symm)
    have hi (t : ℝ≥0) : Integrable (M t) ν := (hX.integrable t).congr (hMeq t).symm
    exact ⟨⟨hadapted, fun s t hst => (he s t hst).le, hi⟩,
      ⟨hadapted, fun s t hst => (he s t hst).symm.le, hi⟩⟩
  refine ⟨M, hM, hMcont, hM₀, ?_, ?_⟩
  · filter_upwards [hgood] with K hK
    intro t
    rw [show M t K = X t K from ite_eq_left hK, ENNReal.ofReal_toReal (hK.1 t)]
  · intro T p hp
    obtain ⟨D, _, hD₀, hD, hwin⟩ := exists_single_martingale_window μ hgeo W hW f lam mu
      (T + 1) (by positivity)
    have hmeas : Measurable (fun K : NullMeasurableSpace Field (μ : Measure Field) =>
        ⨆ t : Icc (0 : ℝ≥0) T, M t K) :=
      measurable_single_compact_maximum
        (fun t => (hM.stronglyMeasurable t).measurable.le ((singleUsualFiltration μ).le t)) hMcont T
    refine (single_integrable_completion μ (hD p hp)).mono'
      (hmeas.pow_const p).aestronglyMeasurable ?_
    have : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
    filter_upwards [hgood, show ∀ᵐ K ∂ν, _ from hwin] with K hK hwinK
    have hle (t : Icc (0 : ℝ≥0) T) : M t K ≤ D K := by
      rw [show M t K = X t K from ite_eq_left hK]
      simpa only [ENNReal.toReal_ofReal (hD₀ K)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (hwinK.1 t (t.2.2.trans (le_add_of_nonneg_right zero_le_one)))
    have hsup := ciSup_le hle
    have hnonneg : 0 ≤ ⨆ t : Icc (0 : ℝ≥0) T, M t K :=
      (hM₀ 0 K).trans (le_ciSup ⟨D K, by rintro _ ⟨t, rfl⟩; exact hle t⟩
        (⟨0, le_rfl, zero_le⟩ : Icc (0 : ℝ≥0) T))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnonneg _)]
    exact Real.rpow_le_rpow hnonneg hsup hp.le

end FPPFluctuations.Landscape.Single
