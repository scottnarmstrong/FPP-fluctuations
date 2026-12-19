module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Data.PNat.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.PNat.Order
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Joint convergence in law of a convergent sequence and of variables that are, outside events
of small probability, close to a limit map whenever the first variable is close to its argument.
This takes the place of the almost sure coupling in the proof of Corollary 10.2
(landscape.tex line 1128). -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace FPPFluctuations.Landscape.NearGeodesics

/-- Countably many events, each of small probability for large indices once its parameter is
chosen, hold together outside one event of small probability, each from some index on. -/
theorem exists_common_event {Ω J α : Type*} [MeasurableSpace Ω] [Countable J] (P : Measure Ω)
    (B : J → α → ℕ+ → Set Ω) {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hB : ∀ j, ∀ δ : ℝ, 0 < δ → ∃ a, ∀ᶠ n in atTop, P (B j a n) ≤ ENNReal.ofReal δ) :
    ∃ (a : J → α) (E : ℕ+ → Set Ω), (∀ n, P (E n) ≤ ε) ∧
      ∀ j, ∀ᶠ n in atTop, B j (a j) n ⊆ E n := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε J
  have h (j : J) : ∃ a, ∃ N, ∀ n ≥ N, P (B j a n) ≤ δ j := by
    obtain ⟨a, ha⟩ := hB j (δ j) (NNReal.coe_pos.2 (hδ j))
    rw [ENNReal.ofReal_coe_nnreal] at ha
    exact ⟨a, eventually_atTop.1 ha⟩
  choose a N hN using h
  refine ⟨a, fun n => ⋃ j, {w | N j ≤ n ∧ w ∈ B j (a j) n}, fun n => ?_, fun j => ?_⟩
  · refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun j => ?_).trans hsum.le)
    by_cases hj : N j ≤ n
    · exact (measure_mono fun w hw => hw.2).trans (hN j n hj)
    · simp [hj]
  · filter_upwards [eventually_ge_atTop (N j)] with n hn w hw
    exact mem_iUnion.2 ⟨j, hn, hw⟩

/-- If `X n → μ` in law and, for every `ε`, outside events of probability at most `ε` the
variable `Y n` is close to `Γ K` as soon as `X n` is close to `K`, for almost every `K`, then
`(X n, Y n)` converges in law to the image of `μ` under `K ↦ (K, Γ K)`. -/
theorem tendsto_map_prod_of_stable {Ω S T : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [HasOuterApproxClosed S]
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace (S × T)]
    {X : ℕ+ → Ω → S} {Y : ℕ+ → Ω → T} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    {μ : ProbabilityMeasure S} (hμ : Tendsto (fun n => P.map (X n)) atTop (𝓝 μ))
    {Γ : S → T} (hΓ : Measurable Γ)
    (hstab : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ E : ℕ+ → Set Ω, (∀ n, (P : Measure Ω) (E n) ≤ ε) ∧
      ∀ᵐ K ∂(μ : Measure S), ∀ U ∈ 𝓝 (Γ K), ∃ V ∈ 𝓝 K, ∀ᶠ n in atTop,
        ∀ w ∉ E n, X n w ∈ V → Y n w ∈ U) :
    Tendsto (fun n => P.map fun w => (X n w, Y n w)) atTop (𝓝 (μ.map fun K => (K, Γ K))) := by
  refine tendsto_of_forall_isOpen_le_liminf' fun O hO => ?_
  have hlim : ((μ.map fun K => (K, Γ K) : ProbabilityMeasure (S × T)) : Measure (S × T)) O =
      (μ : Measure S) {K | (K, Γ K) ∈ O} :=
    Measure.map_apply (measurable_id.prodMk hΓ) hO.measurableSet
  rw [hlim]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨E, hE, hst⟩ := hstab ε (ENNReal.coe_ne_zero.2 hε.ne')
  let W : ℕ+ → Set S := fun N => ⋃₀ {V | IsOpen V ∧ ∀ n ≥ N, ∀ w ∉ E n, X n w ∈ V →
    (X n w, Y n w) ∈ O}
  have hWo (N) : IsOpen (W N) := isOpen_sUnion fun V hV => hV.1
  have hWm : Monotone W := fun N M hNM =>
    sUnion_subset_sUnion fun V hV => ⟨hV.1, fun n hn => hV.2 n (hNM.trans hn)⟩
  have hcover : (μ : Measure S) {K | (K, Γ K) ∈ O} ≤ (μ : Measure S) (⋃ N, W N) := by
    refine measure_mono_ae ?_
    filter_upwards [hst] with K hK hKO
    obtain ⟨V₁, hV₁, U, hU, hVU⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hKO)
    obtain ⟨V₂, hV₂, hev⟩ := hK U hU
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨V, hVsub, hVo, hKV⟩ := mem_nhds_iff.1 (inter_mem hV₁ hV₂)
    exact mem_iUnion.2 ⟨N, mem_sUnion.2 ⟨V, ⟨hVo, fun n hn w hw hx =>
      hVU ⟨(hVsub hx).1, hN n hn w hw (hVsub hx).2⟩⟩, hKV⟩⟩
  refine hcover.trans ?_
  rw [hWm.measure_iUnion]
  refine iSup_le fun N => ?_
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ (hWo N)).trans ?_
  have hbd : ∀ᶠ n in atTop, ((P.map (X n) : ProbabilityMeasure S) : Measure S) (W N) ≤
      ((P.map fun w => (X n w, Y n w) : ProbabilityMeasure (S × T)) : Measure (S × T)) O + ε := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [show ((P.map (X n) : ProbabilityMeasure S) : Measure S) (W N) =
        (P : Measure Ω) (X n ⁻¹' W N) from Measure.map_apply (hX n) (hWo N).measurableSet,
      show ((P.map fun w => (X n w, Y n w) : ProbabilityMeasure (S × T)) : Measure (S × T)) O =
        (P : Measure Ω) ((fun w => (X n w, Y n w)) ⁻¹' O) from
          Measure.map_apply ((hX n).prodMk (hY n)) hO.measurableSet]
    refine (measure_mono fun w hw => ?_).trans
      ((measure_union_le _ (E n)).trans (add_le_add_right (hE n) _))
    by_cases hwE : w ∈ E n
    · exact Or.inr hwE
    · obtain ⟨V, hV, hx⟩ := mem_sUnion.1 hw
      exact Or.inl (hV.2 n hn w hwE hx)
  refine (liminf_le_liminf hbd).trans ?_
  exact (liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)).le

end FPPFluctuations.Landscape.NearGeodesics

end
