module

public import FPPFluctuations.Frozen.Landscape.Defs.InstLocallyCompactSpaceR4up
public import FPPFluctuations.Frozen.Landscape.Defs.ShearField
public import KPZDirectedLandscape.Frozen.Defs.FieldAt
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import KPZDirectedLandscape.FieldProbability.Weak.Polish
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Topology.Order.LeftRight

/-! The crossings away from time zero determine the whole field: continuity gives the crossings
with one time zero, and composition through time zero gives the crossings of it (landscape.tex,
end of the proof of Corollary 10.3). -/

public section

namespace FPPFluctuations.Landscape.Angles

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-- Crossings with both times strictly positive or both strictly negative. -/
@[expose] def anglesAway : Set R4up := {z | 0 < z.1.2.1 ∨ z.1.2.2.2 < 0}

/-- The almost sure property in `metric_composition`. -/
@[expose] def AnglesComposes (K : Field) : Prop :=
  ∀ (s u t x y : ℝ) (hsu : s < u) (hut : u < t),
    IsLUB (range fun z => fieldAt K s u hsu x z + fieldAt K u t hut z y)
      (fieldAt K s t (hsu.trans hut) x y)

/-- Two fields satisfying composition agree if they agree on a dense set of crossings away from
time zero. -/
theorem angles_field_ext {K L : Field} (hK : AnglesComposes K) (hL : AnglesComposes L)
    {D : Set R4up} (hD : anglesAway ⊆ closure D) (h : ∀ z ∈ D, K z = L z) : K = L := by
  have hclosed : IsClosed {z | K z = L z} := isClosed_eq K.continuous L.continuous
  have haway : ∀ z ∈ closure anglesAway, K z = L z := fun z hz =>
    closure_minimal (hD.trans (closure_minimal h hclosed)) hclosed hz
  have hpos (s t x y : ℝ) (hst : s < t) (hs : 0 ≤ s) :
      fieldAt K s t hst x y = fieldAt L s t hst x y := by
    apply haway
    let f (r : ℝ) : ℝ × ℝ × ℝ × ℝ := (x, s + r, y, t + r)
    let q (r : ℝ) : R4up := ⟨f r, by dsimp [f]; linarith only [hst]⟩
    have hq : Continuous q := by dsimp only [q, f]; fun_prop
    have h₀ : q 0 = ⟨(x, s, y, t), hst⟩ := Subtype.ext (by simp [q, f])
    rw [← h₀]
    refine mem_closure_of_tendsto (hq.continuousWithinAt (s := Ioi 0) (x := 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Or.inl (add_pos_of_nonneg_of_pos hs hr)
  have hneg (s t x y : ℝ) (hst : s < t) (ht : t ≤ 0) :
      fieldAt K s t hst x y = fieldAt L s t hst x y := by
    apply haway
    let f (r : ℝ) : ℝ × ℝ × ℝ × ℝ := (x, s - r, y, t - r)
    let q (r : ℝ) : R4up := ⟨f r, by dsimp [f]; linarith only [hst]⟩
    have hq : Continuous q := by dsimp only [q, f]; fun_prop
    have h₀ : q 0 = ⟨(x, s, y, t), hst⟩ := Subtype.ext (by simp [q, f])
    rw [← h₀]
    refine mem_closure_of_tendsto (hq.continuousWithinAt (s := Ioi 0) (x := 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Or.inr (sub_neg_of_lt (ht.trans_lt hr))
  ext ⟨⟨x, s, y, t⟩, hst⟩
  change fieldAt K s t hst x y = fieldAt L s t hst x y
  by_cases hs : 0 ≤ s
  · exact hpos s t x y hst hs
  by_cases ht : t ≤ 0
  · exact hneg s t x y hst ht
  rw [not_le] at hs ht
  have h₁ := hK s 0 t x y hs ht
  have h₂ := hL s 0 t x y hs ht
  simp only [hneg s 0 x _ hs le_rfl, hpos 0 t _ y ht le_rfl] at h₁
  exact h₁.unique h₂

/-- Two random fields satisfying composition are independent as soon as their finite lists of
crossings away from time zero are independent. -/
theorem angles_indep_of_away {η : Measure (Field × Field)} [IsProbabilityMeasure η]
    (h₁ : ∀ᵐ K ∂(η.map Prod.fst), AnglesComposes K)
    (h₂ : ∀ᵐ K ∂(η.map Prod.snd), AnglesComposes K)
    (hind : ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (z : ι → R4up) (z' : ι' → R4up),
      (∀ i, z i ∈ anglesAway) → (∀ i, z' i ∈ anglesAway) →
      IndepFun (fun K i => K.1 (z i)) (fun K i => K.2 (z' i)) η) :
    IndepFun Prod.fst Prod.snd η := by
  let : PolishSpace Field := FieldProbability.polishSpace_continuousMap_real _
  obtain ⟨D, hDsub, hDc, hD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace anglesAway).exists_countable_dense_subset
  let : Countable D := hDc.to_subtype
  let r (K : Field) (d : D) : ℝ := K d
  have hr : Measurable r := measurable_pi_iff.mpr fun d => ContinuousMap.measurable_eval (d : R4up)
  have hprocess : IndepFun (fun K : Field × Field => r K.1) (fun K => r K.2) η := by
    refine IndepFun.process_indepFun_process
      (fun d => (ContinuousMap.measurable_eval (d : R4up)).comp measurable_fst)
      (fun d => (ContinuousMap.measurable_eval (d : R4up)).comp measurable_snd) fun I J => ?_
    exact hind I J (fun i => i.1) (fun j => j.1) (fun i => hDsub i.1.2) (fun j => hDsub j.1.2)
  -- The restriction is injective on a Borel set of full measure for each marginal.
  have key {p : Field × Field → Field} (hp : Measurable p)
      (h : ∀ᵐ K ∂(η.map p), AnglesComposes K) (A : Set Field) (hA : MeasurableSet A) :
      ∃ B : Set (D → ℝ), MeasurableSet B ∧ p ⁻¹' A =ᵐ[η] (fun K => r (p K)) ⁻¹' B := by
    obtain ⟨T, hT, hTm, hT₀⟩ := exists_measurable_superset_of_null h
    have hinj : InjOn r Tᶜ := fun K hK L hL hKL =>
      angles_field_ext (not_not.mp fun hc => hK (hT hc)) (not_not.mp fun hc => hL (hT hc)) hD
        fun z hz => congrFun hKL ⟨z, hz⟩
    refine ⟨r '' (A ∩ Tᶜ), (hA.inter hTm.compl).image_of_measurable_injOn hr
      (hinj.mono inter_subset_right), ?_⟩
    have hae : ∀ᵐ K ∂η, p K ∈ Tᶜ := by
      rw [Measure.map_apply hp hTm] at hT₀
      exact measure_eq_zero_iff_ae_notMem.mp hT₀
    filter_upwards [hae] with K hK
    refine propext ⟨fun h => ⟨p K, ⟨h, hK⟩, rfl⟩, ?_⟩
    rintro ⟨L, ⟨hL, hLT⟩, hLK⟩
    have : L = p K := hinj hLT hK hLK
    change p K ∈ A
    rw [← this]
    exact hL
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A A' hA hA'
  obtain ⟨B, hB, h⟩ := key measurable_fst h₁ A hA
  obtain ⟨B', hB', h'⟩ := key measurable_snd h₂ A' hA'
  rw [measure_congr (h.inter h'), measure_congr h, measure_congr h']
  exact indepFun_iff_measure_inter_preimage_eq_mul.mp hprocess B B' hB hB'

end FPPFluctuations.Landscape.Angles

end
