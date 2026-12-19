module

public import FPPFluctuations.Frozen.Landscape.Defs.InstLocallyCompactSpaceR4up
public import FPPFluctuations.Frozen.Landscape.Defs.ShearField
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import KPZDirectedLandscape.FieldProbability.Weak.Polish
import KPZDirectedLandscape.FieldProbability.Weak.Sequence
import Mathlib.Order.Interval.Set.OrdConnected

/-! Weak limits of the laws of pairs of random fields: tightness of the pair follows from
tightness of the marginals (landscape.tex, proof of Corollary 10.3). -/

public section

namespace FPPFluctuations.Landscape.Angles

open KPZDirectedLandscape
open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Pairs of random elements with tight marginals are tight. -/
theorem angles_pair_tight {Ω A B ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [TopologicalSpace A] [MeasurableSpace A] [TopologicalSpace B] [MeasurableSpace B]
    [T2Space A] [T2Space B] [OpensMeasurableSpace A] [OpensMeasurableSpace B]
    {X : ι → Ω → A} {Y : ι → Ω → B} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (htX : IsTightMeasureSet (range fun n => P.map (X n)))
    (htY : IsTightMeasureSet (range fun n => P.map (Y n))) :
    IsTightMeasureSet (range fun n => P.map (fun w => (X n w, Y n w))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at *
  intro ε hε
  obtain ⟨K, hK, hKP⟩ := htX (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨L, hL, hLP⟩ := htY (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Measure.map_apply ((hX n).prodMk (hY n)) (hK.measurableSet.prod hL.measurableSet).compl]
  calc
    _ ≤ P (X n ⁻¹' Kᶜ ∪ Y n ⁻¹' Lᶜ) := by
      apply measure_mono
      intro w hw
      by_contra h
      simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at h
      exact hw h
    _ ≤ P (X n ⁻¹' Kᶜ) + P (Y n ⁻¹' Lᶜ) := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add
      ((Measure.le_map_apply (hX n).aemeasurable _).trans (hKP _ (mem_range_self n)))
      ((Measure.le_map_apply (hY n).aemeasurable _).trans (hLP _ (mem_range_self n)))
    _ = ε := ENNReal.add_halves ε

/-- A sequence of pairs of fields with tight marginals converges as soon as each of its
subsequential weak limits is the prescribed law. -/
theorem angles_pair_tendsto {μ : ℕ+ → ProbabilityMeasure (Field × Field)}
    {ν : ProbabilityMeasure (Field × Field)}
    (ht : IsTightMeasureSet (range fun n => (μ n : Measure (Field × Field))))
    (huniq : ∀ (η : ProbabilityMeasure (Field × Field)) (k : ℕ+ → ℕ+), StrictMono k →
      Tendsto (μ ∘ k) atTop (𝓝 η) → η = ν) : Tendsto μ atTop (𝓝 ν) := by
  let : PolishSpace Field := FieldProbability.polishSpace_continuousMap_real _
  let o := OrderIso.pnatIsoNat
  have h : Tendsto (μ ∘ o.symm) atTop (𝓝 ν) := by
    apply FieldProbability.tendsto_of_tight_of_subseq_eq
    · refine ht.subset ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨o.symm n, rfl⟩
    · intro η k hk hlim
      refine huniq η (o.symm ∘ k ∘ o) (o.symm.strictMono.comp (hk.comp o.strictMono)) ?_
      exact hlim.comp o.tendsto_atTop
  have := h.comp o.tendsto_atTop
  simpa only [Function.comp_def, OrderIso.symm_apply_apply] using this

end FPPFluctuations.Landscape.Angles

end
