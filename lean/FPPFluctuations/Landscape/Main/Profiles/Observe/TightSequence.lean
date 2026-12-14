module

public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.Tight

import KPZDirectedLandscape.FieldProbability.Weak.Polish
import KPZDirectedLandscape.FieldProbability.Weak.Sequence
import Mathlib.Order.Filter.AtTopBot.Map
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Convergence of law observables from tightness and subsequential identification
(landscape.tex lines 123–129 and 1081–1083). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

universe u

namespace FPPFluctuations.Landscape.Profiles

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability

private theorem polishSpace_observeField : PolishSpace Field := by
  have hopen : IsOpen {z : ℝ × ℝ × ℝ × ℝ | z.2.1 < z.2.2.2} :=
    isOpen_lt (continuous_fst.comp continuous_snd)
      (continuous_snd.comp (continuous_snd.comp continuous_snd))
  let : LocallyCompactSpace R4up := hopen.locallyCompactSpace
  exact polishSpace_continuousMap_real R4up

/-- An observable that is continuous at each allowed subsequential limit
and constant on the allowed set converges along the tight sequence. -/
theorem tendsto_observe_of_tight_of_subseq_mem
    (laws : ℕ+ → FieldLaw)
    (htight : IsTightMeasureSet (range fun n => (laws n : Measure Field)))
    (D : Set FieldLaw)
    (hcluster : ∀ (ν : FieldLaw) (subseq : ℕ+ → ℕ+), StrictMono subseq →
      Tendsto (laws ∘ subseq) atTop (𝓝 ν) → ν ∈ D)
    (μ : FieldLaw) (_hμ : μ ∈ D)
    (E : Type u) [TopologicalSpace E] (observe : FieldLaw → E)
    (hcont : ∀ ν ∈ D, ContinuousAt observe ν)
    (hconst : ∀ ν ∈ D, observe ν = observe μ) :
    Tendsto (observe ∘ laws) atTop (𝓝 (observe μ)) := by
  let e := OrderIso.pnatIsoNat
  let natLaws : ℕ → FieldLaw := laws ∘ e.symm
  suffices h : Tendsto (observe ∘ natLaws) atTop (𝓝 (observe μ)) by
    simpa only [natLaws, Function.comp_def, OrderIso.symm_apply_apply] using
      h.comp e.tendsto_atTop
  by_contra h
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨k, hk, havoid⟩ := extraction_of_frequently_atTop hfreq
  have hktight : IsTightMeasureSet (range fun n => ((natLaws ∘ k) n : Measure Field)) :=
    htight.subset (range_comp_subset_range (e.symm ∘ k) (fun n => (laws n : Measure Field)))
  let : PolishSpace Field := polishSpace_observeField
  obtain ⟨ν, j, hj, hlim⟩ := exists_subseq_tendsto_of_tight (natLaws ∘ k) hktight
  -- Express the extracted subsequence in the original positive-integer indices.
  let subseq : ℕ+ → ℕ+ := e.symm ∘ k ∘ j ∘ e
  have hsubseq : StrictMono subseq :=
    e.symm.strictMono.comp (hk.comp (hj.comp e.strictMono))
  have hν : ν ∈ D := hcluster ν subseq hsubseq (hlim.comp e.tendsto_atTop)
  have hobs : Tendsto (observe ∘ ((natLaws ∘ k) ∘ j)) atTop (𝓝 (observe μ)) := by
    rw [← hconst ν hν]
    exact (hcont ν hν).tendsto.comp hlim
  obtain ⟨n, hn⟩ := (hobs.eventually_mem hU).exists
  exact havoid (j n) hn

end FPPFluctuations.Landscape.Profiles
