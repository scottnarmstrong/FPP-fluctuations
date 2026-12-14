module

public import KPZDirectedLandscape.Frozen.Defs.EvolveWedgeProfile
public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw
import FPPFluctuations.Landscape.Main.Profiles.Adjacent.Slice
import FPPFluctuations.Landscape.Main.Profiles.Grid.HistoryLaw
import FPPFluctuations.Landscape.Main.Profiles.GridLimit.Readouts
import KPZDirectedLandscape.Defs.DirectedLawLemmas
import KPZDirectedLandscape.FieldProbability.Evaluation.LawExt
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Rat

/-!
# Joint profile law from a common finite wedge

Finite-grid histories identify joint evaluations in the limit of dense joins.
This uses the wedge evolution and metric composition from landscape.tex
lines 149–154, 182–184 and 734–741, with the inherited one-step law from MQR (4.7).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Profiles

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability

private theorem exists_sameStart_grids {m : ℕ} (y : Fin m → ℝ) :
    ∃ (A : ℕ → Finset ℝ), (∀ n, (A n).Nonempty) ∧ Monotone A ∧
      Dense (⋃ n, (A n : Set ℝ)) ∧ ∀ n i, y i ∈ A n := by
  classical
  let q : ℕ → ℝ := fun n => (↑((Encodable.decode (α := ℚ) n).getD 0) : ℝ)
  let A : ℕ → Finset ℝ := fun n =>
    insert 0 ((Finset.univ.image y) ∪ ((Finset.range n).image q))
  refine ⟨A, fun n => ⟨0, Finset.mem_insert_self _ _⟩, ?_, ?_, ?_⟩
  · intro a b hab
    exact Finset.insert_subset_insert 0
      (Finset.union_subset_union (fun _ hx => hx)
        (Finset.image_mono q (Finset.range_mono hab)))
  · apply (Rat.denseRange_cast : DenseRange (fun r : ℚ => (r : ℝ))).mono
    rintro _ ⟨r, rfl⟩
    obtain ⟨j, hj⟩ := Encodable.surjective_decode_getD ℚ 0 r
    refine mem_iUnion.mpr ⟨j + 1, ?_⟩
    have hjq : q j = (r : ℝ) := congrArg (fun r : ℚ => (r : ℝ)) hj
    have hjmem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_self j)
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hjmem, hjq⟩))
  · intro n i
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

private theorem continuous_sameStart_history {A : Finset ℝ} (hA : A.Nonempty)
    {k : ℕ} (s : ℝ) (t : Fin (k + 1) → ℝ) (hst : s < t 0)
    (ht : StrictMono t) (h : FiniteWedge) :
    Continuous (wedgeGridHistory hA s t hst ht h) := by
  let v (K : Field) (y : A) := evolveWedge K h s (t 0) hst y
  let S (K : Field) (j : Fin k) :=
    profileSlice (t j.castSucc) (t j.succ) (ht j.castSucc_lt_succ) K
  have hv : Continuous v := continuous_pi fun y =>
    (continuous_eval_const (y : ℝ)).comp (continuous_evolveWedgeProfile h s (t 0) hst)
  have hS : Continuous S := continuous_pi fun j =>
    continuous_profileSlice (t j.castSucc) (t j.succ) (ht j.castSucc_lt_succ)
  exact (continuous_wedgeGridScan hA k).comp (hv.prodMk hS)

private theorem map_sameStart_evaluations_eq (μ ν : FieldLaw)
    (hμ : IsDLLaw μ) (hν : IsDLLaw ν)
    {k m : ℕ} (s : ℝ) (t : Fin (k + 1) → ℝ) (hst : ∀ i, s < t i)
    (ht : StrictMono t) (h : FiniteWedge) (a : Fin m → Fin (k + 1) × ℝ) :
    μ.map (fun (K : Field) i => evolveWedgeProfile h s (t (a i).1) (hst (a i).1) K (a i).2) =
      ν.map (fun (K : Field) i => evolveWedgeProfile h s (t (a i).1) (hst (a i).1) K (a i).2) := by
  let y (i : Fin m) := (a i).2
  obtain ⟨A, hne, hmono, hdense, hy⟩ := exists_sameStart_grids y
  let project (n : ℕ) (v : Fin (k + 1) → A n → ℝ) (i : Fin m) :=
    v (a i).1 ⟨y i, hy n i⟩
  have hp (n : ℕ) : Continuous (project n) := continuous_pi fun i =>
    (continuous_apply (⟨y i, hy n i⟩ : A n)).comp (continuous_apply (a i).1)
  let X (n : ℕ) := project n ∘ wedgeGridHistory (hne n) s t (hst 0) ht h
  let Z (K : Field) (i : Fin m) :=
    evolveWedgeProfile h s (t (a i).1) (hst (a i).1) K (y i)
  have hhist (n : ℕ) := (continuous_sameStart_history (hne n) s t (hst 0) ht h).measurable
  have hX (n : ℕ) : Measurable (X n) := (hp n).measurable.comp (hhist n)
  have hZ : Measurable Z := (continuous_pi fun i =>
    (continuous_eval_const (y i)).comp
      (continuous_evolveWedgeProfile h s (t (a i).1) (hst (a i).1))).measurable
  have hgrid (n : ℕ) : μ.map (X n) = ν.map (X n) := by
    have hlaw := congrArg ProbabilityMeasure.toMeasure
      (map_wedge_grid_history_eq_of_isDLLaw μ ν hμ hν (hne n) s t (hst 0) ht h)
    apply ProbabilityMeasure.toMeasure_injective
    change (μ : Measure Field).map (X n) = (ν : Measure Field).map (X n)
    rw [← Measure.map_map (hp n).measurable (hhist n),
      ← Measure.map_map (hp n).measurable (hhist n)]
    exact congrArg (Measure.map (project n)) hlaw
  have hlimit (law : FieldLaw) (hc : IsDLLaw law) :
      Tendsto (fun n => law.map (X n)) atTop (𝓝 (law.map Z)) := by
    have hae : ∀ᵐ K ∂(law : Measure Field), Tendsto (fun n => X n K) atTop (𝓝 (Z K)) := by
      filter_upwards [tendsto_wedge_grid_readouts_of_metric_composition law hc.2.1
        s t (hst 0) ht h A hne hmono hdense y hy] with K hK
      refine tendsto_pi_nhds.mpr fun i => ?_
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hK (a i).1) i
    exact (tendstoInDistribution_of_ae_tendsto
      (fun n => (hX n).aemeasurable) hZ.aemeasurable hae).tendsto
  exact tendsto_nhds_unique_of_forall (hlimit μ hμ) (hlimit ν hν) hgrid

private def glueSameStartProfiles {k : ℕ} (f : Fin k → C(ℝ, ℝ)) : C(Fin k × ℝ, ℝ) :=
  ⟨fun p => f p.1 p.2, continuous_prod_of_discrete_left.mpr fun i => (f i).continuous⟩

private theorem continuous_glueSameStartProfiles {k : ℕ} :
    Continuous (glueSameStartProfiles (k := k)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun p : Fin k × ((Fin k → C(ℝ, ℝ)) × ℝ) => p.2.1 p.1 p.2.2) :=
    continuous_prod_of_discrete_left.mpr fun i =>
      ((continuous_apply i).comp continuous_fst).eval continuous_snd
  exact h.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

/-- The joint profiles from a common finite wedge have determined law at increasing times. -/
theorem map_same_start_wedge_profiles_eq_of_isDLLaw (μ ν : FieldLaw)
    (hμ : IsDLLaw μ) (hν : IsDLLaw ν)
    (k : ℕ) (s : ℝ) (t : Fin k → ℝ) (hst : ∀ i, s < t i)
    (ht : StrictMono t) (h : FiniteWedge) :
    let profiles := fun (K : Field) i => evolveWedgeProfile h s (t i) (hst i) K
    μ.map profiles = ν.map profiles := by
  intro profiles
  cases k with
  | zero =>
    have hconst : profiles = fun _ => profiles 0 := by
      funext K i
      exact Fin.elim0 i
    apply ProbabilityMeasure.toMeasure_injective
    rw [hconst]
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_const, measure_univ,
      one_smul]
  | succ k =>
    have hprofiles : Measurable profiles := (continuous_pi fun i =>
      continuous_evolveWedgeProfile h s (t i) (hst i)).measurable
    let glue : Field → C(Fin (k + 1) × ℝ, ℝ) := glueSameStartProfiles ∘ profiles
    have hglue : Measurable glue := continuous_glueSameStartProfiles.measurable.comp hprofiles
    have hglued : μ.map glue = ν.map glue := by
      apply eq_of_fieldMarginal_eq_on_dense (D := univ) dense_univ
      intro m a
      let eval (f : C(Fin (k + 1) × ℝ, ℝ)) (i : Fin m) := f (a i)
      have he : Measurable eval := measurable_fieldMarginal_eval fun i => (a i).val
      apply ProbabilityMeasure.toMeasure_injective
      simp only [toMeasure_fieldMarginal, ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map he hglue, Measure.map_map he hglue]
      exact congrArg ProbabilityMeasure.toMeasure
        (map_sameStart_evaluations_eq μ ν hμ hν s t hst ht h (fun i => (a i).val))
    let restrict (f : C(Fin (k + 1) × ℝ, ℝ)) (i : Fin (k + 1)) : C(ℝ, ℝ) :=
      f.comp ⟨fun y => (i, y), continuous_const.prodMk continuous_id⟩
    have hr : Measurable restrict := (continuous_pi fun i =>
      ContinuousMap.continuous_precomp ⟨fun y => (i, y), continuous_const.prodMk continuous_id⟩).measurable
    have hrestrict : restrict ∘ glue = profiles := by
      funext K i
      ext y
      rfl
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [← hrestrict, ← Measure.map_map hr hglue, ← Measure.map_map hr hglue]
    exact congrArg (Measure.map restrict ∘ ProbabilityMeasure.toMeasure) hglued

end FPPFluctuations.Landscape.Profiles
