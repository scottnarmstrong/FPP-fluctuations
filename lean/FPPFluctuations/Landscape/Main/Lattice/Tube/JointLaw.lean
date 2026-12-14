module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Tactic.Linarith

/-! Projection of the coupled field, edge and strip laws in ls:974–975. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private theorem tube_indep_of_edge_marginal {Ω B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B] {N : ℕ}
    {P : Measure Ω} {Q : Measure B} [IsProbabilityMeasure Q]
    {W : Ω → Fin N → ℝ} {V : B → Fin N → ℝ}
    (hW : Measurable W) (hV : Measurable V) (hmap : Q.map V = P.map W)
    (hind : iIndepFun (fun i w => W w i) P) :
    iIndepFun (fun i w => V w i) Q := by
  have hmW (i : Fin N) : AEMeasurable (fun w => W w i) P := ((measurable_pi_apply i).comp hW).aemeasurable
  have hmV (i : Fin N) : AEMeasurable (fun w => V w i) Q := ((measurable_pi_apply i).comp hV).aemeasurable
  refine (iIndepFun_iff_map_fun_eq_pi_map hmV).mpr (hmap.trans ?_)
  rw [hind.map_fun_eq_pi_map hmW]
  congr 1
  funext i
  change P.map ((fun v => v i) ∘ W) = Q.map ((fun v => v i) ∘ V)
  rw [← Measure.map_map (measurable_pi_apply i) hW,
    ← Measure.map_map (measurable_pi_apply i) hV, hmap]

/-- Retain the field and the edge variables on a single coupling. The strip coordinate
provides the comparison for both the whole-list and the restricted-list events. -/
theorem km4_tube_project_coupling {Ω B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B] {N k : ℕ}
    (P : Measure Ω) (μ : ProbabilityMeasure B)
    (W : Ω → Fin N → ℝ) (X : Ω → Fin k → ℝ) (Y : B → Fin k → ℝ)
    (S : (Fin N → ℝ) → Fin k → ℝ) (hW : Measurable W) (hX : Measurable X)
    (hY : Measurable Y) (hS : Measurable S)
    (hind : iIndepFun (fun i w => W w i) P)
    (hle : ∀ᵐ w ∂P, ∀ j, S (W w) j ≤ X w j)
    (ε : ℝ) (hε : 0 < ε)
    (Q : ProbabilityMeasure (B × ((Fin N → ℝ) × (Fin k → ℝ))))
    (hfst : Q.toMeasure.map Prod.fst = μ.toMeasure)
    (hsnd : Q.toMeasure.map Prod.snd = P.map (fun w => (W w, X w)))
    (hclose : Q.toMeasure {w | ε < dist (Y w.1) w.2.2} ≤ ENNReal.ofReal ε) :
    ∃ R : ProbabilityMeasure (B × (Fin N → ℝ)),
      R.toMeasure.map Prod.fst = μ.toMeasure ∧
      iIndepFun (fun i w => w.2 i) R.toMeasure ∧
      R.toMeasure {w | ∃ j, Y w.1 j + ε < S w.2 j} ≤ ENNReal.ofReal ε ∧
      ∀ (J : Set (Fin k)) (b : ℝ), 0 ≤ b →
        P {w | ∃ j ∈ J, S (W w) j < X w j} ≤ ENNReal.ofReal b →
        R.toMeasure {w | ∃ j ∈ J, S w.2 j + ε < Y w.1 j} ≤ ENNReal.ofReal (b + ε) := by
  let f : B × ((Fin N → ℝ) × (Fin k → ℝ)) → B × (Fin N → ℝ) := fun w => (w.1, w.2.1)
  have hf : Measurable f := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let R := Q.map f
  have hR : R.toMeasure = Q.toMeasure.map f := ProbabilityMeasure.toMeasure_map Q
  have hWX : Measurable (fun w => (W w, X w)) := hW.prodMk hX
  have hedge : R.toMeasure.map Prod.snd = P.map W := by
    rw [hR, Measure.map_map measurable_snd hf]
    change Q.toMeasure.map (Prod.fst ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_fst measurable_snd, hsnd,
      Measure.map_map measurable_fst hWX]
    rfl
  have hleSet : MeasurableSet {w : (Fin N → ℝ) × (Fin k → ℝ) | ∀ j, S w.1 j ≤ w.2 j} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le
      ((measurable_pi_apply j).comp (hS.comp measurable_fst))
      ((measurable_pi_apply j).comp measurable_snd)
  have hleQ : ∀ᵐ w ∂Q.toMeasure, ∀ j, S w.2.1 j ≤ w.2.2 j := by
    have hm : ∀ᵐ w ∂Q.toMeasure.map Prod.snd, ∀ j, S w.1 j ≤ w.2 j := by
      rw [hsnd, ae_map_iff hWX.aemeasurable hleSet]
      exact hle
    exact (ae_map_iff measurable_snd.aemeasurable hleSet).mp hm
  let D := {w : B × ((Fin N → ℝ) × (Fin k → ℝ)) | ε < dist (Y w.1) w.2.2}
  have hcoord {w : B × ((Fin N → ℝ) × (Fin k → ℝ))} (hw : w ∉ D) (j : Fin k) :
      |Y w.1 j - w.2.2 j| ≤ ε := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (Y w.1) w.2.2 j).trans (not_lt.mp hw)
  have hYj (j : Fin k) : Measurable (fun w : B × (Fin N → ℝ) => Y w.1 j) :=
    (measurable_pi_apply j).comp (hY.comp measurable_fst)
  have hSj (j : Fin k) : Measurable (fun w : B × (Fin N → ℝ) => S w.2 j) :=
    (measurable_pi_apply j).comp (hS.comp measurable_snd)
  refine ⟨R, ?_, tube_indep_of_edge_marginal hW measurable_snd hedge hind, ?_, ?_⟩
  · rw [hR, Measure.map_map measurable_fst hf]
    exact hfst
  · have hset : MeasurableSet {w : B × (Fin N → ℝ) | ∃ j, Y w.1 j + ε < S w.2 j} := by
      simp only [ofPred_exists]
      exact MeasurableSet.iUnion fun j => measurableSet_lt ((hYj j).add_const ε) (hSj j)
    rw [hR, Measure.map_apply_of_aemeasurable hf.aemeasurable hset]
    refine (measure_mono_ae ?_).trans hclose
    filter_upwards [hleQ] with w hw hwbad
    obtain ⟨j, hj⟩ := hwbad
    by_contra hgood
    have hj' : Y w.1 j + ε < S w.2.1 j := hj
    linarith only [hj', hw j, (abs_le.mp (hcoord hgood j)).1]
  · intro J b hb hbad
    let E := {w : (Fin N → ℝ) × (Fin k → ℝ) | ∃ j ∈ J, S w.1 j < w.2 j}
    have hE : MeasurableSet E := by
      classical
      unfold E
      simp only [ofPred_exists, ofPred_and]
      refine MeasurableSet.iUnion fun j => MeasurableSet.inter measurable_const.setOf (measurableSet_lt ?_ ?_)
      · exact (measurable_pi_apply j).comp (hS.comp measurable_fst)
      · exact (measurable_pi_apply j).comp measurable_snd
    have hset : MeasurableSet {w : B × (Fin N → ℝ) | ∃ j ∈ J, S w.2 j + ε < Y w.1 j} := by
      classical
      simp only [ofPred_exists, ofPred_and]
      exact MeasurableSet.iUnion fun j => measurable_const.setOf.inter
        (measurableSet_lt ((hSj j).add_const ε) (hYj j))
    have hbadQ : Q.toMeasure (Prod.snd ⁻¹' E) ≤ ENNReal.ofReal b := by
      rw [← Measure.map_apply_of_aemeasurable measurable_snd.aemeasurable hE, hsnd,
        Measure.map_apply_of_aemeasurable hWX.aemeasurable hE]
      exact hbad
    rw [hR, Measure.map_apply_of_aemeasurable hf.aemeasurable hset]
    calc
      _ ≤ Q.toMeasure ((Prod.snd ⁻¹' E) ∪ D) := by
        apply measure_mono
        intro w hw
        obtain ⟨j, hjJ, hj⟩ := hw
        by_cases hd : w ∈ D
        · exact Or.inr hd
        · left
          refine ⟨j, hjJ, ?_⟩
          have hj' : S w.2.1 j + ε < Y w.1 j := hj
          linarith only [hj', (abs_le.mp (hcoord hd j)).2]
      _ ≤ Q.toMeasure (Prod.snd ⁻¹' E) + Q.toMeasure D := measure_union_le _ _
      _ ≤ ENNReal.ofReal (b + ε) := by
        rw [ENNReal.ofReal_add hb hε.le]
        exact add_le_add hbadQ hclose

end FPPFluctuations.Landscape.Lattice
