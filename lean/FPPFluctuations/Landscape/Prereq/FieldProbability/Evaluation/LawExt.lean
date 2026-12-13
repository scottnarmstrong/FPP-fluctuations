-- Adapted from cjanjigi/KPZ (Chris Janjigian), PathLaws/Measure/FiniteEvaluationExt.lean at commit 83ea996.
module

public import FPPFluctuations.Landscape.Prereq.FieldProbability.Evaluation.Marginal

import FPPFluctuations.Landscape.Prereq.FieldProbability.Evaluation.DenseBorel
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Constructions.Projective

/-! Identification of a continuous-field law from its ordered finite evaluation laws. -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace FPPFluctuations.Landscape.FieldProbability

/-- Finite evaluation laws on a dense set determine the law of a continuous field. -/
theorem eq_of_fieldMarginal_eq_on_dense {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] {D : Set X} (hD : Dense D)
    {μ ν : ProbabilityMeasure C(X, ℝ)}
    (h : ∀ (m : ℕ) (a : Fin m → D),
      fieldMarginal (fun i => (a i : X)) μ = fieldMarginal (fun i => (a i : X)) ν) :
    μ = ν := by
  let evalD : C(X, ℝ) → D → ℝ := fun f d => f d
  have hevalD : Measurable evalD :=
    Measurable.of_eval fun d => ContinuousMap.measurable_eval (d : X)
  let μD : Measure (D → ℝ) := (μ : Measure C(X, ℝ)).map evalD
  let νD : Measure (D → ℝ) := (ν : Measure C(X, ℝ)).map evalD
  let P (s : Finset D) : Measure (s → ℝ) := μD.map s.restrict
  let : IsFiniteMeasure μD := Measure.isFiniteMeasure_map (μ : Measure C(X, ℝ)) evalD
  let : ∀ s : Finset D, IsFiniteMeasure (P s) :=
    fun s => Measure.isFiniteMeasure_map μD s.restrict
  have hμ : IsProjectiveLimit μD P := fun _ => rfl
  have hν : IsProjectiveLimit νD P := by
    intro s
    let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
    let a : Fin s.card → D := fun i => (e.symm i : D)
    let select : (Fin s.card → ℝ) → (s → ℝ) := fun v d => v (e d)
    have hselect : Measurable select := Measurable.of_eval fun d => measurable_pi_apply (e d)
    have hcomp : select ∘ (fun (f : C(X, ℝ)) i => f (a i)) = s.restrict ∘ evalD := by
      funext f d
      change f ((e.symm (e d) : s) : D) = f (d : D)
      rw [e.symm_apply_apply]
    have hrestrict (ρ : ProbabilityMeasure C(X, ℝ)) :
        ((ρ : Measure C(X, ℝ)).map evalD).map s.restrict =
          ((fieldMarginal (fun i => (a i : X)) ρ : Measure (Fin s.card → ℝ))).map select := by
      rw [toMeasure_fieldMarginal, Measure.map_map (Finset.measurable_restrict s) hevalD,
        Measure.map_map hselect (measurable_fieldMarginal_eval (fun i => (a i : X))), hcomp]
    change νD.map s.restrict = μD.map s.restrict
    rw [hrestrict ν, hrestrict μ, h s.card a]
  have hpush : μD = νD := hμ.unique hν
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := field_measurableSet_exists_preimage_denseEval hD hs
  calc
    (μ : Measure C(X, ℝ)) (evalD ⁻¹' t) = μD t := (Measure.map_apply hevalD ht).symm
    _ = νD t := congrArg (fun ρ : Measure (D → ℝ) => ρ t) hpush
    _ = (ν : Measure C(X, ℝ)) (evalD ⁻¹' t) := Measure.map_apply hevalD ht

/-- Equality of finite-set evaluation laws implies equality of each ordered marginal.
The coordinate selection recovers the array's order and repeats any repeated entries. -/
theorem fieldMarginal_eq_of_map_finset_eval_eq {X : Type*} [TopologicalSpace X]
    {μ ν : ProbabilityMeasure C(X, ℝ)}
    (h : ∀ s : Finset X, (μ : Measure C(X, ℝ)).map (fun f (x : s) => f x) =
      (ν : Measure C(X, ℝ)).map (fun f (x : s) => f x))
    {m : ℕ} (a : Fin m → X) : fieldMarginal a μ = fieldMarginal a ν := by
  classical
  let s : Finset X := Finset.univ.image a
  let index (i : Fin m) : s :=
    ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let evalS : C(X, ℝ) → s → ℝ := fun f x => f x
  let select : (s → ℝ) → Fin m → ℝ := fun v i => v (index i)
  have hevalS : Measurable evalS :=
    Measurable.of_eval fun x => ContinuousMap.measurable_eval (x : X)
  have hselect : Measurable select := Measurable.of_eval fun i => measurable_pi_apply (index i)
  have harray (ρ : ProbabilityMeasure C(X, ℝ)) :
      ((ρ : Measure C(X, ℝ)).map evalS).map select =
        (fieldMarginal a ρ : Measure (Fin m → ℝ)) := by
    rw [Measure.map_map hselect hevalS, toMeasure_fieldMarginal]
    rfl
  apply ProbabilityMeasure.toMeasure_injective
  rw [← harray μ, ← harray ν, h s]

end FPPFluctuations.Landscape.FieldProbability
