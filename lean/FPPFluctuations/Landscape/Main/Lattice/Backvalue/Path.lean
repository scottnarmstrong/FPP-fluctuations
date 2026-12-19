module

public import FPPFluctuations.Landscape.Main.Lattice.Backvalue.Readout
import KPZDirectedLandscape.FieldProbability.Evaluation.LawExt

/-! The centered backward readout has a measurable continuous version, and its law is the
two-sided Brownian law once its finite-dimensional laws are (landscape.tex lines 976–1083). -/

public section

open MeasureTheory ProbabilityTheory Set Filter

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape

/-- A measurable continuous version of the centered zero-drift backward readout; its law is
Brownian when the finite-dimensional laws of the increments are. -/
theorem km4_backward_path (μ : FieldLaw) (hμ : criterion_geometry μ) (t : ℝ) (ht : 0 < t)
    (hfdd : ∀ (l : ℕ) (x : Fin l → ℝ),
      ((μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ,ℝ))).map
          (fun w e => backReadout t ht 0 (x e) w - backReadout t ht 0 0 w) =
        (Brownian.brownianLaw 2 0 : Measure C(ℝ,ℝ)).map (fun B e => B (x e))) :
    ∃ H : Field × C(ℝ, ℝ) → C(ℝ, ℝ), Measurable H ∧
      ((μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ,ℝ))).map H =
        (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) ∧
      ∀ᵐ w ∂(μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ,ℝ)),
        ∀ x, H w x = backReadout t ht 0 x w - backReadout t ht 0 0 w := by
  classical
  set Q := (μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  obtain ⟨N, hNsub, hNm, hN0⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (km4_ae_backReadout μ hμ t ht 0))
  have hgood (w : Field × C(ℝ, ℝ)) (hw : w ∉ N) :
      Continuous fun x => backReadout t ht 0 x w := by
    by_contra hc
    exact hw (hNsub fun h => hc h.1)
  let H : Field × C(ℝ, ℝ) → C(ℝ, ℝ) := fun w =>
    if hw : w ∈ N then 0 else
      ⟨fun x => backReadout t ht 0 x w - backReadout t ht 0 0 w,
        (hgood w hw).sub continuous_const⟩
  have hHeval (x : ℝ) : (fun w => H w x) =
      N.piecewise 0 (fun w => backReadout t ht 0 x w - backReadout t ht 0 0 w) := by
    funext w
    by_cases hw : w ∈ N
    · simp only [H, hw, ↓reduceDIte, Set.piecewise_eq_of_mem, ContinuousMap.zero_apply,
        Pi.zero_apply]
    · simp only [H, hw, ↓reduceDIte, ContinuousMap.coe_mk]
      rw [Set.piecewise_eq_of_notMem _ _ _ hw]
  have hHm : Measurable H := ContinuousMap.measurable_iff_eval.mpr fun x => by
    rw [hHeval x]
    exact Measurable.piecewise hNm measurable_const
      ((km4_measurable_backReadout t ht 0 x).sub (km4_measurable_backReadout t ht 0 0))
  have hHae : ∀ᵐ w ∂Q, ∀ x, H w x = backReadout t ht 0 x w - backReadout t ht 0 0 w := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0] with w hw x
    simp only [H, hw, ↓reduceDIte, ContinuousMap.coe_mk]
  refine ⟨H, hHm, ?_, hHae⟩
  have hprob : IsProbabilityMeasure (Q.map H) :=
    (Measure.isProbabilityMeasure_map_iff hHm.aemeasurable).mpr inferInstance
  let P : ProbabilityMeasure C(ℝ, ℝ) := ⟨Q.map H, hprob⟩
  have hP : P = Brownian.brownianLaw 2 0 := by
    apply FieldProbability.eq_of_fieldMarginal_eq_on_dense (D := univ) dense_univ
    intro m a
    apply ProbabilityMeasure.toMeasure_injective
    rw [FieldProbability.toMeasure_fieldMarginal, FieldProbability.toMeasure_fieldMarginal,
      ← hfdd m (fun i => (a i : ℝ))]
    change (Q.map H).map _ = _
    rw [Measure.map_map (FieldProbability.measurable_fieldMarginal_eval _) hHm]
    apply Measure.map_congr
    filter_upwards [hHae] with w hw
    funext i
    simp only [Function.comp_apply, hw]
  exact congrArg (fun ν : ProbabilityMeasure C(ℝ, ℝ) => (ν : Measure C(ℝ, ℝ))) hP

end FPPFluctuations.Landscape.Lattice
