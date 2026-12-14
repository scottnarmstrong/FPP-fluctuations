module

public import KPZDirectedLandscape.Frozen.Defs.EvolveWedgeProfile
public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw
import KPZDirectedLandscape.Defs.DirectedLawLemmas
import KPZDirectedLandscape.FieldProbability.Evaluation.LawExt
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! The finite-wedge CDF determines the law of the continuous evolved profile
(landscape.tex lines 225–229 and 734–741, and MQR (4.7)). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Profiles

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability

private theorem measure_eq_of_wedge_lower_boxes {m : ℕ}
    (ρ σ : Measure (Fin m → ℝ)) [IsFiniteMeasure ρ]
    (huniv : ρ univ = σ univ)
    (h : ∀ b : Fin m → ℝ, ρ {v | ∀ i, v i ≤ b i} = σ {v | ∀ i, v i ≤ b i}) :
    ρ = σ := by
  let C : Set (Set ℝ) := range Iic
  have hspan : IsCountablySpanning C := by
    refine ⟨fun n : ℕ => Iic (n : ℝ), fun n => ⟨(n : ℝ), rfl⟩, ?_⟩
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact mem_iUnion.2 ⟨n, hn⟩
  refine ext_of_generate_finite (Set.pi univ '' Set.pi univ (fun _ : Fin m => C))
    (generateFrom_eq_pi (fun _ => (borel_eq_generateFrom_Iic ℝ).symm) (fun _ => hspan)).symm
    (IsPiSystem.pi fun _ => isPiSystem_Iic) ?_ huniv
  rintro _ ⟨B, hB, rfl⟩
  have hthreshold (i : Fin m) : ∃ b : ℝ, Iic b = B i := hB i (mem_univ i)
  choose b hb using hthreshold
  have hbox : Set.pi univ B = {v | ∀ i, v i ≤ b i} := by
    ext v
    simp only [mem_univ_pi, ← hb, mem_Iic, mem_ofPred_eq]
  rw [hbox]
  exact h b

private theorem wedge_eval_measurable (h : FiniteWedge) (s t : ℝ) (hst : s < t)
    {m : ℕ} (a : Fin m → ℝ) :
    Measurable (fun (K : Field) i => evolveWedge K h s t hst (a i)) :=
  (measurable_fieldMarginal_eval a).comp (continuous_evolveWedgeProfile h s t hst).measurable

private theorem map_sorted_wedge_evals_eq (μ ν : FieldLaw)
    (hμ : IsDLLaw μ) (hν : IsDLLaw ν)
    (h : FiniteWedge) (s t : ℝ) (hst : s < t)
    (m : ℕ+) (a : Fin (m : ℕ) → ℝ) (ha : StrictMono a) :
    (μ : Measure Field).map (fun K i => evolveWedge K h s t hst (a i)) =
      (ν : Measure Field).map (fun K i => evolveWedge K h s t hst (a i)) := by
  have heval := wedge_eval_measurable h s t hst a
  refine measure_eq_of_wedge_lower_boxes _ _ (by simp [Measure.map_apply heval]) ?_
  intro b
  have hb : MeasurableSet {v : Fin (m : ℕ) → ℝ | ∀ i, v i ≤ b i} := by
    have hbox : {v : Fin (m : ℕ) → ℝ | ∀ i, v i ≤ b i} = Set.pi univ (fun i => Iic (b i)) := by
      ext v
      simp only [mem_univ_pi, mem_Iic, mem_ofPred_eq]
    rw [hbox]
    exact MeasurableSet.pi countable_univ fun _ _ => measurableSet_Iic
  rw [Measure.map_apply heval hb, Measure.map_apply heval hb]
  let event : Set Field := {K | ∀ i, evolveWedge K h s t hst (a i) ≤ b i}
  change (μ : Measure Field) event = (ν : Measure Field) event
  have hreal : (μ : Measure Field).real event = (ν : Measure Field).real event := by
    exact (hμ.2.2 s t hst h m a ha b).trans (hν.2.2 s t hst h m a ha b).symm
  simpa only [ofReal_measureReal (measure_ne_top _ _)] using congrArg ENNReal.ofReal hreal

private theorem map_wedge_evals_eq (μ ν : FieldLaw)
    (hμ : IsDLLaw μ) (hν : IsDLLaw ν)
    (h : FiniteWedge) (s t : ℝ) (hst : s < t)
    {m : ℕ} (a : Fin m → ℝ) :
    (μ : Measure Field).map (fun K i => evolveWedge K h s t hst (a i)) =
      (ν : Measure Field).map (fun K i => evolveWedge K h s t hst (a i)) := by
  classical
  cases m with
  | zero =>
    have heval := wedge_eval_measurable h s t hst a
    refine measure_eq_of_wedge_lower_boxes _ _ (by simp [Measure.map_apply heval]) ?_
    intro b
    have hbox : {v : Fin 0 → ℝ | ∀ i, v i ≤ b i} = univ :=
      eq_univ_of_forall fun v i => Fin.elim0 i
    rw [hbox]
    simp [Measure.map_apply heval]
  | succ m =>
    let sites := Finset.univ.image a
    have hmem (i : Fin (m + 1)) : a i ∈ sites := Finset.mem_image_of_mem a (Finset.mem_univ i)
    let n : ℕ+ := ⟨sites.card, Finset.card_pos.mpr ⟨a 0, hmem 0⟩⟩
    let e : Fin (n : ℕ) ≃o sites := sites.orderIsoOfFin rfl
    let sorted (i : Fin (n : ℕ)) : ℝ := e i
    have hsorted : StrictMono sorted := (Subtype.strictMono_coe _).comp e.strictMono
    let index (i : Fin (m + 1)) : Fin (n : ℕ) := e.symm ⟨a i, hmem i⟩
    let reorder (v : Fin (n : ℕ) → ℝ) (i : Fin (m + 1)) : ℝ := v (index i)
    have hreorder : Measurable reorder := Measurable.of_eval fun i => measurable_pi_apply (index i)
    have hcomp : reorder ∘ (fun (K : Field) i => evolveWedge K h s t hst (sorted i)) =
        fun K i => evolveWedge K h s t hst (a i) := by
      funext K i
      simp only [Function.comp_apply, reorder, sorted, index, OrderIso.apply_symm_apply]
    have heval := wedge_eval_measurable h s t hst sorted
    rw [← hcomp, ← Measure.map_map hreorder heval, ← Measure.map_map hreorder heval,
      map_sorted_wedge_evals_eq μ ν hμ hν h s t hst n sorted hsorted]

/-- A single finite-wedge profile has the same law for every intrinsic landscape law. -/
theorem map_wedge_profile_eq_of_isDLLaw (μ ν : FieldLaw)
    (hμ : IsDLLaw μ) (hν : IsDLLaw ν)
    (h : FiniteWedge) (s t : ℝ) (hst : s < t) :
    μ.map (evolveWedgeProfile h s t hst) = ν.map (evolveWedgeProfile h s t hst) := by
  refine eq_of_fieldMarginal_eq_on_dense (D := (univ : Set ℝ)) dense_univ ?_
  intro m a
  let sites (i : Fin m) : ℝ := a i
  have heval := measurable_fieldMarginal_eval sites
  have hprofile := (continuous_evolveWedgeProfile h s t hst).measurable
  apply ProbabilityMeasure.toMeasure_injective
  change (fieldMarginal sites _).toMeasure = (fieldMarginal sites _).toMeasure
  rw [toMeasure_fieldMarginal, toMeasure_fieldMarginal, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_map heval hprofile, Measure.map_map heval hprofile]
  exact map_wedge_evals_eq μ ν hμ hν h s t hst sites

end FPPFluctuations.Landscape.Profiles
