module

public import KPZDirectedLandscape.Frozen.Defs.FieldColumn
public import KPZDirectedLandscape.Frozen.Defs.FieldRow
public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw
import FPPFluctuations.Landscape.Main.Profiles.Single.Wedge
import KPZDirectedLandscape.Defs.DirectedLawLemmas
import KPZDirectedLandscape.FieldProbability.Evaluation.LawExt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! Determination of point, row and column laws by finite-wedge profiles
(landscape.tex lines 136–146, 225–229, and 734–741). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Profiles

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability

private theorem eq_of_column_lower_boxes {m : ℕ}
    (ρ σ : ProbabilityMeasure (Fin m → ℝ))
    (h : ∀ b : Fin m → ℝ,
      (ρ : Measure _) (Set.pi univ (fun i => Iic (b i))) =
        (σ : Measure _) (Set.pi univ (fun i => Iic (b i)))) :
    ρ = σ := by
  let C : Set (Set ℝ) := range Iic
  have hspan : IsCountablySpanning C := by
    refine ⟨fun n : ℕ => Iic (n : ℝ), fun n => ⟨(n : ℝ), rfl⟩, ?_⟩
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact mem_iUnion.2 ⟨n, hn⟩
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite (Set.pi univ '' Set.pi univ (fun _ : Fin m => C))
    (generateFrom_eq_pi (fun _ => (borel_eq_generateFrom_Iic ℝ).symm) (fun _ => hspan)).symm
    (IsPiSystem.pi fun _ => isPiSystem_Iic) ?_ (by simp)
  rintro _ ⟨B, hB, rfl⟩
  have hthreshold (i : Fin m) : ∃ b : ℝ, Iic b = B i := hB i (mem_univ i)
  choose b hb using hthreshold
  simpa only [hb] using h b

private theorem map_eval_eq_of_map_profile_eq {μ ν : FieldLaw}
    {profile : Field → C(ℝ, ℝ)} (hprofile : Measurable profile)
    (hmap : μ.map profile = ν.map profile) (y : ℝ) :
    μ.map (fun K => profile K y) = ν.map (fun K => profile K y) := by
  let eval (f : C(ℝ, ℝ)) : ℝ := f y
  have heval : Measurable eval := (continuous_eval_const y).measurable
  apply ProbabilityMeasure.toMeasure_injective
  change (μ : Measure Field).map (eval ∘ profile) = (ν : Measure Field).map (eval ∘ profile)
  rw [← Measure.map_map heval hprofile, ← Measure.map_map heval hprofile]
  exact congrArg (fun ρ : ProbabilityMeasure C(ℝ, ℝ) => (ρ : Measure _).map eval) hmap

private theorem map_row_eq_of_isDLLaw (μ ν : FieldLaw)
    (hμ : IsDLLaw μ) (hν : IsDLLaw ν) (s t : ℝ) (hst : s < t) (x : ℝ) :
    μ.map (fieldRow s t hst x) = ν.map (fieldRow s t hst x) := by
  classical
  let wedge : FiniteWedge := ⟨{x}, Finset.singleton_nonempty x, fun _ => 0⟩
  have hprofile : evolveWedgeProfile wedge s t hst = fieldRow s t hst x := by
    funext K
    ext y
    change evolveWedge K wedge s t hst y = fieldAt K s t hst x y
    unfold evolveWedge
    calc
      _ = wedge.sites.attach.sup' (Finset.attach_nonempty_iff.mpr wedge.nonempty)
          (fun _ => fieldAt K s t hst x y) := by
        apply Finset.sup'_congr _ rfl
        intro z _
        have hz : (z : ℝ) = x := Finset.mem_singleton.mp z.property
        change 0 + fieldAt K s t hst z y = fieldAt K s t hst x y
        rw [zero_add, hz]
      _ = _ := Finset.sup'_const _ _
  rw [← hprofile]
  exact map_wedge_profile_eq_of_isDLLaw μ ν hμ hν wedge s t hst

private theorem column_box_eq_wedge_event (s t : ℝ) (hst : s < t) (y : ℝ)
    {m : ℕ} [Nonempty (Fin m)] (a b : Fin m → ℝ) :
    ∃ h : FiniteWedge,
      (fun (K : Field) i => fieldColumn s t hst y K (a i)) ⁻¹'
          Set.pi univ (fun i => Iic (b i)) =
        (fun K => evolveWedge K h s t hst y) ⁻¹' Iic 0 := by
  classical
  let sites := Finset.univ.image a
  have hmem (i : Fin m) : a i ∈ sites := Finset.mem_image_of_mem a (Finset.mem_univ _)
  let fiber (z : sites) := Finset.univ.filter (fun i : Fin m => a i = z)
  have hfiber (z : sites) : (fiber z).Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp z.property
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let h : FiniteWedge :=
    ⟨sites, ⟨a (Classical.choice ‹Nonempty (Fin m)›), hmem _⟩,
      fun z => -((fiber z).inf' (hfiber z) b)⟩
  refine ⟨h, ?_⟩
  ext K
  simp only [mem_preimage, mem_univ_pi, mem_Iic, evolveWedge, Finset.sup'_le_iff]
  have hterm (z : sites) :
      h.height z + fieldAt K s t hst z y ≤ 0 ↔
        ∀ i ∈ fiber z, fieldAt K s t hst z y ≤ b i := by
    change -((fiber z).inf' (hfiber z) b) + fieldAt K s t hst z y ≤ 0 ↔ _
    rw [add_comm, ← sub_eq_add_neg, sub_nonpos, Finset.le_inf'_iff]
  constructor
  · intro hbox z _
    apply (hterm z).mpr
    intro i hi
    have hz : a i = (z : ℝ) := (Finset.mem_filter.mp hi).2
    rw [← hz]
    exact hbox i
  · intro hsup i
    let z : sites := ⟨a i, hmem i⟩
    have hz := hsup z (Finset.mem_attach _ z)
    exact (hterm z).mp hz i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

private theorem map_column_eq_of_isDLLaw (μ ν : FieldLaw)
    (hμ : IsDLLaw μ) (hν : IsDLLaw ν) (s t : ℝ) (hst : s < t) (y : ℝ) :
    μ.map (fieldColumn s t hst y) = ν.map (fieldColumn s t hst y) := by
  refine eq_of_fieldMarginal_eq_on_dense (D := (univ : Set ℝ)) dense_univ ?_
  intro m a
  let sites (i : Fin m) : ℝ := a i
  have heval := measurable_fieldMarginal_eval sites
  have hcolumn := (continuous_fieldColumn s t hst y).measurable
  apply eq_of_column_lower_boxes
  intro b
  let B := Set.pi univ (fun i => Iic (b i))
  have hB : MeasurableSet B := MeasurableSet.pi countable_univ fun _ _ => measurableSet_Iic
  change (fieldMarginal sites _).toMeasure B = (fieldMarginal sites _).toMeasure B
  rw [toMeasure_fieldMarginal, toMeasure_fieldMarginal, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_map heval hcolumn, Measure.map_map heval hcolumn,
    Measure.map_apply (heval.comp hcolumn) hB, Measure.map_apply (heval.comp hcolumn) hB]
  cases m with
  | zero =>
    have hpre : ((fun f (i : Fin 0) => f (sites i)) ∘ fieldColumn s t hst y) ⁻¹' B = univ := by
      apply eq_univ_of_forall
      intro K
      exact mem_univ_pi.mpr fun i => Fin.elim0 i
    rw [hpre, measure_univ, measure_univ]
  | succ m =>
    change (μ : Measure Field)
        ((fun K i => fieldColumn s t hst y K (sites i)) ⁻¹' B) =
      (ν : Measure Field) ((fun K i => fieldColumn s t hst y K (sites i)) ⁻¹' B)
    obtain ⟨h, hevent⟩ := column_box_eq_wedge_event s t hst y sites b
    rw [hevent]
    have hprofile := (continuous_evolveWedgeProfile h s t hst).measurable
    have hscalar := map_eval_eq_of_map_profile_eq hprofile
      (map_wedge_profile_eq_of_isDLLaw μ ν hμ hν h s t hst) y
    have hmeas : Measurable (fun K => evolveWedge K h s t hst y) :=
      (continuous_eval_const y).measurable.comp hprofile
    rw [← Measure.map_apply hmeas measurableSet_Iic, ← Measure.map_apply hmeas measurableSet_Iic]
    exact congrArg (fun ρ : ProbabilityMeasure ℝ => (ρ : Measure ℝ) (Iic 0)) hscalar

/-- A point, a fixed-start row and a fixed-destination column have determined laws. -/
theorem map_point_row_column_eq_of_isDLLaw (μ ν : FieldLaw)
    (hμ : IsDLLaw μ) (hν : IsDLLaw ν)
    (s t : ℝ) (hst : s < t) (x y : ℝ) :
    μ.map (fieldAt · s t hst x y) = ν.map (fieldAt · s t hst x y) ∧
    μ.map (fieldRow s t hst x) = ν.map (fieldRow s t hst x) ∧
    μ.map (fieldColumn s t hst y) = ν.map (fieldColumn s t hst y) := by
  have hrow := map_row_eq_of_isDLLaw μ ν hμ hν s t hst x
  exact ⟨map_eval_eq_of_map_profile_eq (continuous_fieldRow s t hst x).measurable hrow y,
    hrow, map_column_eq_of_isDLLaw μ ν hμ hν s t hst y⟩

end FPPFluctuations.Landscape.Profiles
