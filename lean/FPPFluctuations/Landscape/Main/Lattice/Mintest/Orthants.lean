module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import FPPFluctuations.Landscape.Main.Lattice.Mintest.Derivative
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Law determination by capped minima

Strict upper orthants with rational thresholds form a generating π-system
for the finite product. The same product argument includes the empty product.
-/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory MeasurableSpace Set

private theorem km4_rat_Ioi_countablySpanning :
    IsCountablySpanning (⋃ q : ℚ, {Ioi (q : ℝ)}) := by
  refine ⟨fun n : ℕ => Ioi (-(n : ℝ)), ?_, ?_⟩
  · intro n
    exact mem_iUnion.2 ⟨-(n : ℚ), by simp⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    refine mem_iUnion.2 ⟨n, mem_Ioi.2 ?_⟩
    simpa only [neg_neg] using neg_lt_neg hn

private theorem km4_measure_eq_of_upper_orthants {j : ℕ}
    (μ ν : Measure (Fin j → ℝ)) [IsFiniteMeasure μ]
    (h : ∀ c : Fin j → ℝ, μ {x | ∀ i, c i < x i} = ν {x | ∀ i, c i < x i}) :
    μ = ν := by
  let C : Set (Set ℝ) := ⋃ q : ℚ, {Ioi (q : ℝ)}
  have hspan : IsCountablySpanning (Set.pi univ '' Set.pi univ (fun _ : Fin j => C)) :=
    IsCountablySpanning.pi fun _ => km4_rat_Ioi_countablySpanning
  obtain ⟨B, hB, hcover⟩ := hspan
  refine Measure.ext_of_generateFrom_of_iUnion
    (Set.pi univ '' Set.pi univ (fun _ : Fin j => C)) B ?_
    (IsPiSystem.pi fun _ => Real.isPiSystem_Ioi_rat) hcover hB
    (fun n => measure_ne_top μ (B n)) ?_
  · exact (generateFrom_eq_pi (fun _ => Real.borel_eq_generateFrom_Ioi_rat.symm)
      (fun _ => km4_rat_Ioi_countablySpanning)).symm
  · rintro _ ⟨s, hs, rfl⟩
    have hex (i : Fin j) : ∃ q : ℚ, s i = Ioi (q : ℝ) := by
      simpa only [C, mem_iUnion, mem_singleton_iff] using hs i (mem_univ i)
    choose q hq using hex
    have hs_eq : Set.pi univ s = {x | ∀ i, (q i : ℝ) < x i} := by
      ext x
      simp only [mem_univ_pi, hq, mem_Ioi, mem_ofPred_eq]
    rw [hs_eq]
    exact h fun i => (q i : ℝ)

/-- Equality of finite joint laws from the minimum tests of ls:885–889. -/
theorem km4_eq_of_minimum_tests {j : ℕ}
    (μ ν : ProbabilityMeasure (Fin j → ℝ))
    (_h : ∀ (u : ℝ) (c : Fin j → ℝ),
      (∫ x : Fin j → ℝ, Finset.univ.inf' (Finset.univ_nonempty (α := Option (Fin j)))
        (fun i => i.elim u (fun i => x i - c i)) ∂(μ : Measure _)) =
      (∫ x : Fin j → ℝ, Finset.univ.inf' (Finset.univ_nonempty (α := Option (Fin j)))
        (fun i => i.elim u (fun i => x i - c i)) ∂(ν : Measure _)))
    (_hμ : ∀ i : Fin j, Integrable (fun x : Fin j → ℝ => x i) (μ : Measure _))
    (_hν : ∀ i : Fin j, Integrable (fun x : Fin j → ℝ => x i) (ν : Measure _)) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  exact km4_measure_eq_of_upper_orthants (μ : Measure _) (ν : Measure _) fun c =>
    km4_measure_upper_orthant_eq (μ : Measure _) (ν : Measure _) c
      (fun u => _h u c) _hμ _hν

end FPPFluctuations.Landscape.Lattice
