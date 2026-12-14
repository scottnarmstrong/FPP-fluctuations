module

public import FPPFluctuations.Frozen.Landscape.Defs.TiltedStripCost
public import FPPFluctuations.Lattice.Strip.Fields
import FPPFluctuations.Lattice.CorChart.PassageTime

/-! Independence of the two face-deleted strip fields at the cut (ls:1022–1025). -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

theorem km4_current_strip_indep (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (r N : ℕ+) :
    IndepFun (fun w => fun i j : ℤ => stripCost 0 (r : ℕ) w i j)
      (fun w => fun i j : ℤ => stripCost 0 (N : ℕ)
        (CurvatureVariance.Infra.FPP.translate (vtx (r : ℕ) 0) w) i j) P := by
  let a (s : Bool) : ℤ := if s then (r : ℕ) else 0
  let b (s : Bool) : ℤ := if s then (N : ℕ) + (r : ℕ) else (r : ℕ)
  have hdisj : Pairwise fun s t => b s ≤ a t ∨ b t ≤ a s := by
    intro s t hst
    cases s <;> cases t
    · exact (hst rfl).elim
    · exact Or.inl le_rfl
    · exact Or.inr le_rfl
    · exact (hst rfl).elim
  have hind := (iIndepFun_stripTime F P _hP a b hdisj).indepFun Bool.false_ne_true
  let read (R : ℕ+) (shift : Vertex 1) (f : Vertex 1 × Vertex 1 → ℝ≥0∞)
      (i j : ℤ) := f (vtx 0 i + shift, vtx (R : ℕ) j + shift)
  have hread (R : ℕ+) (shift : Vertex 1) : Measurable (read R shift) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      measurable_pi_apply (vtx 0 i + shift, vtx (R : ℕ) j + shift)
  simpa only [Function.comp_def, read, a, b, Bool.false_eq_true, ite_false, ite_true,
    add_zero, zero_add, stripCost, corVtx, zero_mul, sub_zero, corTime_zero_chart,
    stripTime_translate, show (vtx (r : ℕ) 0).1 = ((r : ℕ) : ℤ) from rfl] using
    hind.comp (hread r 0) (hread N (vtx (r : ℕ) 0))

end FPPFluctuations.Landscape.Lattice
