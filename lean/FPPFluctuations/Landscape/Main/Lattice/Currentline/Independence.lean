module

public import FPPFluctuations.Landscape.Main.Lattice.Currentline.Lines
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Infra.FPP.Translation
public import Mathlib.Probability.Independence.Basic
import FPPFluctuations.Landscape.Main.Lattice.Join.StripProduct

/-! The strip lines of the first strip are independent of the flat factor of the continuation
(ls:1022–1031): they read disjoint edge sets. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

/-- The vector of strip lines at finitely many starts is measurable and independent of the flat
factor computed on the configuration translated past the first strip. -/
theorem km4_current_line_indep (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (N : ℕ+) (q : ℝ) (j₀ : ℤ) (a b : Set.Ioi (0 : ℝ))
    {l : ℕ} (i : Fin l → ℤ) :
    Measurable (fun w e => km4StripLine n g θ U r hr (i e) w) ∧
      IndepFun (fun w e => km4StripLine n g θ U r hr (i e) w)
        (fun w => km4FlatFactor N q j₀ a b (fun i j => stripCost 0 (N : ℕ)
          (CurvatureVariance.Infra.FPP.translate (vtx (r : ℕ) 0) w) i j)) P := by
  refine ⟨measurable_pi_iff.mpr fun e => km4_measurable_stripLine n g θ U r hr (i e), ?_⟩
  have hφ : Measurable (fun (c : ℤ → ℤ → ℝ≥0∞) (e : Fin l) =>
      km4StripLineOfCost n g θ U r (i e) c) :=
    measurable_pi_iff.mpr fun e => km4_measurable_stripLineOfCost n g θ U r (i e)
  have h := (km4_current_strip_indep F P hP r N).comp hφ (km4_measurable_flatFactor N q j₀ a b)
  convert h using 1
  · funext w e
    exact km4_stripLine_eq_ofCost n g θ U r hr (i e) w
  · rfl

end FPPFluctuations.Landscape.Lattice
