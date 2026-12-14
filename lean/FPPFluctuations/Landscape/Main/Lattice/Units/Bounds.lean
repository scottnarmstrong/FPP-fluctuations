module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
import FPPFluctuations.Landscape.Main.Lattice.Units.Equations
import Mathlib.Topology.Order.Compact

/-! Uniform positive bounds for the physical units on the closed slope chart. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory CurvatureVariance Set

private theorem units_bounds_of_continuous (f : Slope → ℝ)
    (hf : Continuous f) (hpos : ∀ θ, 0 < f θ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ θ, c ≤ f θ ∧ f θ ≤ C := by
  let : CompactSpace Slope := isCompact_iff_compactSpace.mp isCompact_Icc
  have hnonempty : (univ : Set Slope).Nonempty :=
    ⟨⟨0, by constructor <;> norm_num⟩, mem_univ _⟩
  obtain ⟨θmin, _, hmin⟩ := isCompact_univ.exists_isMinOn hnonempty hf.continuousOn
  obtain ⟨θmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn hnonempty hf.continuousOn
  exact ⟨f θmin, f θmax, hpos _, hpos _, fun θ => ⟨hmin (mem_univ θ), hmax (mem_univ θ)⟩⟩

/-- One positive lower bound and one upper bound work for both units at every slope. -/
theorem km4_unit_bounds
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ θ : Slope,
      let U := latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
      c ≤ U.transverse ∧ U.transverse ≤ C ∧ c ≤ U.height ∧ U.height ≤ C := by
  let U := fun θ => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
  obtain ⟨ha, hb, _⟩ := km4_units P g ζ σ hσ hg₂
  obtain ⟨ca, Ca, hca, hCa, hA⟩ :=
    units_bounds_of_continuous (fun θ => (U θ).transverse) ha (fun θ => (U θ).transverse_pos)
  obtain ⟨cb, Cb, hcb, hCb, hB⟩ :=
    units_bounds_of_continuous (fun θ => (U θ).height) hb (fun θ => (U θ).height_pos)
  refine ⟨min ca cb, max Ca Cb, lt_min hca hcb, hCa.trans_le (le_max_left _ _), ?_⟩
  intro θ
  exact ⟨(min_le_left _ _).trans (hA θ).1, (hA θ).2.trans (le_max_left _ _),
    (min_le_right _ _).trans (hB θ).1, (hB θ).2.trans (le_max_right _ _)⟩

end FPPFluctuations.Landscape.Lattice
