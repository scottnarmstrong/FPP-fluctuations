module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeCurvature
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnits

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The units of `eq:units`, at a positive variance and positive curvature
(landscape.tex lines 863–873). -/
noncomputable def latticeUnits (g : SmoothSlopeCost) (σ : Slope → ℝ) (θ : Slope)
    (hσ : 0 < σ θ) (hg : 0 < slopeCurvature g θ) : LatticeUnits := by
  let g₂ := slopeCurvature g θ
  let a := (2 * σ θ ^ 2 / g₂ ^ 2) ^ ((1 : ℝ) / 3)
  have hg₂ : 0 < g₂ := hg
  have ha : 0 < a := by
    dsimp [a]
    positivity
  exact ⟨a, g₂ * a ^ 2 / 2, ha, by positivity⟩

end FPPFluctuations.Landscape

end
