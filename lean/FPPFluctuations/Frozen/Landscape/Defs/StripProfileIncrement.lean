module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import FPPFluctuations.Frozen.Landscape.Defs.TiltedStripProfile
public import FPPFluctuations.Frozen.Landscape.Defs.StripPairLocus

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The absolute increment between the two real profile values
(landscape.tex lines 844–849). -/
noncomputable def stripProfileIncrement {N : ℕ+} {p : ℝ} {j : ℤ}
    (w : stripPairLocus N p j) : ℝ :=
  |tiltedStripProfile N p j ⟨w.1, w.2.2⟩ - tiltedStripProfile N p 0 ⟨w.1, w.2.1⟩|

end FPPFluctuations.Landscape

end
