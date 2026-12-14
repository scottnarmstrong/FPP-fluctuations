module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import CurvatureVariance.Statements.Lattice.Config
public import FPPFluctuations.Frozen.Landscape.Defs.StripPairLocus
public import FPPFluctuations.Frozen.Landscape.Defs.StripProfileIncrement

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter CurvatureVariance
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

/-- The real two-point expectation in `eq:sigma` has a measurable, full-probability
profile domain and an integrable increment (landscape.tex lines 843–849 and 860). -/
structure SigmaProbeDomain (P : Measure (Config 1)) (N : ℕ+) (p : ℝ) (j : ℤ) : Prop where
  measurableSet_locus : MeasurableSet (stripPairLocus N p j)
  ae_mem_locus : ∀ᵐ w ∂P, w ∈ stripPairLocus N p j
  integrable_increment : Integrable (@stripProfileIncrement N p j) (P.comap Subtype.val)

end FPPFluctuations.Landscape

end
