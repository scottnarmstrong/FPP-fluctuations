module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import CurvatureVariance.Statements.Lattice.Config
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeField
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnits

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set Filter CurvatureVariance
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape

/-- The weak probability law of the interpolated field (landscape.tex lines 123–129). -/
noncomputable def latticeLaw (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits) : FieldLaw :=
  ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure (Config 1)) (latticeField n g θ U)

end FPPFluctuations.Landscape

end
