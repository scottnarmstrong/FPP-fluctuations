module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import FPPFluctuations.Frozen.Landscape.Defs.CriterionLocal
public import FPPFluctuations.Frozen.Landscape.Defs.CriterionBrownian
public import KPZDirectedLandscape.Frozen.Defs.Field
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import KPZDirectedLandscape.Frozen.Defs.ShiftField
public import KPZDirectedLandscape.Frozen.Defs.SlabIndependent
public import KPZDirectedLandscape.Frozen.Defs.MetricComposition

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape

/-- The continuum criterion Π of landscape.tex lines 176–219. -/
def continuum_criterion (μ : FieldLaw) : Prop :=
  (∀ a b : ℝ, (μ : Measure Field).map (shiftField a b) = (μ : Measure Field)) ∧
  slab_independent μ ∧ metric_composition μ ∧
  criterion_geometry μ ∧ criterion_local μ ∧ criterion_brownian μ

end FPPFluctuations.Landscape

end
