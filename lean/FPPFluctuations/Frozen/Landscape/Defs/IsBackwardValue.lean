module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import KPZDirectedLandscape.Frozen.Defs.Field
public import KPZDirectedLandscape.Frozen.Defs.FieldAt

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape

/-- The real value of the backward infimum for the drifted Brownian input, expressed by its
greatest lower bound (landscape.tex lines 177–180 and 214–217). -/
def is_backward_value (K : Field) (B : C(ℝ, ℝ)) (t : ℝ) (ht : 0 < t)
    (d x a : ℝ) : Prop :=
  IsGLB (range fun y : ℝ => B y + d * y - fieldAt K 0 t ht x y) a

end FPPFluctuations.Landscape

end
