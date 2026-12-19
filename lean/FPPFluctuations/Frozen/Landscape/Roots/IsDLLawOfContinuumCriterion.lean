module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Landscape.IsDLLawOfContinuumCriterion
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw

/-! Landscape campaign frozen theorem (D-K2). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape

/-- **A-K2**. Theorem B in its intrinsic finite-wedge characterization form
(landscape.tex lines 176–229 and 736–742). -/
theorem isDLLaw_of_continuum_criterion (μ : FieldLaw)
    (hμ : continuum_criterion μ) : IsDLLaw μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPFluctuations.Landscape.Provider.isDLLaw_of_continuum_criterion μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPFluctuations.Landscape

end
-- FROZEN_ANCHOR_SUFFIX_END
