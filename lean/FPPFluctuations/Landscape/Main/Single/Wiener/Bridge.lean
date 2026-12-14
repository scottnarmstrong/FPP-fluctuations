module

public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import KPZDirectedLandscape.Brownian.Fdd.Increment

/-! Compatibility of the variance-two Brownian path laws used in `landscape.tex` (ls:214–219). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- Distributional compatibility between the root and the KP2 carrier. -/
theorem isTwoSidedWienerVar2_iff_kp2 (W : ProbabilityMeasure C(ℝ, ℝ)) :
    isTwoSidedWienerVar2 W ↔ Brownian.is_two_sided_brownian 2 0 W := by
  unfold isTwoSidedWienerVar2 Brownian.is_two_sided_brownian
  simp only [zero_mul, Real.toNNReal_mul (zero_le_two : (0 : ℝ) ≤ 2), Real.toNNReal_ofNat]

end FPPFluctuations.Landscape.Single
