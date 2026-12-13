module

public import FPPFluctuations.Landscape.Prereq.TASEP.Newton.Coefficients

/-! The one-sided exponential kernel at signed time, as in MQR (2.10). -/

@[expose] public section

namespace FPPFluctuations.Landscape.TASEP

noncomputable def rKernel (t : ℝ) (x y : ℤ) : ℝ :=
  (2 : ℝ) ^ (y - x) * poissonCoeff t (x - y)

end FPPFluctuations.Landscape.TASEP
