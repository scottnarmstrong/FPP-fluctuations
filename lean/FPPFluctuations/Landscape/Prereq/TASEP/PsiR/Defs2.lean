module

public import FPPFluctuations.Landscape.Prereq.TASEP.Newton.Coefficients

/-! The small-circle terminal mode as a finite coefficient of the binomial-exponential product. -/

@[expose] public section

open scoped BigOperators

namespace FPPFluctuations.Landscape.TASEP

/-- MQR (2.7), including negative modes defined by a contour about zero alone. -/
noncomputable def psiMode (t : ℝ) (k y x : ℤ) : ℝ :=
  (2 : ℝ) ^ (y - x) *
    ∑ j ∈ Finset.range ((x + k - y).toNat + 1),
      (-1 : ℝ) ^ j * polyChoose k j * poissonCoeff t (x + k - y - j)

end FPPFluctuations.Landscape.TASEP
