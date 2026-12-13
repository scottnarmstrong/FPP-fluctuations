module

public import FPPFluctuations.Landscape.Prereq.TASEP.Boundary.Centers2
public import FPPFluctuations.Landscape.Prereq.TASEP.Boundary.Degree
public import FPPFluctuations.Landscape.Prereq.TASEP.Newton.Coefficients2

/-! The finite Newton realization of the adjoint evolution in MQR (2.15). -/

@[expose] public section

namespace FPPFluctuations.Landscape.TASEP

/-- The dual mode obtained by signed Poisson evolution of the conjugated boundary row. -/
noncomputable def phiMode {N : ℕ} (t : ℝ) (y : Config N) (n j : Fin N) (_hj : j ≤ n) (z : ℤ) : ℝ :=
  (2 : ℝ) ^ z * newtonPoisson (n.val - j.val) (-t)
    (boundaryPolynomial
      ((Finset.Ioc j n).sort (· ≥ ·) |>.map y.val) (y.val j)) z

end FPPFluctuations.Landscape.TASEP
