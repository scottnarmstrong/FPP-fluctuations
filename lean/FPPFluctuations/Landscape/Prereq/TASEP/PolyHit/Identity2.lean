module

public import FPPFluctuations.Landscape.Prereq.TASEP.Reverse.Defs
import FPPFluctuations.Landscape.Prereq.TASEP.PolyHit.Identity
import FPPFluctuations.Landscape.Prereq.TASEP.PolyHit.LeftPolynomial2
import FPPFluctuations.Landscape.Prereq.TASEP.PolyHit.RightPolynomial2
import FPPFluctuations.Landscape.Prereq.TASEP.Reverse.FirstHit2
import Mathlib.Probability.ConditionalProbability

/-! Extension of the boundary-kernel first-hit identity to all integer endpoints,
as in MQR Lemma 2.4, equation (2.26). -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.TASEP

theorem boundary_kernel_eq_hit {N : ℕ} (y : Config N) (n : Fin N) (x z : ℤ) :
    boundaryKernel y n x z = strictHitSum (y.val n) (fun m w => qBar m w z) (particlePrefix y n) x := by
  obtain ⟨p, hp⟩ := polyHit_boundary_kernel_polynomial y n x
  obtain ⟨q, hq⟩ := polyHit_strict_hit_sum_polynomial (y.val n) (particlePrefix y n) x
  have heq : p = q := by
    apply polyHit_polynomial_eq_of_eval_eq_on_Iic p q (y.val n)
    intro w hw
    have hh := boundary_kernel_eq_hit_of_le y n x w hw
    rw [hp w, hq w] at hh
    exact mul_left_cancel₀ (zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) hh
  rw [hp z, hq z, heq]

end FPPFluctuations.Landscape.TASEP
