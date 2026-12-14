module

public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
public import KPZDirectedLandscape.Frozen.Defs.GridGaussian
public import KPZDirectedLandscape.Frozen.Defs.GridBrownian
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import KPZDirectedLandscape.Brownian.Fdd.GridLaw

/-! The frozen grid at the zero anchor has the variance-two Wiener marginals. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem wedge_grid_variance_eq (J : Finset ℝ) (x : J) :
    gridIncrementVariance J x = Brownian.gridIncrementVariance 2 0 J x := by
  classical
  have hp : Brownian.gridPredecessorDistance 0 J x =
      (insert (0 : ℝ) ((J.filter fun y => 0 < (x : ℝ) * y ∧
        |y| < |(x : ℝ)|).image abs)).max' (Finset.insert_nonempty _ _) := by
    unfold Brownian.gridPredecessorDistance
    simp only [sub_zero, gt_iff_lt, mul_comm (_ : ℝ) (x : ℝ)]
  apply NNReal.eq
  have h : 0 ≤ 2 * (|(x : ℝ)| - Brownian.gridPredecessorDistance 0 J x) := by
    have := (Brownian.gridIncrementVariance 2 0 J x).property
    simpa only [Brownian.gridIncrementVariance, sub_zero, NNReal.coe_ofNat] using this
  simp only [gridIncrementVariance, Brownian.gridIncrementVariance, sub_zero, NNReal.coe_ofNat]
  rw [← hp, Real.coe_toNNReal _ h]
  rfl

private theorem wedge_grid_height_eq (J : Finset ℝ) (w : J → ℝ) :
    gridBrownian J w = Brownian.gridHeights 0 0 0 J w := by
  classical
  funext x
  simp only [gridBrownian, Brownian.gridHeights, Brownian.gridBrownian, zero_add,
    zero_mul, add_zero, sub_zero, gt_iff_lt]
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm (y : ℝ) (x : ℝ)]

theorem wedge_gridBrownian_measurable (J : Finset ℝ) : Measurable (gridBrownian J) := by
  rw [funext fun w => wedge_grid_height_eq J w]
  exact Brownian.measurable_gridHeights 0 0 0 J

theorem wedge_gridBrownian_map (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (J : Finset ℝ) :
    (gridGaussian J).map (gridBrownian J) =
      (W : Measure C(ℝ, ℝ)).map (fun B (x : J) => B x) := by
  have h := (Brownian.is_two_sided_brownian_iff_gridLaw 2 0 W).mp
    ((isTwoSidedWienerVar2_iff_kp2 W).mp hW) J
  rw [h, Brownian.gridLaw, gridGaussian, Brownian.gridGaussian]
  rw [funext fun w => wedge_grid_height_eq J w]
  simp_rw [wedge_grid_variance_eq]

end FPPFluctuations.Landscape.Single
