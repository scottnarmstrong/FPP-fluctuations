module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import KPZDirectedLandscape.Frozen.Defs.R4up
public import FPPFluctuations.Frozen.Landscape.Defs.InstLocallyCompactSpaceIoiZero
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeProfileValue
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeProfile
public import FPPFluctuations.Landscape.Main.Lattice.Interp.Spatial
import CurvatureVariance.Infra.FPP.Model
import FPPFluctuations.Landscape.AiryRow.RowIdentity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The lattice profile of `eq:latticeprofile` is a random element of the space of continuous
profiles, and its value is a finite average over the neighbouring lattice destinations. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.InitialProfiles

open FPPFluctuations.Landscape.Lattice FPPFluctuations.Landscape.AiryRow

theorem measurable_latticeProfileValue (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (f : C(ℝ, ℝ)) (m j : ℤ) :
    Measurable fun w => latticeProfileValue n g θ U f w m j := by
  unfold latticeProfileValue latticeReward
  refine Measurable.iSup fun i => measurable_const.add ?_
  exact (measurable_const.sub
    (CurvatureVariance.Infra.FPP.measurable_passageTime_real _ _)).div_const _

/-- The two interpolations are finite averages over the neighbouring columns and sites. -/
theorem latticeProfile_apply (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (f : C(ℝ, ℝ)) (w : Config 1) (p : ℝ × Ioi (0 : ℝ)) :
    latticeProfile n g θ U f w p =
      ∑ m ∈ km4GridCell ((n : ℕ) * (p.2 : ℝ)), linearGridWeight m ((n : ℕ) * (p.2 : ℝ)) *
        ∑ j ∈ km4GridCell ((θ : ℝ) * m + U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * p.1),
          linearGridWeight j
            ((θ : ℝ) * m + U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * p.1) *
          latticeProfileValue n g θ U f w m j := by
  change (∑ᶠ m : ℤ, linearGridWeight m ((n : ℕ) * (p.2 : ℝ)) * gridInterp _ _ _ p.1) = _
  rw [finsum_eq_sum_of_support_subset _
    (fun m hm => km4_grid_weight_support (left_ne_zero_of_mul hm))]
  exact Finset.sum_congr rfl fun m _ => by rw [airyRow_gridInterp_apply]

theorem measurable_latticeProfile (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (f : C(ℝ, ℝ)) : Measurable (latticeProfile n g θ U f) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun p => ?_
  simp_rw [latticeProfile_apply]
  exact Finset.measurable_sum _ fun m _ => measurable_const.mul
    (Finset.measurable_sum _ fun j _ => measurable_const.mul
      (measurable_latticeProfileValue n g θ U f m j))

end FPPFluctuations.Landscape.InitialProfiles

end
