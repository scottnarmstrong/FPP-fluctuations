module

public import FPPFluctuations.Landscape.Main.Lattice.Cut.Profile
public import FPPFluctuations.Landscape.Main.Lattice.Profile.Domain
import FPPFluctuations.Landscape.Main.Lattice.Cut.Comparison

/-! The measurable full-measure real domain for the one-cut comparison. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory CurvatureVariance FPPLattice FPPCurvature Set
open scoped ENNReal NNReal

private theorem cut_measurableSet_locus (r N : ℕ+) (q : ℝ) (i : ℤ) :
    MeasurableSet (km4OneCutLocus r N q i) := by
  have heq : km4OneCutLocus r N q i = (oneCutProfile r N q i) ⁻¹' range Real.toEReal ∩
      flatProfileLocus ⟨(r : ℕ) + (N : ℕ), Nat.add_pos_left r.2 _⟩ q := by
    ext w
    simp only [km4OneCutLocus, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_range, eq_comm]
  rw [heq]
  rw [EReal.range_coe_eq_Ioo]
  exact ((km4_measurable_oneCutProfile r N q i) measurableSet_Ioo).inter
    (km4_measurableSet_flatProfileLocus _ _)

/-- The one-cut minimum is real on the ordinary attained locus. -/
theorem km4_one_cut_profile_real
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1)
    (v : ℝ) (_hv : |v| ≤ 5 / 4) (r N : ℕ+) (i : ℤ) :
    let q := deriv (slopeCost g.1) v
    MeasurableSet (km4OneCutLocus r N q i) ∧ (∀ᵐ w ∂P, w ∈ km4OneCutLocus r N q i) := by
  let L : ℕ+ := ⟨(r : ℕ) + (N : ℕ), Nat.add_pos_left r.2 _⟩
  let q := deriv (slopeCost g.1) v
  refine ⟨cut_measurableSet_locus r N q i, ?_⟩
  filter_upwards [(km4_flat_profile_domain F P _hU _hP g _hg v _hv L).2.1] with w hw
  refine ⟨?_, hw⟩
  have hreal : oneCutProfile r N q i w ∈ range Real.toEReal := by
    rw [EReal.range_coe_eq_Ioo]
    have h := km4_corLinearExit_le_oneCutProfile r N q i w
    have hc := km4_tiltedStripProfile_eq_corLinearExit L q i ⟨w, hw i⟩
    exact ⟨(EReal.bot_lt_coe _).trans_le (hc.le.trans h), km4_oneCutProfile_lt_top r N q i w⟩

  obtain ⟨a, ha⟩ := hreal
  exact ⟨a, ha.symm⟩

end FPPFluctuations.Landscape.Lattice
