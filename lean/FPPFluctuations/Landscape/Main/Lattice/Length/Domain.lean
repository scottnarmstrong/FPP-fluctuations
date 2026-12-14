module

public import FPPFluctuations.Landscape.Main.Lattice.Profile.Domain
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeTilt
import FPPFluctuations.Lattice.IntCells.Geometry

/-! The common probability space for two lengths, and the ambient representatives
of the nodal profiles used in landscape.tex lines 851–856. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

/-- Both profiles have attained real minima at all integer starts. -/
@[expose] def flatProfilePairLocus (N N' : ℕ+) (q : ℝ) : Set (Config 1) :=
  flatProfileLocus N q ∩ flatProfileLocus N' q

theorem km4_measurableSet_flatProfilePairLocus (N N' : ℕ+) (q : ℝ) :
    MeasurableSet (flatProfilePairLocus N N' q) :=
  (km4_measurableSet_flatProfileLocus N q).inter (km4_measurableSet_flatProfileLocus N' q)

theorem km4_ae_flatProfilePairLocus
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) (θ : Slope) (N N' : ℕ+) :
    ∀ᵐ w ∂P, w ∈ flatProfilePairLocus N N' (slopeTilt g θ) := by
  have hθ : |(θ : ℝ)| ≤ 5 / 4 := (abs_le.mpr θ.property).trans (by norm_num)
  exact ((km4_flat_profile_domain F P hU hP g hg θ hθ N).2.1).and
    ((km4_flat_profile_domain F P hU hP g hg θ hθ N').2.1)

theorem km4_map_flatProfilePairLocus
    (P : Measure (Config 1)) (N N' : ℕ+) (q : ℝ)
    (h : ∀ᵐ w ∂P, w ∈ flatProfilePairLocus N N' q) :
    (P.comap (Subtype.val : flatProfilePairLocus N N' q → Config 1)).map Subtype.val = P := by
  rw [map_comap_subtype_coe (km4_measurableSet_flatProfilePairLocus N N' q),
    Measure.restrict_eq_self_of_ae_mem h]

theorem km4_length_profile_node (N : ℕ+) (q : ℝ) (w : flatProfileLocus N q) (i : ℤ) :
    flatProfilePath N q w i = (corLinearExit 0 (N : ℕ) q i w.1).toReal := by
  change linInterp (fun j => tiltedStripProfile N q j ⟨w.1, w.2 j⟩) i = _
  rw [linInterp_intCast, ← km4_tiltedStripProfile_eq_corLinearExit N q i ⟨w.1, w.2 i⟩,
    EReal.toReal_coe]

end FPPFluctuations.Landscape.Lattice
