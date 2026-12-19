module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import FPPFluctuations.Landscape.InitialProfiles.Variational
import FPPFluctuations.Landscape.Main.Lattice.Upper.Window
import FPPFluctuations.Landscape.Main.Lattice.Compose.RealTimes

/-! The parabolic upper bound localizes the landscape supremum (landscape.tex lines 945–952
and 1102). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.InitialProfiles

open KPZDirectedLandscape FPPFluctuations.Landscape.Lattice

/-- Almost every field under a limit of the lattice laws has the parabolic envelope on every
bounded range of durations. -/
theorem ae_hasProfileEnvelope
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    (θ : ℕ+ → Slope) (μ : FieldLaw)
    (hl : Tendsto (fun n => latticeLaw P n g (θ n)
      (latticeUnits g σ (θ n) (hσ.2.1 (θ n)) (hg₂ (θ n)))) atTop (𝓝 μ)) :
    ∀ᵐ K ∂(μ : Measure Field), HasProfileEnvelope K := by
  obtain ⟨c, C, hc, hC, hwin⟩ :=
    km4_limit_upper_window F P g ζ σ hσ hg₂ θ μ id hU hP hg strictMono_id hl
  have key (N : ℕ) : ∀ᵐ K ∂(μ : Measure Field), 0 < N → ∃ A B c' : ℝ, 0 ≤ B ∧ 0 < c' ∧
      ∀ (r : ℝ) (hr : 0 < r), r ≤ N →
        ∀ x y : ℝ, fieldAt K 0 r hr x y ≤ A + B * |x| - c' * (x - y) ^ 2 := by
    by_cases hN : 0 < N
    · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      filter_upwards [km4_compose_ae_envelope μ hc hC hN' 0
        (fun A v hv => hwin N hN' A 0 v hv)] with K hK _
      obtain ⟨A, B, hB, h⟩ := hK
      exact ⟨A, B, c / N, hB, by positivity, fun r hr hrN x y =>
        h 0 r hr ⟨le_rfl, by simp⟩ (by simpa using hrN) x y⟩
    · exact .of_forall fun _ h => (hN h).elim
  filter_upwards [ae_all_iff.mpr key] with K hK N hN using hK N hN

end FPPFluctuations.Landscape.InitialProfiles

end
