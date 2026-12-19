module

public import FPPFluctuations.Landscape.Main.Lattice.Currentline.Brownian
public import FPPFluctuations.Frozen.Landscape.Defs.CriterionBrownian
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
import FPPFluctuations.Landscape.Main.Lattice.Currentbm.Increments
import FPPFluctuations.Landscape.Main.Lattice.Currentmean.Limit
import FPPFluctuations.Landscape.Main.Lattice.Backvalue.Path
import FPPFluctuations.Landscape.Main.Lattice.Geometry.Limit
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge

/-! Brownian invariance and the mean current for every subsequential limit of the lattice laws
(landscape.tex, the criterion eq:current at lines 214–219 and its proof at lines 976–1083). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape

/-- The variance-two two-sided Brownian law satisfies the root's Wiener predicate. -/
private theorem currentcrit_wiener : isTwoSidedWienerVar2 (Brownian.brownianLaw 2 0) :=
  (Single.isTwoSidedWienerVar2_iff_kp2 _).mpr (Brownian.is_two_sided_brownian_brownianLaw 2 0)

/-- Every subsequential limit of the lattice laws satisfies the Brownian criterion
(ls:976–1083): the centered zero-drift backward value is a variance-two Brownian motion, and the
mean backward value at the origin under a small drift `d` is `-(t d² / 4)`. The constants
`ζ`, `σ`, `hσ` are chosen before the curvature positivity and the chart sequence. -/
theorem km4_lattice_brownian (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hU : UsefulLaw F)
    (hP : IsIIDWeights P F) (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) :
    ∃ (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ),
      ∀ (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ) (θ : ℕ+ → Slope) (μ : FieldLaw)
        (subseq : ℕ+ → ℕ+), StrictMono subseq →
        Tendsto (fun j => let v := θ (subseq j)
          latticeLaw P (subseq j) g v (latticeUnits g σ v (hσ.2.1 v) (hg₂ v))) atTop (𝓝 μ) →
        criterion_brownian μ := by
  obtain ⟨ζ, σ, hσ, c₀, hc₀, hBM⟩ := km4_flat_brownian F P hU hP g hg
  refine ⟨ζ, σ, hσ, fun hg₂ θ μ subseq hs hl => ?_⟩
  have hμ : criterion_geometry μ :=
    km4_limit_geometry F P g ζ σ hσ hg₂ θ μ subseq hU hP hg hs hl
  obtain ⟨d₀, hd₀, hmean⟩ := km4_limit_current_mean F P g ζ σ hσ hg₂ hU hP hg c₀ hc₀ hBM
  refine ⟨Brownian.brownianLaw 2 0, d₀, currentcrit_wiener, hd₀, ?_⟩
  intro Q t ht
  refine ⟨?_, fun d hd => ?_⟩
  · obtain ⟨H, hHm, hHmap, hHae⟩ := km4_backward_path μ hμ t ht fun _ x =>
      km4_current_increments F P g ζ σ hσ hg₂ hU hP hg c₀ hc₀ hBM θ μ subseq hs hl t ht x
    refine ⟨H, hHm, hHmap, ?_⟩
    filter_upwards [hHae, km4_ae_backReadout μ hμ t ht 0] with w hw hb
    refine ⟨backReadout t ht 0 0 w, by simpa only [zero_mul, add_zero] using hb.2 0,
      fun x => ?_⟩
    rw [hw x, sub_add_cancel]
    simpa only [zero_mul, add_zero] using hb.2 x
  · obtain ⟨hint, heq⟩ := hmean θ μ subseq hs hl t ht d hd
    refine ⟨backReadout t ht d 0, hint, ?_, by rw [heq, neg_neg]⟩
    filter_upwards [km4_ae_backReadout μ hμ t ht d] with w hw
    simpa only [mul_zero, add_zero] using hw.2 0

end FPPFluctuations.Landscape.Lattice
