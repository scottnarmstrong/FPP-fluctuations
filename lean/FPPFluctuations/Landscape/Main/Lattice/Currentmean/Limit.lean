module

public import FPPFluctuations.Landscape.Main.Lattice.Currentline.Brownian
public import FPPFluctuations.Landscape.Main.Lattice.Backvalue.Readout
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Vector
import FPPFluctuations.Landscape.Main.Lattice.Height.TaylorLimit
import FPPFluctuations.Landscape.Main.Lattice.Currentgrid.Admissibility

/-! Mean height in the limit (landscape.tex, lines 1061–1078): in any subsequential limit of the
lattice laws, the backward readout at the origin under a small drift `d` is integrable against
the product of the limit law and an independent variance-two Brownian motion, with mean
`-(t d² / 4)`. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped NNReal Topology

/-- A strictly increasing reindexing of `ℕ+` tends to infinity. -/
private theorem currentmean_subseq_tendsto {subseq : ℕ+ → ℕ+} (hs : StrictMono subseq) :
    Tendsto subseq atTop atTop := by
  let o := OrderIso.pnatIsoNat
  have ho := ((o.strictMono.comp hs).comp o.symm.strictMono).tendsto_atTop
  simpa only [Function.comp_def, OrderIso.symm_apply_apply] using
    o.symm.tendsto_atTop.comp (ho.comp o.tendsto_atTop)

/-- In any subsequential limit of the lattice laws, the mean backward readout at the origin
under drift `d` is `-(t d² / 4)`, for all drifts `|d| ≤ d₀` with `d₀` uniform
(ls:1061–1078). -/
theorem km4_limit_current_mean (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (g : SmoothSlopeCost) (ζ : ProbeExponent)
    (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    (c₀ : ℝ) (hc₀ : 0 < c₀) (hBM : Km4FlatBrownian P g ζ σ hσ c₀) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+), StrictMono subseq →
      Tendsto (fun k => latticeLaw P (subseq k) g (θ (subseq k))
        (latticeUnits g σ (θ (subseq k)) (hσ.2.1 _) (hg₂ _))) atTop (𝓝 μ) →
      ∀ (t : ℝ) (ht : 0 < t) (d : ℝ), |d| ≤ d₀ →
        Integrable (backReadout t ht d 0)
          ((μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))) ∧
        ∫ w, backReadout t ht d 0 w
            ∂(μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
          = -(t * d ^ 2 / 4) := by
  obtain ⟨d₁, hd₁, hvec⟩ :=
    km4_current_vector_tendsto F P g ζ σ hσ hg₂ hU hP hg c₀ hc₀ hBM
  obtain ⟨d₂, hd₂, hmean⟩ := km4_current_mean_tendsto F P hU hP g hg ζ σ hσ hg₂
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro θ μ subseq hs hl t ht d hd
  -- the cut layer counts, made positive
  let j : ℕ+ → ℕ+ := fun n => ⟨max 1 (currentCutLayers n ⟨t, ht⟩), lt_max_of_lt_left one_pos⟩
  obtain ⟨hgrid, -, -⟩ := km4_current_grid ζ ⟨t, ht⟩
  have hj : ∀ᶠ n in atTop, (j n : ℕ) = currentCutLayers n ⟨t, ht⟩ := by
    filter_upwards [hgrid] with n hn
    exact max_eq_right hn.1
  obtain ⟨-, -, hfirst⟩ := hvec θ μ subseq hs hl t ht d (hd.trans (min_le_left _ _)) j hj
    (fun _ : Fin 1 => (0 : ℝ))
  obtain ⟨-, hint, hlim⟩ := hfirst 0
  obtain ⟨-, hlim'⟩ := hmean θ t ht d (hd.trans (min_le_right _ _)) j hj
  refine ⟨hint, tendsto_nhds_unique hlim ?_⟩
  rw [show -(t * d ^ 2 / 4) = -t * d ^ 2 / 4 by ring]
  exact hlim'.comp (currentmean_subseq_tendsto hs)

end FPPFluctuations.Landscape.Lattice
