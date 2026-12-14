module

public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
import FPPFluctuations.Landscape.Main.Lattice.Lower.Limit
import FPPFluctuations.Landscape.Main.Lattice.Upper.Window

/-! Geometry of a subsequential lattice limit, from the regularity estimate in
ls:928 and the parabolic and diagonal tails in ls:935–952. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem km4_geometry_tail_le {c c' C C' v p : ℝ} (hc : c ≤ c')
    (hC : C' ≤ C) (hC' : 0 ≤ C') (hv : 0 ≤ v) :
    ENNReal.ofReal (C' * Real.exp (-c' * v ^ p)) ≤
      ENNReal.ofReal (C * Real.exp (-c * v ^ p)) := by
  have hexp : Real.exp (-c' * v ^ p) ≤ Real.exp (-c * v ^ p) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) (Real.rpow_nonneg hv _))
  exact ENNReal.ofReal_le_ofReal (mul_le_mul hC hexp (Real.exp_pos _).le (hC'.trans hC))

/-- The two tails share constants in the frozen geometry criterion (ls:187–200). -/
theorem km4_limit_geometry_of_inputs
    (h_km4_limit_regular :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
        (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
        (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+)
        (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
        (_hg : IsTimeConstant P g.1) (_hs : StrictMono subseq)
        (_hl : Tendsto (fun j => let v := θ (subseq j)
          latticeLaw P (subseq j) g v (latticeUnits g σ v (hσ.2.1 v) (hg₂ v))) atTop (𝓝 μ)),
        ∃ γ m : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ (x δ T : ℝ), 0 < δ → δ < T →
        ∀ᵐ K ∂(μ : Measure Field), ∃ A : ℝ, 0 ≤ A ∧
          ∀ (t : ℝ) (ht : 0 < t), δ ≤ t → t ≤ T → ∀ k : ℤ,
            holderNorm γ k (fieldAt K 0 t ht x) ≤ ENNReal.ofReal (A * (1 + |(k : ℝ)|) ^ m))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) (_hs : StrictMono subseq)
    (_hl : Tendsto (fun j => let v := θ (subseq j)
      latticeLaw P (subseq j) g v (latticeUnits g σ v (hσ.2.1 v) (hg₂ v))) atTop (𝓝 μ)) :
    criterion_geometry μ := by
  obtain ⟨cUpper, CUpper, hcUpper, hCUpper, hUpper⟩ :=
    km4_limit_upper F P g ζ σ hσ hg₂ θ μ subseq _hU _hP _hg _hs _hl
  obtain ⟨cLower, CLower, β, hcLower, hCLower, hβ, hLower⟩ :=
    km4_limit_lower F P g ζ σ hσ hg₂ θ μ subseq _hU _hP _hg _hs _hl
  unfold criterion_geometry
  refine ⟨?_, h_km4_limit_regular F P g ζ σ hσ hg₂ θ μ subseq _hU _hP _hg _hs _hl⟩
  refine ⟨min cUpper cLower, max CUpper CLower, β, (3 : ℝ) / 2,
    lt_min hcUpper hcLower, hCUpper.trans_le (le_max_left _ _), hβ, by norm_num, ?_⟩
  intro t ht a v hv
  have hv₀ : 0 ≤ v := zero_le_one.trans hv
  constructor
  · refine (measure_mono ?_).trans ((hUpper t ht a v hv).trans
      (km4_geometry_tail_le (min_le_left _ _) (le_max_left _ _) hCUpper.le hv₀))
    rintro K ⟨q, hq, hqt, x, hx, y, hxy⟩
    have hpenalty : min cUpper cLower * |x - y| ^ 2 / t ≤ cUpper * |x - y| ^ 2 / t :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) ht.le
    exact ⟨q, hq, hqt, x, hx, y, hxy.trans_le (add_le_add_right hpenalty _)⟩
  · exact (hLower t ht a v hv).trans
      (km4_geometry_tail_le (min_le_right _ _) (le_max_right _ _) hCLower.le hv₀)

end FPPFluctuations.Landscape.Lattice

end
