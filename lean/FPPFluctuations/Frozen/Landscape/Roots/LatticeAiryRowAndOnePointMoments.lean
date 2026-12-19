module
-- FROZEN_ANCHOR_PREFIX_BEGIN

import FPPFluctuations.Provider.Landscape.LatticeAiryRowAndOnePointMoments
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Probability.Moments.Variance
public import CurvatureVariance.Statements.Lattice.Config
public import CurvatureVariance.Statements.Lattice.PassageTime
public import CurvatureVariance.Statements.Space.Point
public import CurvatureVariance.Statements.Space.PtNorm
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import KPZDirectedLandscape.Frozen.Defs.FieldRow
public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import KPZDirectedLandscape.Frozen.Defs.Field
public import KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import KPZDirectedLandscape.Frozen.Defs.FiniteWedge
public import KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import FPPFluctuations.Frozen.Landscape.Defs.Slope
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Frozen.Landscape.Defs.ProbeExponent
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeCurvature
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeAiryRow
public import FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import FPPFluctuations.Frozen.Curvature.Defs.OrientedCriticalProb

/-! Landscape campaign frozen theorem (D-27). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape

open KPZDirectedLandscape

/-- **eq:airy, the one-point law, eq:mean, eq:variance** (landscape.tex lines 134–146).
Same hypotheses and the same units formula (`latticeUnits` from `is_sigma`) as A-K3′, in a
separate existential; the conclusion determines the units, so any witness has the units of
`eq:units`.
* Row: the centred row converges in law in `C(ℝ, ℝ)` (compact-open = `C_loc`) to
  `y ↦ -(K(0,0;y,1) + y²)` under every directed-landscape law. MQR (4.14), cited, names
  this law `-𝒜₂`; no Airy₂ process exists in Lean, so the FPP target stops here.
* One point: with `v_n = (n, round (θ n))`, the law of `(T(0,v_n) - 𝔤(v_n)) / (b n^{1/3})`
  converges to `-χ`, where `χ` has the narrow-wedge MQR CDF (by `IsDLLaw` this is the law of
  `K(0,0;0,1)`; the KPZ package proves it is `F_GUE`, see report).
* All moments converge; `eq:mean` and `eq:variance` in `o(·)` form. -/
theorem lattice_airy_row_and_one_point_moments (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (g : PtNorm 1) (hg : IsTimeConstant P g) :
    ∃ hgC₂ : ContDiff ℝ 2 (slopeCost g),
      let chart : SmoothSlopeCost := ⟨g, hgC₂⟩
      ∃ (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P chart ζ σ)
        (hg₂ : ∀ θ : Slope, 0 < slopeCurvature chart θ),
        let units := fun θ : Slope => latticeUnits chart σ θ (hσ.2.1 θ) (hg₂ θ)
        ∀ θ : ℕ+ → Slope,
          let Pw : ProbabilityMeasure (Config 1) := ⟨P, inferInstance⟩
          let b := fun n : ℕ+ => (units (θ n)).height
          let n13 := fun n : ℕ+ => ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
          let n23 := fun n : ℕ+ => ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
          let v := fun n : ℕ+ => vtx (n : ℕ) (round ((θ n : ℝ) * (n : ℕ)))
          let T := fun (n : ℕ+) (w : Config 1) => (passageTime w 0 (v n) : ℝ)
          let X := fun (n : ℕ+) (w : Config 1) => (T n w - g.1 (point (v n))) / (b n * n13 n)
          let parab : C(ℝ, ℝ) := ⟨fun y => y ^ 2, by fun_prop⟩
          let wedge0 : FiniteWedge := ⟨{0}, Finset.singleton_nonempty 0, fun _ => 0⟩
          (∃ μ : FieldLaw, IsDLLaw μ) ∧
          (∀ μ : FieldLaw, IsDLLaw μ →
            Tendsto (fun n => Pw.map (latticeAiryRow n g (θ n) (units (θ n)))) atTop
              (𝓝 (μ.map (fun K => -(fieldRow 0 1 zero_lt_one 0 K + parab))))) ∧
          ∃ χ : ProbabilityMeasure ℝ,
            (∀ c : ℝ, (χ : Measure ℝ).real (Iic c) =
              mqrCdf wedge0 ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ (fun _ : Fin 1 => (0 : ℝ))
                (Subsingleton.strictMono _) (fun _ => c)) ∧
            Tendsto (fun n => Pw.map (X n)) atTop (𝓝 (χ.map (fun x => -x))) ∧
            (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) (χ : Measure ℝ) ∧
              (∀ n, Integrable (fun w => X n w ^ k) P) ∧
              Tendsto (fun n => ∫ w, X n w ^ k ∂P) atTop
                (𝓝 (∫ x, (-x) ^ k ∂(χ : Measure ℝ)))) ∧
            Tendsto (fun n => ((∫ w, T n w ∂P) - g.1 (point (v n)) +
                b n * n13 n * ∫ x, x ∂(χ : Measure ℝ)) / n13 n) atTop (𝓝 0) ∧
            Tendsto (fun n => (variance (T n) P -
                b n ^ 2 * n23 n * variance id (χ : Measure ℝ)) / n23 n) atTop
              (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact FPPFluctuations.Landscape.Provider.lattice_airy_row_and_one_point_moments F hexp huse₀ huse P hP g hg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end FPPFluctuations.Landscape

end
-- FROZEN_ANCHOR_SUFFIX_END
