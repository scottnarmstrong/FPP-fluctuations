module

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
import CurvatureVariance.Infra.FPP.Model
import FPPFluctuations.Curvature.Found.Useful.Defs
import FPPFluctuations.Frozen.Landscape.Roots.LatticeTightSubseqIsDLLawAndObservables
import FPPFluctuations.Landscape.AiryRow.Centering
import FPPFluctuations.Landscape.AiryRow.OnePoint
import FPPFluctuations.Landscape.AiryRow.PointMoments
import FPPFluctuations.Landscape.AiryRow.RowLimit
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds

/-! Provider for `FPPFluctuations.Landscape.lattice_airy_row_and_one_point_moments`
(landscape.tex lines 134–146). The witnesses and the field-row limit under every
directed-landscape law come from the sealed root
`lattice_tight_subseq_isDLLaw_and_observables` (A-K3′). The centred row differs from minus the
field row by a deterministic function converging to `-y²`; the one-point law is its value at the
rounded site, and the point tails give all moments. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Provider

open KPZDirectedLandscape FPPFluctuations.Landscape FPPFluctuations.Landscape.Lattice
open FPPFluctuations.Landscape.AiryRow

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
              (𝓝 0) := by
  have hU : UsefulLaw F := UsefulLaw.mk' hexp huse₀ huse
  obtain ⟨hgC₂, ζ, σ, hσ, hg₂, -, -, -, ⟨μ₀, hμ₀⟩, hlaws⟩ :=
    FPPFluctuations.Landscape.lattice_tight_subseq_isDLLaw_and_observables.{0}
      F hexp huse₀ huse P hP g hg
  refine ⟨hgC₂, ?_⟩
  intro chart
  refine ⟨ζ, σ, hσ, hg₂, ?_⟩
  intro units θ Pw b n13 n23 v T X parab wedge0
  obtain ⟨c, C, hc, -, hbounds⟩ := km4_unit_bounds P chart ζ σ hσ hg₂
  have hrow (μ : FieldLaw) (hμ : IsDLLaw μ) :
      Tendsto (fun n => Pw.map (latticeAiryRow n g (θ n) (units (θ n)))) atTop
        (𝓝 (μ.map (fun K => -(fieldRow 0 1 zero_lt_one 0 K + parab)))) :=
    airyRow_tendsto_of_fieldRow P chart θ (fun n => units (θ n)) μ
      (((hlaws θ).2.2 μ hμ).2.1 0 1 zero_lt_one 0 0).2.1
      (airyRowCentering_tendsto P chart ζ σ hσ hg₂ θ)
  let χ : ProbabilityMeasure ℝ := μ₀.map (fieldAt · 0 1 zero_lt_one 0 0)
  have hpoint : Tendsto (fun n => Pw.map (X n)) atTop (𝓝 (χ.map (fun x => -x))) :=
    airyRow_point_tendsto_of_row P chart θ (fun n => units (θ n)) hc
      (fun n => (hbounds (θ n)).1) μ₀ (hrow μ₀ hμ₀)
  have hT (n : ℕ+) : Measurable (T n) :=
    CurvatureVariance.Infra.FPP.measurable_passageTime_real 0 (v n)
  have hmom (k : ℕ) := airyRow_moments_of_uniform_bounds P
    (X := X) (fun n => ((hT n).sub_const _).div_const _) χ hpoint (fun p hp => by
      obtain ⟨M, hM⟩ := airyRow_point_moments F P hU hP g hg hc hp
      exact ⟨M, fun n => hM n (θ n) (b n) (hbounds (θ n)).2.2.1⟩) k
  have hn (n : ℕ+) : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hmv := airyRow_mean_variance_of_moments P (T := T) hT (G := fun n => g.1 (point (v n)))
    (b := b) (r := n13) (s := n23) (fun n => (units (θ n)).height_pos)
    (fun n => (hbounds (θ n)).2.2.2) (fun n => Real.rpow_pos_of_pos (hn n) _)
    (fun n => by
      change ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = (((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) ^ 2
      rw [← Real.rpow_mul_natCast (hn n).le]
      norm_num) χ hmom
  exact ⟨⟨μ₀, hμ₀⟩, hrow, χ, airyRow_point_cdf μ₀ hμ₀, hpoint, hmom, hmv.1, hmv.2⟩

end FPPFluctuations.Landscape.Provider

end
