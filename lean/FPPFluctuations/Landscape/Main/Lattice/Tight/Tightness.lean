module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Landscape.Main.Lattice.Units.Box
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import Mathlib.MeasureTheory.Measure.Tight
import FPPFluctuations.Landscape.Main.Lattice.Tight.Boxes
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid
import KPZDirectedLandscape.FieldProbability.Boxes.Coordinates
import KPZDirectedLandscape.FieldProbability.Tightness.Local
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Compact-open tightness of the interpolated lattice field laws from the
positive-gap box moment estimates (landscape.tex, ls:901–903 and 928). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open KPZDirectedLandscape.FieldProbability
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem lintegral_latticeLaw (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    {φ : Field → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ f, φ f ∂(latticeLaw P n g θ U : Measure Field)) =
      ∫⁻ w, φ (latticeField n g θ U w) ∂P := by
  change (∫⁻ f, φ f ∂(P.map (latticeField n g θ U))) = _
  exact lintegral_map hφ (km4_compose_measurable_field n g θ U)

private theorem tendsto_succPNat : Tendsto Nat.succPNat atTop atTop := by
  refine tendsto_atTop.2 fun n => (eventually_ge_atTop (n : ℕ)).mono fun k hk => ?_
  change (n : ℕ) ≤ k + 1
  exact hk.trans (Nat.le_succ k)

/-- Compact-open tightness of the exact root laws, given the interpolated field moment bound. -/
theorem km4_lattice_tight_of_inputs
    (h_km4_field_moment_bound :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
        (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
        (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
        (_hg : IsTimeConstant P g.1),
        let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
        ∃ A : ℝ, 0 < A ∧ ∀ (T δ : ℝ), 0 < δ → δ < T →
          ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
            ∀ᶠ n : ℕ+ in atTop, ∀ θ : Slope, ∀ z z' : latticeBox R T δ,
              let f := fun w => latticeField n g θ (U θ) w
              let d : ℝ :=
                |z.1.1.1 - z'.1.1.1| ^ ((1 : ℝ) / 2) +
                  |z.1.1.2.2.1 - z'.1.1.2.2.1| ^ ((1 : ℝ) / 2) +
                  |z.1.1.2.1 - z'.1.1.2.1| ^ ((1 : ℝ) / 3) +
                  |z.1.1.2.2.2 - z'.1.1.2.2.2| ^ ((1 : ℝ) / 3)
              (∫⁻ w, ENNReal.ofReal (|f w z| ^ p) ∂P) ≤
                ENNReal.ofReal ((C * (1 + R) ^ 2) ^ p) ∧
              (∫⁻ w, ENNReal.ofReal (|f w z - f w z'| ^ p) ∂P) ≤
                ENNReal.ofReal ((C * (1 + R) ^ A * d) ^ p))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) (θ : ℕ+ → Slope) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    IsTightMeasureSet (range fun n => (latticeLaw P n g (θ n) (U (θ n)) : Measure Field)) := by
  intro U
  let : LocallyCompactSpace R4up :=
    (isOpen_lt
      (f := fun z : ℝ × ℝ × ℝ × ℝ => z.2.1)
      (g := fun z => z.2.2.2) (by fun_prop) (by fun_prop)).locallyCompactSpace
  let μ (k : ℕ) : ProbabilityMeasure Field :=
    latticeLaw P k.succPNat g (θ k.succPNat) (U (θ k.succPNat))
  let p : ℝ := 30
  have hp : 0 < p := by norm_num [p]
  have hp₁ : 1 ≤ p := by norm_num [p]
  have hq : ((4 : ℕ) : ℝ) < p / 3 := by norm_num [p]
  have he : Isometry (fun z : R4up => fourCoordinates z.1) :=
    isometry_fourCoordinates.comp isometry_subtype_coe
  obtain ⟨A, _, hmoment⟩ := h_km4_field_moment_bound F P g ζ σ hσ hg₂ _hU _hP _hg
  have htight : IsTightMeasureSet (range fun k => (μ k : Measure Field)) := by
    refine isTightMeasureSet_of_local_increment_moments (by norm_num) _ he μ p (p / 3)
      hp hq ?_
    intro K hK hne
    obtain ⟨R, T, δ, hR, hδ, hδT, hbox⟩ := km4_tight_subset_box hK hne
    obtain ⟨o, ho⟩ := hne
    obtain ⟨C, hC, hCbox⟩ := hmoment T δ hδ hδT p hp₁
    let B := C * (1 + R) ^ A
    let D := 2 * (2 * R) ^ ((1 : ℝ) / 6) + 2
    let M := (C * (1 + R) ^ 2) ^ p
    have hB : 0 ≤ B := mul_nonneg hC.le (Real.rpow_nonneg (by linarith only [hR]) _)
    have hD : 0 ≤ D := by
      dsimp [D]
      positivity
    let L : ℝ≥0 := ⟨max M ((B * D) ^ p), le_max_of_le_right
      (Real.rpow_nonneg (mul_nonneg hB hD) _)⟩
    refine ⟨⟨o, ho⟩, L, ?_⟩
    filter_upwards [tendsto_succPNat.eventually (hCbox R hR)] with k hk
    let n := k.succPNat
    let v := θ n
    constructor
    · have hφ : Measurable (fun f : Field => ENNReal.ofReal (|f o| ^ p)) :=
        ENNReal.measurable_ofReal.comp
          ((Real.continuous_rpow_const hp.le).measurable.comp
            (continuous_abs.measurable.comp (ContinuousMap.measurable_eval o)))
      change (∫⁻ f : Field, ENNReal.ofReal (|f o| ^ p) ∂(latticeLaw P n g v (U v) :
        Measure Field)) ≤ _
      rw [lintegral_latticeLaw P n g v (U v) hφ]
      exact (hk v ⟨o, hbox ho⟩ ⟨o, hbox ho⟩).1.trans
        (ENNReal.ofReal_le_coe.mpr (le_max_left _ _))
    · intro x y
      let x' : latticeBox R T δ := ⟨x, hbox x.property⟩
      let y' : latticeBox R T δ := ⟨y, hbox y.property⟩
      have hφ : Measurable (fun f : Field => ENNReal.ofReal (dist (f x) (f y) ^ p)) :=
        ENNReal.measurable_ofReal.comp
          ((Real.continuous_rpow_const hp.le).measurable.comp
            ((ContinuousMap.measurable_eval (x : R4up)).dist
              (ContinuousMap.measurable_eval (y : R4up))))
      change (∫⁻ f : Field, ENNReal.ofReal (dist (f x) (f y) ^ p) ∂(latticeLaw P n g v (U v) :
        Measure Field)) ≤ _
      rw [lintegral_latticeLaw P n g v (U v) hφ]
      simp only [Real.dist_eq]
      refine (hk v x' y').2.trans (ENNReal.ofReal_le_ofReal ?_)
      have hd := km4_tight_box_increment_le x' y'
      refine (Real.rpow_le_rpow (mul_nonneg hB (by positivity))
        (mul_le_mul_of_nonneg_left hd hB) hp.le).trans ?_
      rw [← mul_assoc, Real.mul_rpow (mul_nonneg hB hD) (Real.rpow_nonneg dist_nonneg _),
        ← Real.rpow_mul dist_nonneg, show (1 : ℝ) / 3 * p = p / 3 by ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
  refine htight.subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨n.natPred, by simp only [μ, PNat.succPNat_natPred]⟩

end FPPFluctuations.Landscape.Lattice
