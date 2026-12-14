module

public import FPPFluctuations.Landscape.Main.Lattice.Join.Locus
public import FPPFluctuations.Frozen.Landscape.Defs.ProbeExponent
public import FPPFluctuations.Landscape.Main.Lattice.Grid.Nearest
public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid
public import FPPFluctuations.Curvature.Brownian.Defs.Response
import Mathlib.MeasureTheory.Measure.Comap

/-! The uniform continuation-length mixture of joint one-cut vectors (ls:996–1044). -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

/-- Uniformly sample a continuation length and use its joint one-cut vector law. -/
noncomputable def km4CurrentMixture {l : ℕ} (P : Measure (Config 1))
    (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits) (ζ : ProbeExponent)
    (j : ℕ+) (d : ℝ) (x : Fin l → ℝ) : Measure (Fin l → ℝ) :=
  let k := nearestPowerBase n
  let M := respLayers ζ k
  let s := Finset.Ico (M - 1) (2 * M - (j : ℕ) - 1)
  let r := layerLength k j
  let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  let b := U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  let q := slopeTilt g θ - d * b / a
  let i := fun e => round (a * x e)
  let j₀ := round ((θ : ℝ) * (r : ℕ))
  ((s.card : ℝ≥0∞)⁻¹) •
    ∑ m ∈ s, (P.comap Subtype.val).map (km4CurrentVector n g θ U r
      (layerLength k m.succPNat) q i j₀)

theorem km4_current_mixture_isProbabilityMeasure {l : ℕ}
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1)
    (n : ℕ+) (θ : Slope) (U : LatticeUnits) (ζ : ProbeExponent)
    (j : ℕ+) (d : ℝ) (x : Fin l → ℝ)
    (_hj : (j : ℕ) < respLayers ζ (nearestPowerBase n))
    (_h : ∃ v : ℝ, |v| ≤ 5 / 4 ∧
      slopeTilt g θ - d * (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) /
        (U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) = deriv (slopeCost g.1) v) :
    IsProbabilityMeasure (km4CurrentMixture P n g θ U ζ j d x) := by
  classical
  let k := nearestPowerBase n
  let M := respLayers ζ k
  let s := Finset.Ico (M - 1) (2 * M - (j : ℕ) - 1)
  let r := layerLength k j
  let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  let b := U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  let q := slopeTilt g θ - d * b / a
  let i := fun e => round (a * x e)
  let j₀ := round ((θ : ℝ) * (r : ℕ))
  let μ (m : ℕ) : Measure (Fin l → ℝ) :=
    (P.comap Subtype.val).map (km4CurrentVector n g θ U r (layerLength k m.succPNat) q i j₀)
  obtain ⟨v, hv, hq⟩ := _h
  have hq' : q = deriv (slopeCost g.1) v := hq
  have hmass (m : ℕ) : μ m univ = 1 := by
    let N := layerLength k m.succPNat
    have hl := km4_current_locus F P _hU _hP g _hg v hv r N i
    dsimp only at hl
    rw [← hq'] at hl
    have hmap := map_comap_subtype_coe (μ := P) hl.1
    rw [Measure.restrict_eq_self_of_ae_mem hl.2] at hmap
    change ((P.comap Subtype.val).map (km4CurrentVector n g θ U r N q i j₀)) univ = 1
    rw [Measure.map_apply (km4_current_vector_measurable n g θ U r N q i j₀)
      MeasurableSet.univ, preimage_univ, ← preimage_univ (f := Subtype.val),
      ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ, hmap, measure_univ]
  have hcard : 0 < s.card := by
    have hj : (j : ℕ) < M := _hj
    have hjpos := j.2
    change 0 < (Finset.Ico (M - 1) (2 * M - (j : ℕ) - 1)).card
    rw [Nat.card_Ico]
    omega
  constructor
  change (((s.card : ℝ≥0∞)⁻¹) • ∑ m ∈ s, μ m) univ = 1
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, hmass, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hcard.ne') (ENNReal.natCast_ne_top _)

end FPPFluctuations.Landscape.Lattice
