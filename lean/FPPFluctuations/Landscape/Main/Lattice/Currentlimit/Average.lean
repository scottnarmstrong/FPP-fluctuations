module

public import FPPFluctuations.Landscape.Main.Lattice.Join.Mixture
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Taylor.Remainder
import FPPFluctuations.Landscape.Main.Lattice.Grid.Ratio
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Bookkeeping for the uniform continuation-length mixture (landscape.tex, lines 996–1058): the
mixture of probability laws integrates bounded tests and second moments by averaging, an average
is no farther from a target than its farthest term, and small drifts keep the tilt inside the
window of the flat Brownian input. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-- An average is no farther from a target than its farthest term. -/
theorem km4_abs_avg_sub_le {s : Finset ℕ} (u : ℕ → ℝ) (c : ℝ) {m₀ : ℕ} (hm₀ : m₀ ∈ s)
    (hmax : ∀ m ∈ s, |u m - c| ≤ |u m₀ - c|) :
    |(s.card : ℝ)⁻¹ * ∑ m ∈ s, u m - c| ≤ |u m₀ - c| := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨m₀, hm₀⟩)
  have hsplit : (s.card : ℝ)⁻¹ * ∑ m ∈ s, u m - c = (s.card : ℝ)⁻¹ * ∑ m ∈ s, (u m - c) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hcard.ne']
  rw [hsplit, abs_mul, abs_of_pos (inv_pos.mpr hcard)]
  calc (s.card : ℝ)⁻¹ * |∑ m ∈ s, (u m - c)| ≤ (s.card : ℝ)⁻¹ * ∑ _m ∈ s, |u m₀ - c| :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum hmax)) (inv_nonneg.mpr hcard.le)
    _ = |u m₀ - c| := by
        rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard.ne']

/-- Bounded tests integrate against a uniform mixture of probability laws by averaging. -/
theorem km4_integral_avg_measure {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] (s : Finset ℕ) (ν : ℕ → Measure α)
    (hν : ∀ m ∈ s, IsProbabilityMeasure (ν m)) (f : α →ᵇ ℝ) :
    ∫ y, f y ∂(((s.card : ℝ≥0∞)⁻¹) • ∑ m ∈ s, ν m) =
      (s.card : ℝ)⁻¹ * ∑ m ∈ s, ∫ y, f y ∂ν m := by
  rw [integral_smul_measure, integral_finsetSum_measure fun m hm => by
    have := hν m hm
    exact f.integrable _, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-- A uniform mixture keeps a common bound on its components' integrals. -/
theorem km4_lintegral_avg_measure_le {α : Type*} [MeasurableSpace α] {s : Finset ℕ}
    (hs : s.Nonempty) (ν : ℕ → Measure α) (G : α → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ m ∈ s, ∫⁻ y, G y ∂ν m ≤ B) :
    ∫⁻ y, G y ∂(((s.card : ℝ≥0∞)⁻¹) • ∑ m ∈ s, ν m) ≤ B := by
  have h0 : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  calc (s.card : ℝ≥0∞)⁻¹ * ∑ m ∈ s, ∫⁻ y, G y ∂ν m ≤ (s.card : ℝ≥0∞)⁻¹ * ∑ _m ∈ s, B :=
        mul_le_mul_right (Finset.sum_le_sum h) _
    _ = B := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _), one_mul]

/-- The law of a joint one-cut vector is a probability law. -/
theorem km4_current_vector_law_isProbabilityMeasure {l : ℕ}
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1)
    (n : ℕ+) (θ : Slope) (U : LatticeUnits) (r N : ℕ+) (q : ℝ) (i : Fin l → ℤ) (j₀ : ℤ)
    (hq : ∃ v : ℝ, |v| ≤ 5 / 4 ∧ q = deriv (slopeCost g.1) v) :
    IsProbabilityMeasure ((P.comap Subtype.val).map (km4CurrentVector n g θ U r N q i j₀)) := by
  obtain ⟨v, hv, hqv⟩ := hq
  have hl := km4_current_locus F P hU hP g hg v hv r N i
  rw [← hqv] at hl
  have hmap := map_comap_subtype_coe (μ := P) hl.1
  rw [Measure.restrict_eq_self_of_ae_mem hl.2] at hmap
  constructor
  rw [Measure.map_apply (km4_current_vector_measurable n g θ U r N q i j₀)
    MeasurableSet.univ, preimage_univ, ← preimage_univ (f := Subtype.val),
    ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ, hmap, measure_univ]

/-- A rounded rescaled start stays within one of the start once the scale is at least one. -/
theorem km4_abs_round_div_le {a : ℝ} (ha : 1 ≤ a) (x : ℝ) :
    |(round (a * x) : ℝ) / a| ≤ |x| + 1 := by
  have hp : 0 < a := by linarith
  have h := abs_sub_round (a * x)
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have h2 : |(round (a * x) : ℝ)| ≤ |a * x| + 1 / 2 := by
    have := abs_sub_abs_le_abs_sub (round (a * x) : ℝ) (a * x)
    rw [abs_sub_comm] at h
    linarith
  rw [abs_mul, abs_of_pos hp] at h2
  nlinarith [abs_nonneg x]

/-- Small drifts keep the tilt inside the window of the flat Brownian input and in the range of
the slope derivative (ls:1036–1044). -/
theorem km4_current_tilt_window (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1)
    (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ)
    (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ d₁ : ℝ, 0 < d₁ ∧ ∀ (θ : ℕ+ → Slope) (d : ℝ), |d| ≤ d₁ → ∀ᶠ n : ℕ+ in atTop,
      |(slopeTilt g (θ n) - d * ((U (θ n)).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) /
          ((U (θ n)).transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) - slopeTilt g (θ n)| ≤
        c₀ * (((nearestPowerBase n : ℕ+) : ℕ) : ℝ) ^ (-(20 : ℝ) / 3) ∧
      ∃ v : ℝ, |v| ≤ 5 / 4 ∧
        slopeTilt g (θ n) - d * ((U (θ n)).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) /
          ((U (θ n)).transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) = deriv (slopeCost g.1) v := by
  intro U
  obtain ⟨c, C', hc, hC', hUb⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  obtain ⟨⟨h, hh, hinv⟩, -⟩ := km4_dual_taylor F P hU hP g hg
  let d₁ := c₀ * c / (2 * C')
  refine ⟨d₁, by positivity, fun θ d hd => ?_⟩
  let x (n : ℕ+) : ℝ := (n : ℕ)
  let a (n : ℕ+) := (U (θ n)).transverse * x n ^ ((2 : ℝ) / 3)
  let b (n : ℕ+) := (U (θ n)).height * x n ^ ((1 : ℝ) / 3)
  let q (n : ℕ+) := slopeTilt g (θ n) - d * b n / a n
  let p (n : ℕ+) := slopeTilt g (θ n)
  change ∀ᶠ n : ℕ+ in atTop, |q n - p n| ≤
      c₀ * (((nearestPowerBase n : ℕ+) : ℕ) : ℝ) ^ (-(20 : ℝ) / 3) ∧
    ∃ v : ℝ, |v| ≤ 5 / 4 ∧ q n = deriv (slopeCost g.1) v
  have hx (n : ℕ+) : 0 < x n := Nat.cast_pos.mpr n.2
  have hb (n : ℕ+) : 0 < b n := mul_pos (U (θ n)).height_pos (Real.rpow_pos_of_pos (hx n) _)
  have ha (n : ℕ+) : 0 < a n :=
    mul_pos (U (θ n)).transverse_pos (Real.rpow_pos_of_pos (hx n) _)
  have hgap (n : ℕ+) : |q n - p n| ≤ (c₀ / 2) * x n ^ (-(1 : ℝ) / 3) := by
    have hscale : b n / a n = ((U (θ n)).height / (U (θ n)).transverse) *
        x n ^ (-(1 : ℝ) / 3) := by
      dsimp only [b, a]
      rw [mul_div_mul_comm, ← Real.rpow_sub (hx n), show (1 : ℝ) / 3 - 2 / 3 = -1 / 3 by norm_num]
    rw [show q n - p n = -(d * (b n / a n)) by dsimp only [q, p]; ring, abs_neg, abs_mul,
      abs_of_pos (div_pos (hb n) (ha n)), hscale, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hx n).le _)
    calc
      _ ≤ d₁ * (C' / c) := mul_le_mul hd
        (div_le_div₀ hC'.le (hUb (θ n)).2.2.2 hc (hUb (θ n)).1)
        (div_nonneg (U (θ n)).height_pos.le (U (θ n)).transverse_pos.le)
        ((abs_nonneg d).trans hd)
      _ = c₀ / 2 := by dsimp only [d₁]; field_simp
  have hnat : Tendsto x atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hsmall : Tendsto (fun n => |q n - p n|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => abs_nonneg _) hgap
    have h3 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hnat).const_mul
      (c₀ / 2)
    rw [mul_zero] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply, neg_div]
  filter_upwards [km4_nearest_power_ratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hsmall.eventually (Iio_mem_nhds hh)] with n hn hnear
  refine ⟨(hgap n).trans ?_, ?_⟩
  · let K : ℝ := ((nearestPowerBase n : ℕ+) : ℕ)
    have hK : 0 < K := Nat.cast_pos.mpr (nearestPowerBase n).2
    have hR : K ^ 20 ≤ 2 * x n := ((div_lt_iff₀ (hx n)).mp hn).le
    have hpow : K ^ (-(20 : ℝ) / 3) = (K ^ 20) ^ (-(1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le]
      norm_num
    rw [hpow]
    calc (c₀ / 2) * x n ^ (-(1 : ℝ) / 3) ≤ c₀ * ((2 * x n) ^ (-(1 : ℝ) / 3)) := by
          rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (hx n).le, ← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hx n).le _)
          have htwo : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) := by
            rw [one_div, ← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          simpa only [mul_one_div] using mul_le_mul_of_nonneg_left htwo hc₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (pow_pos hK _) hR (by norm_num)) hc₀.le
  · obtain ⟨v, hv, _⟩ := hinv (θ n) (q n) hnear
    exact ⟨v, abs_le.mpr ⟨by simpa only [neg_div] using v.2.1.le, v.2.2.le⟩, hv.symm⟩

end FPPFluctuations.Landscape.Lattice
