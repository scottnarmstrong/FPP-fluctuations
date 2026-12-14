module

public import FPPFluctuations.Landscape.Main.Lattice.Join.Mixture
public import FPPFluctuations.Landscape.Main.Lattice.Currentgrid.RoundedLayers
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
import FPPFluctuations.Landscape.Main.Lattice.Height.LengthAverage
import FPPFluctuations.Landscape.Main.Lattice.Bpath.Rounding
import FPPFluctuations.Landscape.Main.Lattice.Currentgrid.Admissibility
import FPPFluctuations.Landscape.Main.Lattice.Taylor.Remainder
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Units.Equations
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The dual quadratic is the limit of the mean current height (ls:1070–1079). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem height_index_atTop : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  refine tendsto_atTop_atTop.mpr fun m => ⟨⟨m + 1, Nat.succ_pos m⟩, ?_⟩
  intro n hn
  exact (Nat.le_succ m).trans (show m + 1 ≤ (n : ℕ) from hn)

private theorem height_rpow_neg (p : ℝ) (hp : 0 < p) :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp height_index_atTop

private theorem height_length_error (ζ : ProbeExponent) (j : ℕ+ → ℕ+)
    (c C B D : ℝ) (hc : 0 < c) (hC : 0 < C) (hB : 0 ≤ B) (hD : 0 < D)
    (hj : ∀ᶠ n in atTop, (j n : ℝ) / respLayers ζ (nearestPowerBase n) ≤
      D * ((n : ℕ) : ℝ) ^ (-(ζ : ℝ))) :
    Tendsto (fun n =>
      let k := nearestPowerBase n
      let M := respLayers ζ k
      let L := (k : ℕ) ^ 19
      let R := ((k : ℕ) : ℝ) ^ 20
      (C * R ^ ((1 : ℝ) / 12) + 2 * (j n : ℕ) *
        (B * (((2 * M * L : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) / (M - (j n : ℕ) : ℕ)) /
        (c * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) atTop (𝓝 0) := by
  let e : ℝ := 1 + (ζ : ℝ)
  let A := C * (2 : ℝ) ^ ((1 : ℝ) / 12) / c
  let H := 4 * D * B * (4 * (2 : ℝ) ^ e) ^ ((1 : ℝ) / 3) / c
  have he : 1 ≤ e := by dsimp [e]; linarith only [ζ.2.1]
  have hζ : Tendsto (fun n : ℕ+ => D * ((n : ℕ) : ℝ) ^ (-(ζ : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (height_rpow_neg ζ ζ.2.1).const_mul D
  have hu : Tendsto (fun n : ℕ+ => A * ((n : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) +
      H * ((n : ℕ) : ℝ) ^ (-(2 * (ζ : ℝ) / 3))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, neg_div] using
      ((height_rpow_neg (1 / 4) (by norm_num)).const_mul A).add
        ((height_rpow_neg (2 * (ζ : ℝ) / 3) (by linarith only [ζ.2.1])).const_mul H)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => ?_) ?_
  · dsimp only
    positivity
  filter_upwards [hj, hζ.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    km4_nearest_power_ratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))]
    with n hjn hhalf hR
  let k := nearestPowerBase n
  let M := respLayers ζ k
  let L := (k : ℕ) ^ 19
  let R := ((k : ℕ) : ℝ) ^ 20
  let x : ℝ := (n : ℕ)
  let J := (j n : ℕ)
  have hx : 0 < x := Nat.cast_pos.mpr n.2
  have hR₁ : 1 ≤ R := one_le_pow₀ (by exact_mod_cast k.2)
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (pow_pos k.2 _)
  have hLR : (L : ℝ) ≤ R := by
    rw [show (L : ℝ) = ((k : ℕ) : ℝ) ^ 19 by exact Nat.cast_pow _ _]
    exact pow_le_pow_right₀ (by exact_mod_cast k.2) (by decide)
  have hR' : R ≤ 2 * x := ((div_lt_iff₀ hx).mp hR).le
  have hLp : (L : ℝ) = ((k : ℕ) : ℝ) ^ 19 := Nat.cast_pow _ _
  have hM : 0 < (M : ℝ) := by
    change 0 < (⌈R ^ e / (((k : ℕ) : ℝ) ^ 19)⌉₊ : ℝ)
    rw [← hLp]
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr
      (div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hR₁) _) hL))
  have hJM : (J : ℝ) < (M : ℝ) / 2 := by
    have hh := (div_lt_iff₀ hM).mp (hjn.trans_lt hhalf)
    linarith only [hh]
  have hJM' : J ≤ M := by exact_mod_cast (show (J : ℝ) ≤ M by linarith only [hJM, hM])
  have hratio : (J : ℝ) / (M - J : ℕ) ≤ 2 * (D * x ^ (-(ζ : ℝ))) := by
    calc
      _ ≤ (J : ℝ) / ((M : ℝ) / 2) := by
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (half_pos hM)
        rw [Nat.cast_sub hJM']
        linarith only [hJM]
      _ = 2 * ((J : ℝ) / M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hjn (by norm_num)
  have hsize : ((2 * M * L : ℕ) : ℝ) ≤ (4 * (2 : ℝ) ^ e) * x ^ e := by
    have hceil : (M : ℝ) ≤ R ^ e / L + 1 := by
      change (⌈R ^ e / (((k : ℕ) : ℝ) ^ 19)⌉₊ : ℝ) ≤ _
      rw [← hLp]
      exact (Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg (zero_le_one.trans hR₁) _) hL.le)).le
    have hprod := mul_le_mul_of_nonneg_right hceil hL.le
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at hprod
    have hRe : R ≤ R ^ e := by
      nth_rw 1 [← Real.rpow_one R]
      exact Real.rpow_le_rpow_of_exponent_le hR₁ he
    calc
      _ ≤ 4 * R ^ e := by push_cast; linarith only [hprod, hLR, hRe]
      _ ≤ 4 * (2 * x) ^ e := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hR' (zero_le_one.trans he)) (by norm_num)
      _ = _ := by rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hx.le, mul_assoc]
  have hsize' : ((2 * M * L : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤
      (4 * (2 : ℝ) ^ e) ^ ((1 : ℝ) / 3) * x ^ (e / 3) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hsize (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity : 0 ≤ 4 * (2 : ℝ) ^ e) (Real.rpow_nonneg hx.le e),
      ← Real.rpow_mul hx.le, div_eq_mul_inv e, one_div]
  have hx₃ := Real.rpow_pos_of_pos hx ((1 : ℝ) / 3)
  have hcut : C * R ^ ((1 : ℝ) / 12) / (c * x ^ ((1 : ℝ) / 3)) ≤ A * x ^ (-(1 : ℝ) / 4) := by
    calc
      _ ≤ C * (2 * x) ^ ((1 : ℝ) / 12) / (c * x ^ ((1 : ℝ) / 3)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hR' (by norm_num)) hC.le)
          (mul_nonneg hc.le hx₃.le)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hx.le]
        dsimp only [A]
        rw [show -(1 : ℝ) / 4 = 1 / 12 - 1 / 3 by norm_num, Real.rpow_sub hx]
        ring
  have htel : 2 * (J : ℝ) * (B * (((2 * M * L : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) /
      (M - J : ℕ) / (c * x ^ ((1 : ℝ) / 3)) ≤ H * x ^ (-(2 * (ζ : ℝ) / 3)) := by
    calc
      _ = (2 * B * ((J : ℝ) / (M - J : ℕ)) *
          (((2 * M * L : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) / (c * x ^ ((1 : ℝ) / 3)) := by ring
      _ ≤ (2 * B * (2 * (D * x ^ (-(ζ : ℝ)))) *
          ((4 * (2 : ℝ) ^ e) ^ ((1 : ℝ) / 3) * x ^ (e / 3))) / (c * x ^ ((1 : ℝ) / 3)) := by
        gcongr
      _ = _ := by
        dsimp only [H]
        rw [show -(2 * (ζ : ℝ) / 3) = (-(ζ : ℝ) + e / 3) - 1 / 3 by
          dsimp [e]; ring, Real.rpow_sub hx, Real.rpow_add hx]
        ring
  change (C * R ^ ((1 : ℝ) / 12) + _) / (c * x ^ ((1 : ℝ) / 3)) ≤ _
  rw [add_div]
  exact add_le_add hcut htel

/-- The expected height of the one-cut current converges to the dual quadratic. -/
theorem km4_current_mean_tendsto
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1)
    (ζ : ProbeExponent) (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ)
    (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ (θ : ℕ+ → Slope) (t : ℝ) (ht : 0 < t) (d : ℝ), |d| ≤ d₀ →
      ∀ j : ℕ+ → ℕ+, (∀ᶠ n in atTop, (j n : ℕ) = currentCutLayers n ⟨t, ht⟩) →
      let L := fun n => km4CurrentMixture P n g (θ n) (U (θ n)) ζ (j n) d (fun _ : Fin 1 => 0)
      (∀ᶠ n in atTop, Integrable (fun y : Fin 1 → ℝ => y 0) (L n)) ∧
      Tendsto (fun n => ∫ y : Fin 1 → ℝ, y 0 ∂L n) atTop (𝓝 (-t * d ^ 2 / 4)) := by
  intro U
  obtain ⟨c₀, C, B, hc₀, hC, hB, hmean⟩ := km4_height_length_average F P _hU _hP g _hg ζ
  obtain ⟨c, C', hc, hC', hU⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  obtain ⟨⟨h, hh, hinv⟩, htay⟩ := km4_dual_taylor F P _hU _hP g _hg
  let d₀ := c₀ * c / (2 * C')
  refine ⟨d₀, by positivity, ?_⟩
  intro θ t ht d hd j hj
  let T : Set.Ioi (0 : ℝ) := ⟨t, ht⟩
  let k := nearestPowerBase
  let R (n : ℕ+) := ((k n : ℕ) : ℝ) ^ 20
  let x (n : ℕ+) : ℝ := (n : ℕ)
  let r (n : ℕ+) : ℝ := ((j n : ℕ) * (k n : ℕ) ^ 19 : ℕ)
  let a (n : ℕ+) := (U (θ n)).transverse * x n ^ ((2 : ℝ) / 3)
  let b (n : ℕ+) := (U (θ n)).height * x n ^ ((1 : ℝ) / 3)
  let q (n : ℕ+) := slopeTilt g (θ n) - d * b n / a n
  let p (n : ℕ+) := slopeTilt g (θ n)
  let V (n : ℕ+) := dualSlopeCost g.1 (q n) - slopeCost g.1 (θ n) + q n * θ n
  let μ (n : ℕ+) := km4CurrentMixture P n g (θ n) (U (θ n)) ζ (j n) d (fun _ : Fin 1 => 0)
  dsimp only
  change (∀ᶠ n in atTop, Integrable (fun y : Fin 1 → ℝ => y 0) (μ n)) ∧
    Tendsto (fun n => ∫ y : Fin 1 → ℝ, y 0 ∂μ n) atTop (𝓝 (-t * d ^ 2 / 4))
  have hx (n : ℕ+) : 0 < x n := Nat.cast_pos.mpr n.2
  have hb (n : ℕ+) : 0 < b n := mul_pos (U (θ n)).height_pos (Real.rpow_pos_of_pos (hx n) _)
  have ha (n : ℕ+) : 0 < a n :=
    mul_pos (U (θ n)).transverse_pos (Real.rpow_pos_of_pos (hx n) _)
  have hα (n : ℕ+) : c ≤ (U (θ n)).transverse := (hU (θ n)).1
  have hβ (n : ℕ+) : (U (θ n)).height ≤ C' := (hU (θ n)).2.2.2
  have hgap (n : ℕ+) : |q n - p n| ≤ (c₀ / 2) * x n ^ (-(1 : ℝ) / 3) := by
    have hscale : b n / a n = ((U (θ n)).height / (U (θ n)).transverse) *
        x n ^ (-(1 : ℝ) / 3) := by
      dsimp only [b, a]
      rw [mul_div_mul_comm, ← Real.rpow_sub (hx n), show (1 : ℝ) / 3 - 2 / 3 = -1 / 3 by norm_num]
    rw [show q n - p n = -(d * (b n / a n)) by dsimp only [q, p]; ring, abs_neg, abs_mul,
      abs_of_pos (div_pos (hb n) (ha n)), hscale, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hx n).le _)
    calc
      _ ≤ d₀ * (C' / c) := mul_le_mul hd
        (div_le_div₀ hC'.le (hβ n) hc (hα n))
        (div_nonneg (U (θ n)).height_pos.le (U (θ n)).transverse_pos.le) ((abs_nonneg d).trans hd)
      _ = c₀ / 2 := by dsimp only [d₀]; field_simp
  have hsmall : Tendsto (fun n => |q n - p n|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => abs_nonneg _) hgap
    simpa only [neg_div, mul_zero] using (height_rpow_neg (1 / 3) (by norm_num)).const_mul (c₀ / 2)
  have hcut : ∀ᶠ n in atTop, |q n - p n| ≤ c₀ * (R n) ^ (-(1 : ℝ) / 3) := by
    filter_upwards [km4_nearest_power_ratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))]
      with n hn
    have hR : R n ≤ 2 * x n := ((div_lt_iff₀ (hx n)).mp hn).le
    have hRp : 0 < R n := pow_pos (Nat.cast_pos.mpr (k n).2) _
    refine (hgap n).trans ?_
    calc
      _ ≤ c₀ * ((2 * x n) ^ (-(1 : ℝ) / 3)) := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (hx n).le, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hx n).le _)
        have htwo : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 3) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left htwo hc₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hRp hR (by norm_num)) hc₀.le
  obtain ⟨hgrid, htime, D, hD, hratio⟩ := km4_current_grid ζ T
  have hJ : ∀ᶠ n in atTop, (j n : ℕ) < respLayers ζ (k n) := by
    filter_upwards [hgrid, hj] with n hn hjn
    rw [hjn]
    exact hn.2.1
  have htime' : Tendsto (fun n => r n / x n) atTop (𝓝 t) := by
    refine htime.congr' ?_
    filter_upwards [hj] with n hn
    simp only [r, x, k, Nat.cast_mul, Nat.cast_pow, hn, T]
  have hratio' : ∀ᶠ n in atTop, (j n : ℝ) / respLayers ζ (k n) ≤ D * x n ^ (-(ζ : ℝ)) := by
    filter_upwards [hratio, hj] with n hn hjn
    rw [hjn]
    exact hn
  let E (n : ℕ+) := C * (R n) ^ ((1 : ℝ) / 12) +
    2 * (j n : ℕ) * (B * (((2 * respLayers ζ (k n) * (k n : ℕ) ^ 19 : ℕ) : ℝ) ^
      ((1 : ℝ) / 3))) / (respLayers ζ (k n) - (j n : ℕ) : ℕ)
  have hfinite : ∀ᶠ n in atTop, Integrable (fun y : Fin 1 → ℝ => y 0) (μ n) ∧
      |(∫ y : Fin 1 → ℝ, y 0 ∂μ n) - r n / b n * V n| ≤ E n / b n := by
    filter_upwards [km4_bpath_nearestPowerBase_atTop.eventually hmean, hJ, hcut,
      hsmall.eventually (Iio_mem_nhds hh)] with n hm hjn hqn hnear
    obtain ⟨v, hv, _⟩ := hinv (θ n) (q n) hnear
    have hv' : |(v : ℝ)| ≤ 5 / 4 := abs_le.mpr
      ⟨by simpa only [neg_div] using v.2.1.le, v.2.2.le⟩
    exact hm n rfl (θ n) (U (θ n)) (j n) d hjn hqn ⟨v, hv', hv.symm⟩
  have hErr : Tendsto (fun n => (∫ y : Fin 1 → ℝ, y 0 ∂μ n) - r n / b n * V n)
      atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (height_length_error ζ j c C B D hc hC hB hD hratio')
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hfinite] with n hn
    refine hn.2.trans (div_le_div_of_nonneg_left (by dsimp only [E, R]; positivity)
      (mul_pos hc (Real.rpow_pos_of_pos (hx n) _)) ?_)
    exact mul_le_mul_of_nonneg_right (hU (θ n)).2.2.1 (Real.rpow_nonneg (hx n).le _)
  have hnorm (n : ℕ+) : (r n / b n) * (q n - p n) ^ 2 =
      (r n / x n) * (d ^ 2 * (U (θ n)).height / (U (θ n)).transverse ^ 2) := by
    have hsq : (x n ^ ((2 : ℝ) / 3)) ^ 2 = x n * x n ^ ((1 : ℝ) / 3) := by
      calc
        _ = x n ^ ((2 : ℝ) / 3 + 2 / 3) := by rw [sq, Real.rpow_add (hx n)]
        _ = x n ^ (1 + (1 : ℝ) / 3) := by congr 1; norm_num
        _ = _ := by rw [Real.rpow_add (hx n), Real.rpow_one]
    have hdq : q n - p n = -(d * b n / a n) := by dsimp only [q, p]; ring
    rw [hdq, neg_sq, div_pow]
    dsimp only [b, a]
    simp only [mul_pow, hsq]
    field_simp [(U (θ n)).transverse_pos.ne', (U (θ n)).height_pos.ne',
      (hx n).ne', (Real.rpow_pos_of_pos (hx n) ((1 : ℝ) / 3)).ne']
    rw [mul_right_comm (r n), mul_div_cancel_right₀ _
      (Real.rpow_pos_of_pos (hx n) ((1 : ℝ) / 3)).ne']
  have hquad (n : ℕ+) : r n / b n * ((q n - p n) ^ 2 / (2 * slopeCurvature g (θ n))) =
      (r n / x n) * (d ^ 2 / 4) := by
    obtain ⟨_, _, hunit⟩ := km4_units P g ζ σ hσ hg₂
    have he := (hunit (θ n)).1
    change slopeCurvature g (θ n) * (U (θ n)).transverse ^ 2 /
      (2 * (U (θ n)).height) = 1 at he
    have hb' : (0 : ℝ) < 2 * (U (θ n)).height := mul_pos zero_lt_two (U (θ n)).height_pos
    have he' := (div_eq_iff hb'.ne').mp he
    rw [← mul_div_assoc, hnorm]
    have hk : 0 < slopeCurvature g (θ n) := hg₂ (θ n)
    field_simp [(U (θ n)).transverse_pos.ne', hk.ne', (hx n).ne']
    linear_combination -(2 * r n * d ^ 2) * he'
  let rem (n : ℕ+) := r n / b n * (V n + (q n - p n) ^ 2 / (2 * slopeCurvature g (θ n)))
  have hrem : Tendsto rem atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let W := (t + 1) * (d ^ 2 * C' / c ^ 2) + 1
    have hW : 0 < W := by dsimp [W]; positivity
    obtain ⟨δ, hδ, htay'⟩ := htay (ε / W) (div_pos hε hW)
    filter_upwards [hsmall.eventually (Iio_mem_nhds hδ),
      htime'.eventually (Iio_mem_nhds (lt_add_one t))] with n hqn hrn
    have hnr : 0 ≤ r n / b n := div_nonneg (by dsimp [r]; positivity) (hb n).le
    have hbound : (r n / b n) * (q n - p n) ^ 2 < W := by
      rw [hnorm]
      have hunit : d ^ 2 * (U (θ n)).height / (U (θ n)).transverse ^ 2 ≤ d ^ 2 * C' / c ^ 2 :=
        div_le_div₀ (mul_nonneg (sq_nonneg d) hC'.le)
          (mul_le_mul_of_nonneg_left (hβ n) (sq_nonneg d))
          (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (hα n) _)
      refine (mul_le_mul hrn.le hunit (div_nonneg
        (mul_nonneg (sq_nonneg d) (U (θ n)).height_pos.le) (sq_nonneg _))
        (by linarith only [ht])).trans_lt ?_
      exact lt_add_one _
    have hs := htay' (θ n) (q n) hqn.le
    rw [Real.dist_eq, sub_zero]
    dsimp only [rem]
    rw [abs_mul, abs_of_nonneg hnr]
    calc
      _ ≤ (ε / W) * ((r n / b n) * (q n - p n) ^ 2) := by
        rw [← mul_left_comm]
        exact mul_le_mul_of_nonneg_left hs hnr
      _ < ε / W * W := mul_lt_mul_of_pos_left hbound (div_pos hε hW)
      _ = ε := div_mul_cancel₀ _ hW.ne'
  have hlead : Tendsto (fun n => -(r n / x n) * (d ^ 2 / 4)) atTop (𝓝 (-t * d ^ 2 / 4)) := by
    simpa only [mul_div_assoc] using htime'.neg.mul_const (d ^ 2 / 4)
  have htot := (hErr.add hrem).add hlead
  refine ⟨hfinite.mono fun _ hn => hn.1, ?_⟩
  simp only [add_zero, zero_add] at htot
  refine htot.congr fun n => ?_
  have hrem_eq : rem n = r n / b n * V n + (r n / x n) * (d ^ 2 / 4) := by
    unfold rem
    exact (mul_add _ _ _).trans (congrArg (fun z => r n / b n * V n + z) (hquad n))
  change (_ - r n / b n * V n) + rem n + -(r n / x n) * (d ^ 2 / 4) = _
  rw [hrem_eq]
  ring

end FPPFluctuations.Landscape.Lattice
