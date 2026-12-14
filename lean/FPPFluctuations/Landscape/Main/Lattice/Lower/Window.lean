module

public import FPPFluctuations.Landscape.Main.Lattice.Window.Estimate
public import FPPFluctuations.Landscape.Main.Lattice.Nodal.Coordinates
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeReward
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import Mathlib.Algebra.Order.Round

/-! A common cost witness for all rounded diagonal pairs in ls:952. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem km4_lower_round_offset (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (x t : ℝ) :
    |transverseOffset θ (roundedLatticeVertex n θ U x t) -
      U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * x| ≤ 1 / 2 := by
  let c : ℤ := round (((n : ℕ) : ℝ) * t)
  let A := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * x
  change |((round (A + (θ : ℝ) * c) : ℤ) : ℝ) - (θ : ℝ) * c - A| ≤ _
  rw [sub_sub, add_comm ((θ : ℝ) * c), abs_sub_comm]
  exact abs_sub_round _

private theorem km4_lower_offset_sub (θ : Slope) (u v : Vertex 1) :
    transverseOffset θ (v - u) = transverseOffset θ v - transverseOffset θ u := by
  change (((v.2 0 - u.2 0 : ℤ)) : ℝ) - (θ : ℝ) * ((v.1 - u.1 : ℤ) : ℝ) =
    ((v.2 0 : ℝ) - (θ : ℝ) * v.1) - ((u.2 0 : ℝ) - (θ : ℝ) * u.1)
  push_cast
  ring

/-- After rounding both endpoints, the time gap grows while the error in
transverse displacement stays at most one. The window bound uses one witness
over the entire starting interval. -/
theorem km4_lower_rounded_window
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1) :
    ∃ M A c C β : ℝ, 0 < M ∧ 1 ≤ A ∧ 0 < c ∧ 0 < C ∧ 0 < β ∧
      ∀ (n : ℕ+) (θ : Slope) (t a : ℝ), 0 < t → M ≤ ((n : ℕ) : ℝ) * t →
        let U := latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
        (∀ x, (roundedLatticeVertex n θ U x 0).1 < (roundedLatticeVertex n θ U x t).1) ∧
        ∃ Z : Config 1 → ℝ, Measurable Z ∧
          (∀ z : ℝ, 1 ≤ z → P {w | z < Z w} ≤ ENNReal.ofReal (C * Real.exp (-(c * z ^ β)))) ∧
          ∀ᵐ w ∂P, ∀ x ∈ Icc a (a + t ^ ((2 : ℝ) / 3)), ∀ z : ℝ, 1 ≤ z → Z w ≤ z →
            -(A * z ^ C) * t ^ ((1 : ℝ) / 3) ≤
              latticeReward n g θ U w (roundedLatticeVertex n θ U x 0)
                (roundedLatticeVertex n θ U x t) := by
  obtain ⟨u₀, c, C, β, hu₀, hc, hC, hβ, hwin⟩ := km4_cost_window F P hU hP g hg
  obtain ⟨d, B, hd, hB, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  let M := max 4 (2 / u₀)
  let L := 1 + Real.log (3 + 4 * B)
  let A := max 1 (C * (1 + L ^ C) / d)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by linarith only [hB]))
  refine ⟨M, A, c, C, β, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    le_max_left _ _, hc, hC, hβ, ?_⟩
  intro n θ t a ht hlarge
  let U := latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
  let N := ((n : ℕ) : ℝ)
  let s := N * t / 2
  let W := U.transverse * N ^ ((2 : ℝ) / 3)
  let l := round (N * t)
  let u x := roundedLatticeVertex n θ U x 0
  let v x := roundedLatticeVertex n θ U x t
  have hN : 0 < N := by dsimp [N]; positivity
  have hs : 2 ≤ s := by
    have := (le_max_left (4 : ℝ) (2 / u₀)).trans hlarge
    dsimp [s]
    linarith only [this]
  have hs₀ : 0 < s := by linarith only [hs]
  have hs₁ : 1 ≤ s := by linarith only [hs]
  have hu (x : ℝ) : (u x).1 = 0 := by
    change round (N * 0) = 0
    rw [mul_zero, ← Int.cast_zero (R := ℝ), round_intCast]
  have hv (x : ℝ) : (v x).1 = l := rfl
  have hround : -(1 / 2 : ℝ) ≤ N * t - l ∧ N * t - l ≤ 1 / 2 :=
    abs_le.mp (abs_sub_round (N * t))
  have hs_eq : N * t = 2 * s := by dsimp [s]; ring
  have hsl : s ≤ (l : ℝ) := by linarith only [hround.2, hs, hs_eq]
  have hlu : (l : ℝ) ≤ 4 * s := by linarith only [hround.1, hs, hs_eq]
  have hchord : 1 ≤ u₀ * (l : ℝ) := by
    have hm := (le_max_right 4 (2 / u₀)).trans hlarge
    have hms : 2 / u₀ ≤ 2 * s := hs_eq ▸ hm
    have hmul := (div_le_iff₀ hu₀).mp hms
    have hlmul := mul_le_mul_of_nonneg_left hsl hu₀.le
    linarith only [hmul, hlmul]
  refine ⟨fun x => ?_, ?_⟩
  · rw [hu, hv]
    exact_mod_cast hs₀.trans_le hsl
  obtain ⟨Z, hmeas, hZ, htail, hcost⟩ := hwin θ s 0 (W * a) hs
  refine ⟨Z, hmeas, htail, ?_⟩
  have hW : 0 ≤ W := mul_nonneg U.transverse_pos.le (Real.rpow_nonneg hN.le _)
  have hpow (r : ℝ) (hr : 0 ≤ r) :
      s ^ r ≤ N ^ r * t ^ r := by
    rw [← Real.mul_rpow hN.le ht.le]
    exact Real.rpow_le_rpow hs₀.le (by dsimp [s]; linarith only [mul_pos hN ht]) hr
  have htwo : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (2 : ℝ) / 3 ≤ 1)
  have hwidth : W * t ^ ((2 : ℝ) / 3) ≤ (2 * B) * s ^ ((2 : ℝ) / 3) := by
    calc
      _ = U.transverse * (N * t) ^ ((2 : ℝ) / 3) := by
        rw [Real.mul_rpow hN.le ht.le, ← mul_assoc]
      _ = (U.transverse * 2 ^ ((2 : ℝ) / 3)) * s ^ ((2 : ℝ) / 3) := by
        rw [hs_eq, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs₀.le, mul_assoc]
      _ ≤ (B * 2) * s ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_right
        (mul_le_mul ((hbounds θ).2.1) htwo (Real.rpow_nonneg (by norm_num) _) hB.le)
        (Real.rpow_nonneg hs₀.le _)
      _ = _ := by rw [mul_comm B 2]
  have hs₂ : 1 ≤ s ^ ((2 : ℝ) / 3) := Real.one_le_rpow hs₁ (by norm_num)
  have hs₃ : 1 ≤ s ^ ((1 : ℝ) / 3) := Real.one_le_rpow hs₁ (by norm_num)
  filter_upwards [hcost] with w hw
  intro x hx z hz hwz
  let y := transverseOffset θ (v x - u x)
  let q := |transverseOffset θ (u x) - W * a| + |transverseOffset θ (v x) - W * a|
  have hru : |transverseOffset θ (u x) - W * x| ≤ 1 / 2 :=
    km4_lower_round_offset n θ U x 0
  have hrv : |transverseOffset θ (v x) - W * x| ≤ 1 / 2 :=
    km4_lower_round_offset n θ U x t
  have hyl : |y| ≤ 1 := by
    dsimp only [y]
    rw [km4_lower_offset_sub]
    calc
      _ ≤ |transverseOffset θ (v x) - W * x| + |transverseOffset θ (u x) - W * x| := by
        simpa only [abs_sub_comm (W * x) (transverseOffset θ (u x))] using
          abs_sub_le (transverseOffset θ (v x)) (W * x) (transverseOffset θ (u x))
      _ ≤ 1 := by linarith only [hru, hrv]
  have hgap : (((v x - u x).1 : ℤ) : ℝ) = l := by
    change (( (v x).1 - (u x).1 : ℤ) : ℝ) = _
    rw [hu, hv, sub_zero]
  have htime : ((v x).1 : ℝ) ≤ 0 + 8 * s := by rw [hv]; linarith only [hlu, hs]
  have habs := (hw (u x) (v x) (by rw [hu]; norm_num) htime
    (hgap ▸ hsl) (hgap ▸ hlu) (hgap ▸ hyl.trans hchord)).2
  change |(passageTime w (u x) (v x) : ℝ) - tangentCost g θ (v x - u x)| + _ ≤
    C * y ^ 2 / s + C * s ^ ((1 : ℝ) / 3) *
      (Z w + Real.log (2 + q / s ^ ((2 : ℝ) / 3))) ^ C at habs
  have hxa : |W * x - W * a| ≤ (2 * B) * s ^ ((2 : ℝ) / 3) := by
    rw [← mul_sub, abs_of_nonneg (mul_nonneg hW (sub_nonneg.mpr hx.1))]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hx.2]) hW).trans hwidth
  have hqu := (abs_sub_le (transverseOffset θ (u x)) (W * x) (W * a)).trans
    (add_le_add hru hxa)
  have hqv := (abs_sub_le (transverseOffset θ (v x)) (W * x) (W * a)).trans
    (add_le_add hrv hxa)
  have hlog : Real.log (2 + q / s ^ ((2 : ℝ) / 3)) ≤ Real.log (3 + 4 * B) := by
    have hq : q ≤ (1 + 4 * B) * s ^ ((2 : ℝ) / 3) := by
      dsimp only [q]
      linarith only [hqu, hqv, hs₂]
    have hdiv := (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hs₂)).mpr hq
    apply Real.log_le_log
    · have hq₀ : 0 ≤ q := add_nonneg (abs_nonneg _) (abs_nonneg _)
      linarith only [div_nonneg hq₀ (zero_le_one.trans hs₂)]
    · linarith only [hdiv]
  have hlog₀ : 0 ≤ Real.log (2 + q / s ^ ((2 : ℝ) / 3)) := by
    apply Real.log_nonneg
    have hq₀ : 0 ≤ q := add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith only [div_nonneg hq₀ (zero_le_one.trans hs₂)]
  have hnoise : (Z w + Real.log (2 + q / s ^ ((2 : ℝ) / 3))) ^ C ≤ L ^ C * z ^ C := by
    rw [← Real.mul_rpow (zero_le_one.trans hL) (zero_le_one.trans hz)]
    apply Real.rpow_le_rpow (add_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (hZ w)) hlog₀) _ hC.le
    have hm := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hL)
    linarith only [hwz, hlog, hm, show L = 1 + Real.log (3 + 4 * B) from rfl]
  have hzC := Real.one_le_rpow hz hC.le
  have hquad : C * y ^ 2 / s ≤ C * s ^ ((1 : ℝ) / 3) * z ^ C := by
    have hy₂ : y ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith only [hyl, abs_nonneg y]
    calc
      _ ≤ C := (div_le_iff₀ hs₀).mpr (by nlinarith only [hy₂, hs₁, hC])
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left hs₃ hC.le
        have h₂ := mul_le_mul_of_nonneg_left hzC
          (mul_nonneg hC.le (zero_le_one.trans hs₃))
        linarith only [h₁, h₂]
  have herror : (passageTime w (u x) (v x) : ℝ) - tangentCost g θ (v x - u x) ≤
      C * (1 + L ^ C) * (s ^ ((1 : ℝ) / 3) * z ^ C) := by
    have hn' := mul_le_mul_of_nonneg_left hnoise (mul_nonneg hC.le (zero_le_one.trans hs₃))
    linarith only [habs, le_abs_self ((passageTime w (u x) (v x) : ℝ) -
      tangentCost g θ (v x - u x)), abs_nonneg ((stripTime (u x).1 (v x).1 w (u x) (v x)).toReal
        - tangentCost g θ (v x - u x)), hquad, hn']
  have hA : C * (1 + L ^ C) ≤ A * U.height := by
    have hAd := (div_le_iff₀ hd).mp (le_max_right 1 (C * (1 + L ^ C) / d))
    exact hAd.trans (mul_le_mul_of_nonneg_left (hbounds θ).2.2.1
      (zero_le_one.trans (le_max_left _ _)))
  unfold latticeReward
  apply (le_div_iff₀ (mul_pos U.height_pos (Real.rpow_pos_of_pos hN _))).mpr
  have hscale := mul_le_mul hA
    (mul_le_mul_of_nonneg_right (hpow ((1 : ℝ) / 3) (by norm_num)) (zero_le_one.trans hzC))
    (mul_nonneg (zero_le_one.trans hs₃) (zero_le_one.trans hzC))
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) U.height_pos.le)
  linarith only [herror, hscale]

end FPPFluctuations.Landscape.Lattice
