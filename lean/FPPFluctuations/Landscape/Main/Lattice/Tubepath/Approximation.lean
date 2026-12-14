module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Frozen.Landscape.Defs.LocalIndices
public import FPPFluctuations.Landscape.Main.Lattice.Nodal.Coordinates
public import FPPFluctuations.Landscape.Main.Lattice.Strip.Reward
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
import FPPFluctuations.Landscape.Main.Lattice.Tubepath.Escape
import FPPFluctuations.Landscape.Main.Lattice.Cover.Mesh
import FPPFluctuations.Landscape.Main.Lattice.Cover.Walk
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Window.Estimate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Tactic.Linarith

/-! The finite-list lattice approximation for the local dependence estimate, ls:964–972. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem km4_tube_round_zero (n : ℕ+) (θ : Slope) (U : LatticeUnits) (x : ℝ) :
    (roundedLatticeVertex n θ U x 0).1 = 0 := by
  change round (((n : ℕ) : ℝ) * 0) = 0
  rw [mul_zero, ← Int.cast_zero (R := ℝ), round_intCast]

private theorem km4_tube_round_offset (n : ℕ+) (θ : Slope) (U : LatticeUnits) (x t : ℝ) :
    |transverseOffset θ (roundedLatticeVertex n θ U x t) -
      U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * x| ≤ 1 / 2 := by
  let c : ℤ := round (((n : ℕ) : ℝ) * t)
  let D := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  change |((round (D * x + (θ : ℝ) * c) : ℤ) : ℝ) - (θ : ℝ) * c - D * x| ≤ _
  rw [sub_sub, add_comm, abs_sub_comm]
  exact abs_sub_round _

private theorem km4_tube_window_lower
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1) :
    ∃ M L c C δ : ℝ, 0 < M ∧ 0 < L ∧ 0 < c ∧ 0 < C ∧ 0 < δ ∧
      ∀ (n : ℕ+) (θ : Slope) (t ρ a : ℝ), 0 < t → 1 ≤ ρ →
        let s := ((n : ℕ) : ℝ) * t / 2
        2 ≤ s → L * ρ ≤ s ^ ((1 : ℝ) / 3) →
        let U := latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
        ∃ E : Set (Config 1), P E ≤ ENNReal.ofReal (C * Real.exp (-(c * ρ ^ δ))) ∧
          ∀ᵐ w ∂P, w ∉ E → ∀ x ∈ Icc a (a + t ^ ((2 : ℝ) / 3)), ∀ y : ℝ,
            |x - y| ≤ ρ * t ^ ((2 : ℝ) / 3) →
            let u := roundedLatticeVertex n θ U x 0
            let v := roundedLatticeVertex n θ U y t
            ∀ h : u.1 + 2 ≤ v.1,
              -(M * ρ ^ 2 * t ^ ((1 : ℝ) / 3)) ≤ stripReward n g θ U w u v h := by
  obtain ⟨u₀, c, C, β, hu₀, hc, hC, hβ, hwin⟩ := km4_cost_window F P hU hP g hg
  obtain ⟨b, B, hb, hB, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  let J := 2 * B + 1
  let K := 6 * B + 3
  let δ := 1 / C
  let G := 1 + Real.log K + 1 / δ
  let M := (C * (J ^ 2 + G ^ C)) / b
  let L := J / u₀
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hK : 1 ≤ K := by dsimp [K]; linarith only [hB]
  have hG : 1 ≤ G := by dsimp [G]; linarith only [Real.log_nonneg hK, one_div_pos.mpr hδ]
  have hM : 0 < M := by
    dsimp only [M]
    exact div_pos (mul_pos hC (add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.rpow_pos_of_pos
      (zero_lt_one.trans_le hG) _))) hb
  refine ⟨M, L, c, C, δ * β, hM, by dsimp [L, J]; positivity, hc, hC, mul_pos hδ hβ, ?_⟩
  intro n θ t ρ a ht hρ s hs hL U
  let N := ((n : ℕ) : ℝ)
  let D := U.transverse * N ^ ((2 : ℝ) / 3)
  let Q := U.height * N ^ ((1 : ℝ) / 3)
  let S := t ^ ((2 : ℝ) / 3)
  let H := t ^ ((1 : ℝ) / 3)
  let r := s ^ ((1 : ℝ) / 3)
  let l := round (N * t)
  let u x := roundedLatticeVertex n θ U x 0
  let v y := roundedLatticeVertex n θ U y t
  have hN : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := mul_pos U.transverse_pos (Real.rpow_pos_of_pos hN _)
  have hQ : 0 < Q := km4_tube_reward_den_pos n U
  have hS : 0 < S := Real.rpow_pos_of_pos ht _
  have hH : 0 < H := Real.rpow_pos_of_pos ht _
  have hs₀ : 0 < s := by linarith only [hs]
  have hr : 0 < r := Real.rpow_pos_of_pos hs₀ _
  have hr₁ : 1 ≤ r := Real.one_le_rpow (by linarith only [hs]) (by norm_num)
  have hr₂ : r ^ 2 = s ^ ((2 : ℝ) / 3) := km4_cover_third_sq hs₀.le
  have hr₃ : r ^ 3 = s := km4_cover_third_pow hs₀.le
  have hρ₀ := zero_lt_one.trans_le hρ
  have hr₂₁ : 1 ≤ r ^ 2 := one_le_pow₀ hr₁
  have hρ₂₁ : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
  have hs_eq : N * t = 2 * s := by dsimp [s, N]; ring
  have huc (x : ℝ) : (u x).1 = 0 := km4_tube_round_zero n θ U x
  have hvc (y : ℝ) : (v y).1 = l := rfl
  have hround := abs_le.mp (abs_sub_round (N * t))
  have hsl : s ≤ (l : ℝ) := by linarith only [hround.2, hs, hs_eq]
  have hlu : (l : ℝ) ≤ 4 * s := by linarith only [hround.1, hs, hs_eq]
  have hwidth : D * S ≤ (2 * B) * r ^ 2 := calc
    _ = U.transverse * (N * t) ^ ((2 : ℝ) / 3) := by
      rw [Real.mul_rpow hN.le ht.le]; ring
    _ = (U.transverse * (2 : ℝ) ^ ((2 : ℝ) / 3)) * r ^ 2 := by
      rw [hs_eq, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs₀.le, hr₂, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [mul_comm 2 B]
      apply mul_le_mul (hbounds θ).2.1 _ (Real.rpow_nonneg (by norm_num) _) hB.le
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) / 3 ≤ 1)
  have hheight : b * r ≤ Q * H := calc
    _ ≤ b * (N * t) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs₀.le (by linarith only [hs, hs_eq]) (by norm_num)) hb.le
    _ ≤ _ := by
      rw [Real.mul_rpow hN.le ht.le]
      change _ ≤ (U.height * _) * _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbounds θ).2.2.1 (by positivity)
  obtain ⟨Z, _, hZ, htail, hcost⟩ := hwin θ s 0 (D * a) hs
  let z := ρ ^ δ
  have hz : 1 ≤ z := Real.one_le_rpow hρ hδ.le
  have hzC : z ^ C = ρ := by
    change (ρ ^ δ) ^ C = ρ
    rw [← Real.rpow_mul hρ₀.le, show δ * C = 1 from one_div_mul_cancel hC.ne', Real.rpow_one]
  refine ⟨{w | z < Z w}, ?_, ?_⟩
  · have hh := htail z hz
    simpa only [z, ← Real.rpow_mul hρ₀.le] using hh
  filter_upwards [hcost] with w hw
  intro hwz x hx y hxy _ _ h
  change ¬ z < Z w at hwz
  let yu := transverseOffset θ (u x)
  let yv := transverseOffset θ (v y)
  let e := transverseOffset θ (v y - u x)
  let q := |yu - D * a| + |yv - D * a|
  have hru : |yu - D * x| ≤ 1 / 2 := km4_tube_round_offset n θ U x 0
  have hrv : |yv - D * y| ≤ 1 / 2 := km4_tube_round_offset n θ U y t
  have he : e = yv - yu := by
    simp only [e, yu, yv, transverseOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
    ring
  have hxy' : |D * y - D * x| ≤ D * (ρ * S) := by
    rw [← mul_sub, abs_mul, abs_of_pos hD, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hxy hD.le
  have hDS : D * (ρ * S) ≤ 2 * B * (ρ * r ^ 2) := by
    have hh := mul_le_mul_of_nonneg_left hwidth hρ₀.le
    convert hh using 1 <;> ring
  have hρr : 1 ≤ ρ * r ^ 2 := one_le_mul_of_one_le_of_one_le hρ hr₂₁
  have he' : |e| ≤ J * ρ * r ^ 2 := by
    rw [he]
    have h₁ := abs_sub_le yv (D * y) yu
    have h₂ := abs_sub_le (D * y) (D * x) yu
    rw [abs_sub_comm (D * x) yu] at h₂
    dsimp only [J]
    linarith only [h₁, h₂, hru, hrv, hxy', hDS, hρr]
  have hel : |e| ≤ u₀ * (l : ℝ) := by
    have hJr : J * ρ ≤ u₀ * r := by
      have hh := mul_le_mul_of_nonneg_right hL hu₀.le
      dsimp only [L] at hh
      rwa [mul_right_comm, div_mul_cancel₀ _ hu₀.ne', mul_comm r] at hh
    calc
      _ ≤ J * ρ * r ^ 2 := he'
      _ ≤ u₀ * r * r ^ 2 := mul_le_mul_of_nonneg_right hJr (sq_nonneg _)
      _ = u₀ * s := by rw [← hr₃]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsl hu₀.le
  have hl : (((v y - u x).1 : ℤ) : ℝ) = l := by
    change (((v y).1 - (u x).1 : ℤ) : ℝ) = _
    rw [huc, hvc, sub_zero]
  have habs := (hw (u x) (v y) (by rw [huc]; norm_num)
    (by rw [hvc]; linarith only [hlu, hs]) (hl ▸ hsl) (hl ▸ hlu) (hl ▸ hel)).2
  rw [← hr₂] at habs
  change _ ≤ C * e ^ 2 / s + C * r * (Z w + Real.log (2 + q / r ^ 2)) ^ C at habs
  have hxa : |D * x - D * a| ≤ D * S := by
    rw [← mul_sub, abs_of_nonneg (mul_nonneg hD.le (sub_nonneg.mpr hx.1))]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (by linarith only [hx.2])) hD.le
  have hq : q ≤ (K - 2) * (ρ * r ^ 2) := by
    have h₁ := (abs_sub_le yu (D * x) (D * a)).trans (add_le_add hru hxa)
    have h₂ := (abs_sub_le yv (D * y) (D * a)).trans
      (add_le_add hrv (abs_sub_le (D * y) (D * x) (D * a)))
    have hh := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg r) hρ)
      (show 0 ≤ 2 * B by positivity)
    dsimp only [q, K]
    linarith only [h₁, h₂, hxy', hxa, hwidth, hDS, hρr, hh]
  have harg : 1 ≤ 2 + q / r ^ 2 := by
    have hq₀ : 0 ≤ q := add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith only [div_nonneg hq₀ (sq_nonneg r)]
  have hlog : Real.log (2 + q / r ^ 2) ≤ (Real.log K + 1 / δ) * z := by
    refine (Real.log_le_log (zero_lt_one.trans_le harg) ?_).trans (km4_tube_log_bound hK hδ hρ)
    have hh : q / r ^ 2 ≤ (K - 2) * ρ :=
      (div_le_iff₀ (sq_pos_of_pos hr)).mpr (by rw [mul_assoc]; exact hq)
    linarith only [hh, hρ]
  have hnoise : (Z w + Real.log (2 + q / r ^ 2)) ^ C ≤ G ^ C * ρ := by
    rw [← hzC, ← Real.mul_rpow (zero_le_one.trans hG) (zero_le_one.trans hz)]
    apply Real.rpow_le_rpow (add_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (hZ w))
      (Real.log_nonneg harg)) _ hC.le
    dsimp only [G]
    linarith only [le_of_not_gt hwz, hlog]
  have hquad : C * e ^ 2 / s ≤ C * J ^ 2 * ρ ^ 2 * r := by
    apply (div_le_iff₀ hs₀).mpr
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he' 2) hC.le
    rw [sq_abs] at hh
    rw [← hr₃]
    convert hh using 1; ring
  have hnoise' : C * r * (Z w + Real.log (2 + q / r ^ 2)) ^ C ≤ C * G ^ C * ρ ^ 2 * r := by
    have hp : ρ ≤ ρ ^ 2 := by nlinarith only [hρ, mul_nonneg hρ₀.le (sub_nonneg.mpr hρ)]
    have hh := mul_le_mul_of_nonneg_left (hnoise.trans (mul_le_mul_of_nonneg_left hp
      (Real.rpow_nonneg (zero_le_one.trans hG) _))) (mul_pos hC hr).le
    convert hh using 1; ring
  have herr : (stripTime (u x).1 (v y).1 w (u x) (v y)).toReal - tangentCost g θ (v y - u x) ≤
      (C * (J ^ 2 + G ^ C)) * ρ ^ 2 * r := by
    linarith only [habs, hquad, hnoise', abs_nonneg ((passageTime w (u x) (v y) : ℝ) -
      tangentCost g θ (v y - u x)), le_abs_self ((stripTime (u x).1 (v y).1 w (u x) (v y)).toReal -
      tangentCost g θ (v y - u x))]
  have hscale : (C * (J ^ 2 + G ^ C)) * ρ ^ 2 * r ≤ M * ρ ^ 2 * H * Q := calc
    _ = M * ρ ^ 2 * (b * r) := by dsimp [M]; field_simp
    _ ≤ M * ρ ^ 2 * (Q * H) := mul_le_mul_of_nonneg_left hheight (by positivity)
    _ = _ := by ring
  change _ ≤ (tangentCost g θ (v y - u x) - (stripTime (u x).1 (v y).1 w (u x) (v y)).toReal) / Q
  apply (le_div_iff₀ hQ).mpr
  linarith only [herr, hscale]

/-- Restricted strip rewards approximate the unrestricted vector on one configuration.
The error estimate holds simultaneously for the starts in each prescribed interval. -/
theorem km4_tube_approx
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ C : ℝ, 0 < C ∧ ∃ Cp : ℝ → ℝ, (∀ p > 0, 0 < Cp p) ∧
      ∀ (t ρ : ℝ), 0 < t → 1 ≤ ρ →
        let r := ρ * t ^ ((2 : ℝ) / 3)
        ∀ (k : ℕ) (x y : Fin k → ℝ), (∀ j, |x j - y j| ≤ r) →
          ∀ᶠ n : ℕ+ in atTop, ∀ θ : Slope,
            let u := fun j => roundedLatticeVertex n θ (U θ) (x j) 0
            let v := fun j => roundedLatticeVertex n θ (U θ) (y j) t
            ∃ (h : ∀ j, (u j).1 + 2 ≤ (v j).1) (N : ℕ) (z : Fin N → ℝ)
              (W : Config 1 → Fin N → ℝ)
              (A : ∀ j : Fin k, (LocalIndices z (x j) (C * r) → ℝ) → ℝ),
              Measurable W ∧ iIndepFun (fun i w => W w i) P ∧
              (∀ j, Measurable (A j) ∧ Monotone (A j)) ∧
              let X := fun w j => stripReward n g θ (U θ) w (u j) (v j) (h j)
              let S := fun w j => A j (fun i => W w i)
              (∀ᵐ w ∂P, ∀ j, S w j ≤ X w j) ∧
              ∀ (a p : ℝ), 0 < p →
                P {w | ∃ j, x j ∈ Icc a (a + t ^ ((2 : ℝ) / 3)) ∧ S w j < X w j}
                  ≤ ENNReal.ofReal (Cp p * ρ ^ (-p)) := by
  classical
  intro U
  obtain ⟨c, C, hc, hC, hlin⟩ := km4_linear_walk F P g ζ σ hσ hg₂ _hU _hP _hg
  obtain ⟨M, L, c₀, C₀, δ, hM, _, hc₀, hC₀, hδ, hwindow⟩ :=
    km4_tube_window_lower F P g ζ σ hσ hg₂ _hU _hP _hg
  obtain ⟨b, _, hb, _, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  let A := max 2 (1 + 2 * (8 * C + (M + 1)) / c)
  have hA : 8 * C + (M + 1) ≤ c * (A - 1) / 2 := by
    have hh := le_max_right (2 : ℝ) (1 + 2 * (8 * C + (M + 1)) / c)
    have hdiv : 2 * (8 * C + (M + 1)) / c ≤ A - 1 := by linarith only [hh]
    have hm := (div_le_iff₀ hc).mp hdiv
    linarith only [hm, show (A - 1) * c = c * (A - 1) by ring]
  choose Bw hwB hpw using fun p => km4_tube_power_tail c₀ δ p hc₀ hδ
  choose Bc hcB hpc using fun p => km4_tube_power_tail c 3 (p + 1) hc (by norm_num)
  let Cp (p : ℝ) := C₀ * Bw p + 14 * C * Bc p
  refine ⟨A, (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _), Cp,
    fun p _ => add_pos (mul_pos hC₀ (hwB p)) (mul_pos (by positivity) (hcB p)), ?_⟩
  intro t ρ ht hρ r k x y hxy
  let S := t ^ ((2 : ℝ) / 3)
  let τ := 2 * t
  let S' := τ ^ ((2 : ℝ) / 3)
  let K := ⌈ρ ^ 3⌉₊
  let H := t ^ ((1 : ℝ) / 3)
  have hS : 0 < S := Real.rpow_pos_of_pos ht _
  have hH : 0 < H := Real.rpow_pos_of_pos ht _
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hSS' : S ≤ S' := Real.rpow_le_rpow ht.le (by dsimp [τ]; linarith only [ht]) (by norm_num)
  have hρ₀ := zero_lt_one.trans_le hρ
  have hK : ρ ^ 3 ≤ (K : ℝ) := Nat.le_ceil _
  have hK₁ : 1 ≤ K := by exact_mod_cast (one_le_pow₀ hρ (n := 3)).trans hK
  have hN : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
    PNat.tendsto_comp_val_iff.mpr tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) * t / 2) atTop atTop := by
    exact (hN.atTop_mul_const ht).atTop_div_const (by norm_num)
  have hs₁ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hs
  have hs₂ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hs
  filter_upwards [hs.eventually_ge_atTop (max 2 (K : ℝ)), hs₁.eventually_ge_atTop (L * ρ),
    hs₂.eventually_ge_atTop (2 / b)] with n hsN hsL hsB
  intro θ u v
  let N := ((n : ℕ) : ℝ)
  let s := N * t / 2
  let D := (U θ).transverse * N ^ ((2 : ℝ) / 3)
  let l := round (N * t)
  let f (z : Vertex 1) := (latticeCoordinates n θ (U θ) z).1
  have hN₀ : 0 < N := by dsimp [N]; positivity
  have hD : 0 < D := mul_pos (U θ).transverse_pos (Real.rpow_pos_of_pos hN₀ _)
  have hsN₂ : 2 ≤ s := (le_max_left _ _).trans hsN
  have hsNK : 2 * (K : ℝ) ≤ τ * N := by
    have hh : (K : ℝ) ≤ s := (le_max_right _ _).trans hsN
    dsimp [s, τ] at hh ⊢
    nlinarith only [hh]
  have huc (j : Fin k) : (u j).1 = 0 := km4_tube_round_zero n θ (U θ) (x j)
  have hvc (j : Fin k) : (v j).1 = l := rfl
  have hl := abs_le.mp (abs_sub_round (N * t))
  have hl₂ : (2 : ℤ) ≤ l := by
    have hh : (2 : ℝ) ≤ (l : ℝ) := by change 2 ≤ N * t / 2 at hsN₂; linarith only [hl.2, hsN₂]
    exact_mod_cast hh
  have hgap (j : Fin k) : (u j).1 + 2 ≤ (v j).1 := by rw [huc, hvc, zero_add]; exact hl₂
  have hmesh : 2 / D ≤ S := by
    apply (div_le_iff₀ hD).mpr
    have hh : 2 ≤ b * s ^ ((2 : ℝ) / 3) := by
      have hh' := (div_le_iff₀ hb).mp hsB
      change 2 ≤ s ^ ((2 : ℝ) / 3) * b at hh'
      rwa [mul_comm] at hh'
    calc
      _ ≤ b * s ^ ((2 : ℝ) / 3) := hh
      _ ≤ (U θ).transverse * (N * t) ^ ((2 : ℝ) / 3) :=
        mul_le_mul (hbounds θ).1 (Real.rpow_le_rpow (by dsimp [s]; positivity)
          (by dsimp [s]; linarith only [mul_pos hN₀ ht]) (by norm_num))
          (Real.rpow_nonneg (by dsimp [s]; positivity) _) (U θ).transverse_pos.le
      _ = S * D := by rw [Real.mul_rpow hN₀.le ht.le]; ring
  have hrS : S ≤ r := le_mul_of_one_le_left hS.le hρ
  have hne (j : Fin k) : Nonempty (Km4TubePath (u j) (v j) f (x j) (A * r)) := by
    have hg : (0 : ℤ) + 2 ≤ l := by simpa only [zero_add] using hl₂
    have hr : |y j - x j| + 2 / D ≤ A * r := by
      rw [abs_sub_comm]
      have hh := add_le_add (hxy j) (hmesh.trans hrS)
      rw [← two_mul] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hS.le.trans hrS))
    have hu : u j = vtx 0 (round (D * x j + (θ : ℝ) * (0 : ℤ))) := by
      change vtx (round (N * 0)) _ = _
      rw [mul_zero, ← Int.cast_zero (R := ℝ), round_intCast]
    rw [hu]
    exact km4_tube_staircase n θ (U θ) 0 l (x j) (y j) (A * r) hg hr
  obtain ⟨m, z, W, V, hW, hind, hV, hencode⟩ :=
    km4_tube_encode_rewards F P _hP n g θ (U θ) u v x (A * r) hne
  refine ⟨hgap, m, z, W, V, hW, hind, hV, ae_of_all _ (fun w j => ?_), ?_⟩
  · dsimp only
    rw [hencode]
    exact km4_tube_reward_le_strip n g θ (U θ) w (u j) (v j) (x j) (A * r) (hgap j) (hne j)
  intro a p _hp
  let a₀ := a - (ρ + 1) * S
  let J := 2 * ρ + 4
  let tail := C * Real.exp (-(c * K))
  obtain ⟨E, hEP, hgood⟩ := km4_tube_cover_events n g θ (U θ) P c C τ
    ((K : ℝ) ^ ((1 : ℝ) / 3)) a₀ tail J hτ (fun a side => by
      simpa only [km4TubeBadWindow, km4TubeLine, km4TubeWalkReward, zero_add] using
        hlin n θ τ a 0 hτ K hK₁ hsNK side)
  obtain ⟨B, hBP, hlow⟩ := hwindow n θ t ρ a ht hρ hsN₂ hsL
  have hmesh' : (1 / 2 : ℝ) / D ≤ S :=
    (div_le_div_of_nonneg_right (by norm_num) hD.le).trans hmesh
  have hround (j : Fin k) : |f (u j) - x j| ≤ S ∧ |f (v j) - y j| ≤ S :=
    ⟨(km4_rounded_coordinates n θ (U θ) (x j) 0).1.trans hmesh',
      (km4_rounded_coordinates n θ (U θ) (y j) t).1.trans hmesh'⟩
  have htime (j : Fin k) : (latticeCoordinates n θ (U θ) (u j)).2 ∈ Icc 0 τ ∧
      (latticeCoordinates n θ (U θ) (v j)).2 ∈ Icc 0 τ := by
    change (↑(u j).1 : ℝ) / N ∈ Icc 0 τ ∧ (↑(v j).1 : ℝ) / N ∈ Icc 0 τ
    rw [huc, hvc, Int.cast_zero, zero_div]
    refine ⟨⟨le_rfl, hτ.le⟩, ⟨div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ l by omega)) hN₀.le,
      (div_le_iff₀ hN₀).mpr ?_⟩⟩
    change _ ≤ (2 * t) * N
    change 2 ≤ N * t / 2 at hsN₂
    nlinarith only [hl.1, hsN₂]
  have hends (j : Fin k) (hx : x j ∈ Icc a (a + S)) :
      f (u j) ∈ Icc a₀ (a₀ + J * S') ∧ f (v j) ∈ Icc a₀ (a₀ + J * S') := by
    exact km4_tube_cover_endpoints hS.le hSS' hρ hx (hxy j) (hround j).1 (hround j).2
  refine (measure_mono_ae (t := B ∪ E) ?_).trans ((measure_union_le B E).trans ?_)
  · filter_upwards [hlow] with w hw
    rintro ⟨j, hx, hlt⟩
    by_contra! hmem
    have hwB : w ∉ B := fun h => hmem (Or.inl h)
    have hwE : w ∉ E := fun h => hmem (Or.inr h)
    have hlower := hw hwB (x j) hx (y j) (hxy j) (hgap j)
    have hbnd : -((M + 1) * ρ ^ 2 * H) < stripReward n g θ (U θ) w (u j) (v j) (hgap j) := by
      refine lt_of_lt_of_le ?_ hlower
      nlinarith only [mul_pos (sq_pos_of_pos hρ₀) hH]
    have heq := km4_tube_reward_eq_of_escape_bound n g θ (U θ) w (u j) (v j) (x j)
      (A * r) _ (hgap j) (hne j) hbnd (fun q hq he =>
        km4_tube_escape n g θ (U θ) w t ρ c C (M + 1) A (x j) ht hρ hc hC (by positivity)
          hA (u j) (v j) q hq (by have := hgap j; omega) (hround j).1 (htime j).1 (htime j).2 he
          (fun v q => hgood w hwE (u j) v q true (hends j hx).1 (htime j).1)
          (fun u q => hgood w hwE u (v j) q false (hends j hx).2 (htime j).2))
    exact (not_lt_of_ge ((hencode w j).trans heq).ge) hlt
  · refine (add_le_add hBP hEP).trans ?_
    have hwalk := km4_tube_cover_power hc hC hρ hK (B := Bc p) (p := p)
      (by simpa only [Real.rpow_ofNat] using hpc p ρ hρ)
    have hwin := mul_le_mul_of_nonneg_left (hpw p ρ hρ) hC₀.le
    rw [← ENNReal.ofReal_add (by positivity) (by dsimp [tail]; positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [Cp]; linarith only [hwalk, hwin])

end FPPFluctuations.Landscape.Lattice
