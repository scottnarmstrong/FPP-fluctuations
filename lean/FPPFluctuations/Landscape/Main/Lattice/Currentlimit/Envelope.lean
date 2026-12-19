module

public import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Functional
public import FPPFluctuations.Landscape.Main.Lattice.Currentline.Lines
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import CurvatureVariance.Infra.FPP.Translation
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Identity
import FPPFluctuations.Landscape.Main.Lattice.Currentlimit.Moments
import FPPFluctuations.Landscape.Main.Lattice.Growth.StripEnvelope
import FPPFluctuations.Landscape.Main.Lattice.Growth.LimitEnvelope
import FPPFluctuations.Landscape.Main.Lattice.Interp.Moments
import FPPFluctuations.Landscape.Main.Lattice.Nodal.Values
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The bounds that remove the truncation (landscape.tex, lines 1052–1058). Almost surely the
one-cut objective lies above `|y| - W`, by the linear strip loss and the sublinear envelope of the
flat factor, and its value at the anchor node is at most `V`, by testing `k = j₀`. The sum
`V + W` has a second moment bounded uniformly in `n`, the slope, the cut, the continuation and
bounded starts. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP (translate)
open scoped ENNReal NNReal Topology

private theorem envelope_two_rpow (s : ℝ) (hs : 0 ≤ s) :
    (2 * s) ^ ((3 : ℝ) / 4) ≤ 2 * s ^ ((3 : ℝ) / 4) := by
  rw [Real.mul_rpow (by norm_num) hs]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs _)
  calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

/-- Uniform envelopes for the one-cut objective (ls:1052–1058). -/
theorem km4_current_envelope (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (g : SmoothSlopeCost) (ζ : ProbeExponent)
    (σ : Slope → ℝ) (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (hg : IsTimeConstant P g.1)
    (t d R : ℝ) (ht : 0 < t) (hR : 1 ≤ R) :
    let U := fun θ : Slope => latticeUnits g σ θ (hσ.2.1 θ) (hg₂ θ)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ+ in atTop, ∀ (θ : Slope) (r N : ℕ+) (hr : 2 ≤ (r : ℕ))
      (j₀ i : ℤ),
      let a := (U θ).transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
      let b := (U θ).height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
      let q := slopeTilt g θ - d * b / a
      let o := ((j₀ : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)) / a
      let X := fun w : Config 1 => km4FlatFactor N q j₀
        ⟨a, mul_pos (U θ).transverse_pos (by positivity)⟩
        ⟨b, mul_pos (U θ).height_pos (by positivity)⟩
        (fun i j => stripCost 0 (N : ℕ) (translate (vtx (r : ℕ) 0) w) i j)
      (∃ v : ℝ, |v| ≤ 5 / 4 ∧ q = deriv (slopeCost g.1) v) →
      t / 2 ≤ ((r : ℕ) : ℝ) / (n : ℕ) → ((r : ℕ) : ℝ) / (n : ℕ) ≤ 2 * t →
      |(j₀ : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)| ≤ 1 / 2 → |(i : ℝ) / a| ≤ R →
      ∃ W V : Config 1 → ℝ, Measurable W ∧ Measurable V ∧ (∀ w, 0 ≤ W w) ∧ (∀ w, 0 ≤ V w) ∧
        (∫⁻ w, ENNReal.ofReal ((V w + W w) ^ 2) ∂P) ≤ ENNReal.ofReal C ∧
        ∀ᵐ w ∂P, (∀ y, |y| - W w ≤
            clObjective d (km4StripLine n g θ (U θ) r hr i w) (X w) o ((i : ℝ) / a) y) ∧
          clObjective d (km4StripLine n g θ (U θ) r hr i w) (X w) o ((i : ℝ) / a) o ≤ V w := by
  intro U
  obtain ⟨cU, CU, hcU, hCU, hUb⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  obtain ⟨C₁, hC₁, hloss⟩ :=
    km4_linear_strip_loss F P g ζ σ hσ hg₂ hU hP hg t d ht 2 (by norm_num)
  obtain ⟨C₂, hC₂, hflat⟩ := km4_flat_envelope_translate F P hU hP g hg ζ σ hσ hg₂
  obtain ⟨Aexp, -, hfm⟩ := km4_field_moment_bound F P g ζ σ hσ hg₂ hU hP hg
  obtain ⟨C₃, hC₃, hfm⟩ := hfm (2 * t) (t / 2) (half_pos ht) (by linarith) 2 (by norm_num)
  let A := 2 + 2 * CU * R / t
  have hA : 0 ≤ A := by positivity
  obtain ⟨M, hM, hexc⟩ := km4_strip_excess_moment F P hU hP g hg A hA
  let c' := |d| * (1 / 2 + R) + 2 * R + 2
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = c' ^ 2 + M + (C₃ * (1 + R) ^ 2) ^ 2 + C₁ + 256 * C₂ :=
    ⟨_, rfl⟩
  have hS : 0 < S := by rw [hSdef]; positivity
  have hS1 : c' ^ 2 ≤ S := by
    rw [hSdef]; linarith only [hM, hC₁, hC₂, sq_nonneg (C₃ * (1 + R) ^ 2)]
  have hS2 : M ≤ S := by
    rw [hSdef]; linarith only [sq_nonneg c', hC₁, hC₂, sq_nonneg (C₃ * (1 + R) ^ 2)]
  have hS3 : (C₃ * (1 + R) ^ 2) ^ 2 ≤ S := by
    rw [hSdef]; linarith only [sq_nonneg c', hM, hC₁, hC₂]
  have hS4 : C₁ ≤ S := by
    rw [hSdef]; linarith only [sq_nonneg c', hM, hC₂, sq_nonneg (C₃ * (1 + R) ^ 2)]
  have hS5 : 256 * C₂ ≤ S := by
    rw [hSdef]; linarith only [sq_nonneg c', hM, hC₁, sq_nonneg (C₃ * (1 + R) ^ 2)]
  refine ⟨46 * S, by positivity, ?_⟩
  have hnat : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hbig (e : ℝ) (he : 0 < e) : ∀ᶠ n : ℕ+ in atTop, 1 ≤ cU * ((n : ℕ) : ℝ) ^ e :=
    (((tendsto_rpow_atTop he).comp hnat).const_mul_atTop hcU).eventually_ge_atTop 1
  filter_upwards [hloss, hfm R hR, hbig (2 / 3) (by norm_num), hbig (1 / 3) (by norm_num)]
    with n hn1 hn2 hn3 hn4
  intro θ r N hr j₀ i a b q o X hq hr1 hr2 hj₀ hi
  have hN : (0 : ℝ) < ((n : ℕ) : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.2
  have ha1 : 1 ≤ a :=
    hn3.trans (mul_le_mul_of_nonneg_right (hUb θ).1 (Real.rpow_nonneg hN.le _))
  have hb1 : 1 ≤ b :=
    hn4.trans (mul_le_mul_of_nonneg_right (hUb θ).2.2.1 (Real.rpow_nonneg hN.le _))
  have ha0 : 0 < a := one_pos.trans_le ha1
  have hb0 : 0 < b := one_pos.trans_le hb1
  have hr0 : (0 : ℝ) < ((r : ℕ) : ℝ) := by positivity
  have hrn : ((r : ℕ) : ℝ) ≤ 2 * t * ((n : ℕ) : ℝ) := (div_le_iff₀ hN).mp hr2
  have hnr : ((n : ℕ) : ℝ) ≤ 2 * ((r : ℕ) : ℝ) / t := by
    rw [le_div_iff₀ ht]
    have := (le_div_iff₀ hN).mp hr1
    linarith
  let x' := (i : ℝ) / a
  have ho : |o| ≤ 1 / 2 := by
    change |((j₀ : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)) / a| ≤ 1 / 2
    rw [abs_div, abs_of_pos ha0, div_le_iff₀ ha0]
    nlinarith
  have hθ : |(θ : ℝ)| ≤ 1 := abs_le.mpr θ.2
  -- the linear strip loss from the start
  have hgap0 : (vtx 0 i).1 + 2 ≤ ((r : ℕ) : ℤ) := by
    change (0 : ℤ) + 2 ≤ ((r : ℕ) : ℤ)
    exact_mod_cast hr
  obtain ⟨Z, hZm, hZ0, hZp, hZb⟩ := hn1 θ (vtx 0 i) ((r : ℕ) : ℤ) hgap0 (by
    change ((((r : ℕ) : ℤ) - 0 : ℤ) : ℝ) ≤ 2 * t * ((n : ℕ) : ℝ)
    simpa only [sub_zero, Int.cast_natCast] using hrn)
  -- the flat envelope of the continuation
  obtain ⟨v, hv, hqv⟩ := hq
  obtain ⟨Z', hZ'm, hZ'0, hZ'p, hZ'b⟩ := hflat n N θ v hv q hqv j₀ (r : ℕ)
  -- the anchor test
  have hlt : (vtx 0 i).1 < (vtx ((r : ℕ) : ℤ) j₀).1 := by
    change (0 : ℤ) < ((r : ℕ) : ℤ)
    exact_mod_cast (r : ℕ+).2
  have hmem : latticePairPoint n θ (U θ) (vtx 0 i) (vtx ((r : ℕ) : ℤ) j₀) hlt ∈
      latticeBox R (2 * t) (t / 2) := by
    have hx' : |((i : ℝ) - (θ : ℝ) * ((0 : ℤ) : ℝ)) / a| ≤ R := by simpa using hi
    have ho' : |((j₀ : ℝ) - (θ : ℝ) * (((r : ℕ) : ℤ) : ℝ)) / a| ≤ R := by
      simpa only [Int.cast_natCast] using ho.trans (by linarith)
    refine ⟨hx', ho', ?_, ?_, ?_⟩
    · change |(((0 : ℤ) : ℝ)) / ((n : ℕ) : ℝ)| ≤ 2 * t
      simp only [Int.cast_zero, zero_div, abs_zero]
      positivity
    · change |((((r : ℕ) : ℤ) : ℝ)) / ((n : ℕ) : ℝ)| ≤ 2 * t
      rw [Int.cast_natCast, abs_of_pos (div_pos hr0 hN)]
      exact hr2
    · change t / 2 ≤ ((((r : ℕ) : ℤ) : ℝ)) / ((n : ℕ) : ℝ) - ((0 : ℤ) : ℝ) / ((n : ℕ) : ℝ)
      simpa only [Int.cast_natCast, Int.cast_zero, zero_div, sub_zero] using hr1
  have hLr := (hn2 θ ⟨_, hmem⟩ ⟨_, hmem⟩).1
  have hslope : |(((vtx ((r : ℕ) : ℤ) j₀).2 0 - (vtx 0 i).2 0 : ℤ) : ℝ)| ≤
      A * ((vtx ((r : ℕ) : ℤ) j₀).1 - (vtx 0 i).1 : ℤ) := by
    change |((j₀ - i : ℤ) : ℝ)| ≤ A * ((((r : ℕ) : ℤ) - 0 : ℤ) : ℝ)
    push_cast
    have hiabs : |(i : ℝ)| ≤ R * a := by
      have := hi
      rwa [abs_div, abs_of_pos ha0, div_le_iff₀ ha0] at this
    have haC : a ≤ CU * ((n : ℕ) : ℝ) := by
      calc a ≤ CU * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (hUb θ).2.1 (Real.rpow_nonneg hN.le _)
        _ ≤ CU * ((n : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hCU.le
            calc ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ ((n : ℕ) : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
              _ = _ := Real.rpow_one _
    have hθr : |(θ : ℝ) * ((r : ℕ) : ℝ)| ≤ ((r : ℕ) : ℝ) := by
      rw [abs_mul, abs_of_pos hr0]
      exact mul_le_of_le_one_left hr0.le hθ
    have hr1' : (1 : ℝ) ≤ ((r : ℕ) : ℝ) := by exact_mod_cast (r : ℕ+).2
    have hRa : R * a ≤ 2 * CU * R / t * ((r : ℕ) : ℝ) := by
      calc R * a ≤ R * (CU * ((n : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left haC (by linarith)
        _ ≤ R * (CU * (2 * ((r : ℕ) : ℝ) / t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnr hCU.le) (by linarith)
        _ = 2 * CU * R / t * ((r : ℕ) : ℝ) := by ring
    have htri : |(j₀ : ℝ) - i| ≤
        |(j₀ : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)| + |(θ : ℝ) * ((r : ℕ) : ℝ)| + |(i : ℝ)| := by
      have h1 := abs_sub_le (j₀ : ℝ) ((θ : ℝ) * ((r : ℕ) : ℝ)) (i : ℝ)
      have h2 := abs_sub ((θ : ℝ) * ((r : ℕ) : ℝ)) (i : ℝ)
      linarith
    dsimp only [A]
    nlinarith
  obtain ⟨hYm, hYle, hYp⟩ := hexc (vtx 0 i) (vtx ((r : ℕ) : ℤ) j₀) hgap0 hslope
  -- the envelopes
  let Ys := fun w => (stripTime (vtx 0 i).1 (vtx ((r : ℕ) : ℤ) j₀).1 w (vtx 0 i)
    (vtx ((r : ℕ) : ℤ) j₀)).toReal - (passageTime w (vtx 0 i) (vtx ((r : ℕ) : ℤ) j₀) : ℝ)
  let Lr := fun w => latticeReward n g θ (U θ) w (vtx 0 i) (vtx ((r : ℕ) : ℤ) j₀)
  have hLrm : Measurable Lr :=
    (measurable_const.sub (CurvatureVariance.Infra.FPP.measurable_passageTime_real _ _)).div_const _
  let W := fun w => 2 * R + 2 + Z w + (2 * Z' w) ^ 4
  let V := fun w => |d| * (1 / 2 + R) + Ys w / b + |Lr w|
  have hYs0 (w : Config 1) : 0 ≤ Ys w := sub_nonneg.mpr (hYle w)
  have hW0 (w : Config 1) : 0 ≤ W w := by
    have h1 := hZ0 w
    have h2 := pow_nonneg (mul_nonneg zero_le_two (hZ'0 w)) 4
    dsimp only [W]
    linarith
  have hV0 (w : Config 1) : 0 ≤ V w := by
    have h1 := div_nonneg (hYs0 w) hb0.le
    have h2 := abs_nonneg (Lr w)
    have h3 := mul_nonneg (abs_nonneg d) (show (0 : ℝ) ≤ 1 / 2 + R by linarith)
    dsimp only [V]
    linarith
  have hLra : Measurable fun w => |Lr w| := continuous_abs.measurable.comp hLrm
  refine ⟨W, V, ?_, ?_, hW0, hV0, ?_, ?_⟩
  · exact ((measurable_const.add hZm).add ((hZ'm.const_mul 2).pow_const 4))
  · exact (measurable_const.add (hYm.div_const _)).add hLra
  · -- second moment
    have hsplit (w : Config 1) : V w + W w =
        (((c' + Ys w / b) + |Lr w|) + Z w) + (2 * Z' w) ^ 4 := by
      dsimp only [V, W, c']
      ring
    simp only [hsplit]
    have hm1 : Measurable fun w => c' + Ys w / b := measurable_const.add (hYm.div_const _)
    have hm2 : Measurable fun w => (c' + Ys w / b) + |Lr w| := hm1.add hLra
    have hm3 : Measurable fun w => ((c' + Ys w / b) + |Lr w|) + Z w := hm2.add hZm
    have e1 : (∫⁻ w, ENNReal.ofReal (c' ^ 2) ∂P) ≤ ENNReal.ofReal S := by
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_le_ofReal hS1
    have e2 : (∫⁻ w, ENNReal.ofReal ((Ys w / b) ^ 2) ∂P) ≤ ENNReal.ofReal S := by
      refine (lintegral_mono fun w => ENNReal.ofReal_le_ofReal ?_).trans
        (hYp.trans (ENNReal.ofReal_le_ofReal hS2))
      · exact pow_le_pow_left₀ (div_nonneg (hYs0 w) hb0.le)
          (div_le_self (hYs0 w) hb1) 2
    have hfp (w : Config 1) : latticeField n g θ (U θ) w
        (latticePairPoint n θ (U θ) (vtx 0 i) (vtx ((r : ℕ) : ℤ) j₀) hlt) = Lr w :=
      km4_field_at_lattice_pair n g θ (U θ) w _ _ hlt
    have e3 : (∫⁻ w, ENNReal.ofReal (|Lr w| ^ 2) ∂P) ≤ ENNReal.ofReal S := by
      have h : (∫⁻ w, ENNReal.ofReal (|Lr w| ^ 2) ∂P) ≤
          ENNReal.ofReal ((C₃ * (1 + R) ^ 2) ^ (2 : ℝ)) := by
        refine le_of_eq_of_le (lintegral_congr fun w => ?_) hLr
        rw [← hfp w, Real.rpow_two]
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.rpow_two]
      exact hS3
    have hZp' : (∫⁻ w, ENNReal.ofReal (Z w ^ 2) ∂P) ≤ ENNReal.ofReal C₁ := by
      simpa only [Real.rpow_two] using hZp
    have e4 : (∫⁻ w, ENNReal.ofReal (Z w ^ 2) ∂P) ≤ ENNReal.ofReal S :=
      hZp'.trans (ENNReal.ofReal_le_ofReal hS4)
    have e5 : (∫⁻ w, ENNReal.ofReal (((2 * Z' w) ^ 4) ^ 2) ∂P) ≤ ENNReal.ofReal S := by
      calc (∫⁻ w, ENNReal.ofReal (((2 * Z' w) ^ 4) ^ 2) ∂P) =
            ∫⁻ w, 256 * ENNReal.ofReal (Z' w ^ (8 : ℝ)) ∂P := by
            refine lintegral_congr fun w => ?_
            rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              ← ENNReal.ofReal_ofNat 256, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            ring
        _ = 256 * ∫⁻ w, ENNReal.ofReal (Z' w ^ (8 : ℝ)) ∂P := lintegral_const_mul' _ _ (by simp)
        _ ≤ 256 * ENNReal.ofReal C₂ := by gcongr
        _ = ENNReal.ofReal (256 * C₂) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hS5
    set I1 := ∫⁻ w, ENNReal.ofReal (c' ^ 2) ∂P
    set I2 := ∫⁻ w, ENNReal.ofReal ((Ys w / b) ^ 2) ∂P
    set I3 := ∫⁻ w, ENNReal.ofReal (|Lr w| ^ 2) ∂P
    set I4 := ∫⁻ w, ENNReal.ofReal (Z w ^ 2) ∂P
    set I5 := ∫⁻ w, ENNReal.ofReal (((2 * Z' w) ^ 4) ^ 2) ∂P
    set T := ENNReal.ofReal S
    have s1 : (∫⁻ w, ENNReal.ofReal ((c' + Ys w / b) ^ 2) ∂P) ≤ 2 * I1 + 2 * I2 :=
      km4_lintegral_sq_add_le P measurable_const
    have s2 : (∫⁻ w, ENNReal.ofReal (((c' + Ys w / b) + |Lr w|) ^ 2) ∂P) ≤
        2 * (2 * I1 + 2 * I2) + 2 * I3 :=
      (km4_lintegral_sq_add_le P hm1).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left s1 (zero_le)) _)
    have s3 : (∫⁻ w, ENNReal.ofReal ((((c' + Ys w / b) + |Lr w|) + Z w) ^ 2) ∂P) ≤
        2 * (2 * (2 * I1 + 2 * I2) + 2 * I3) + 2 * I4 :=
      (km4_lintegral_sq_add_le P hm2).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left s2 (zero_le)) _)
    have s4 := (km4_lintegral_sq_add_le P hm3 (g := fun w => (2 * Z' w) ^ 4)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left s3 (zero_le)) (2 * I5))
    refine s4.trans ?_
    calc 2 * (2 * (2 * (2 * I1 + 2 * I2) + 2 * I3) + 2 * I4) + 2 * I5 ≤
        2 * (2 * (2 * (2 * T + 2 * T) + 2 * T) + 2 * T) + 2 * T := by
          gcongr
      _ = ENNReal.ofReal (46 * S) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring
  · -- the almost sure envelopes
    filter_upwards [hZb, hZ'b] with w hZw hZ'w
    obtain ⟨h₀, hZ'w⟩ := hZ'w
    have hO := km4_clObjective_eq_linInterp n g θ (U θ) r hr i N q j₀
      ⟨b, mul_pos (U θ).height_pos (by positivity)⟩ d w h₀
    simp only at hO
    set F₀ := flatProfilePath N q ⟨_, h₀⟩ with hF₀
    let node := fun k : ℤ => (F₀ k - F₀ j₀) / b +
      d * (((k : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)) / a - (i : ℝ) / a) -
      stripReward n g θ (U θ) w (vtx 0 i) (vtx ((r : ℕ) : ℤ) k) (km4_stripLine_gap r hr i k)
    let W₀ := 2 * |x'| + 1 + Z w + (2 * Z' w) ^ 4
    have hnode (k : ℤ) : |((k : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)) / a| - W₀ ≤ node k := by
      have hflatk := hZ'w (((k : ℝ) - j₀) / a)
      have hval : km4FlatFactor N q j₀ ⟨a, ha0⟩ ⟨b, hb0⟩
          (fun i j => stripCost 0 (N : ℕ) (translate (vtx (r : ℕ) 0) w) i j)
          (((k : ℝ) - j₀) / a) = (F₀ k - F₀ j₀) / b := by
        rw [show (fun i j => stripCost 0 (N : ℕ) (translate (vtx (r : ℕ) 0) w) i j) =
          (fun i j => stripCost 0 (N : ℕ) (⟨_, h₀⟩ : flatProfileLocus N q).1 i j) from rfl,
          km4_flatFactor_eq]
        simp only [anchoredFlatPath, ContinuousMap.coe_mk]
        rw [show (j₀ : ℝ) + a * (((k : ℝ) - j₀) / a) = k by field_simp; ring]
      change |km4FlatFactor N q j₀ ⟨a, ha0⟩ ⟨b, hb0⟩ _ (((k : ℝ) - j₀) / a)| ≤ _ at hflatk
      rw [hval] at hflatk
      set yk := ((k : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)) / a
      have hshift : |((k : ℝ) - j₀) / a| ≤ |yk| + 1 / 2 := by
        have he : ((k : ℝ) - j₀) / a = yk - o := by
          dsimp only [yk, o]
          field_simp
          ring
        rw [he]
        linarith [abs_sub yk o]
      have hX : |(F₀ k - F₀ j₀) / b| ≤ (2 * Z' w) * (1 + |yk|) ^ ((3 : ℝ) / 4) := by
        refine hflatk.trans ?_
        have h1 : (1 + |((k : ℝ) - j₀) / a|) ^ ((3 : ℝ) / 4) ≤
            (2 * (1 + |yk|)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg yk]) (by norm_num)
        have h2 := envelope_two_rpow (1 + |yk|) (by positivity)
        calc Z' w * (1 + |((k : ℝ) - j₀) / a|) ^ ((3 : ℝ) / 4) ≤
              Z' w * (2 * (1 + |yk|) ^ ((3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (hZ'0 w)
          _ = _ := by ring
      have hK := hZw k (km4_stripLine_gap r hr i k)
      have hcoord : |(latticeCoordinates n θ (U θ) (vtx 0 i)).1 -
          (latticeCoordinates n θ (U θ) (vtx ((r : ℕ) : ℤ) k)).1| = |x' - yk| := by
        change |((i : ℝ) - (θ : ℝ) * ((0 : ℤ) : ℝ)) / a -
          ((k : ℝ) - (θ : ℝ) * ((((r : ℕ) : ℤ)) : ℝ)) / a| = _
        simp only [Int.cast_zero, mul_zero, sub_zero, Int.cast_natCast]
        rfl
      rw [hcoord] at hK
      have := km4_lattice_objective_lower (mul_nonneg zero_le_two (hZ'0 w)) hX hK
      exact this
    refine ⟨fun y => ?_, ?_⟩
    · rw [hO y]
      have hcell := km4_min_le_linInterp node (a * y + (θ : ℝ) * ((r : ℕ) : ℝ))
      set u := a * y + (θ : ℝ) * ((r : ℕ) : ℝ) with hu
      have hnear (k : ℤ) (hk : |(k : ℝ) - u| ≤ 1) :
          |y| - 1 ≤ |((k : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)) / a| := by
        have he : ((k : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)) / a = y + ((k : ℝ) - u) / a := by
          rw [hu]
          field_simp
          ring
        have hsmall : |((k : ℝ) - u) / a| ≤ 1 := by
          rw [abs_div, abs_of_pos ha0, div_le_one ha0]
          linarith
        rw [he]
        have := abs_add_le (y + ((k : ℝ) - u) / a) (-(((k : ℝ) - u) / a))
        rw [add_neg_cancel_right, abs_neg] at this
        linarith
      have hW : W₀ + 1 ≤ W w := by
        dsimp only [W₀, W, x']
        linarith [hi]
      have hk1 : |((⌊u⌋ : ℤ) : ℝ) - u| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u]
      have hk2 : |((⌊u⌋ + 1 : ℤ) : ℝ) - u| ≤ 1 := by
        rw [abs_le]
        push_cast
        constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u]
      have h1 := (hnear _ hk1).trans' le_rfl
      have h2 := hnear _ hk2
      have hn1 := hnode ⌊u⌋
      have hn2 := hnode (⌊u⌋ + 1)
      refine le_trans ?_ hcell
      refine le_min ?_ ?_ <;> linarith
    · rw [hO o]
      have hj : a * o + (θ : ℝ) * ((r : ℕ) : ℝ) = (j₀ : ℝ) := by
        dsimp only [o]
        field_simp
        ring
      rw [hj, linInterp_intCast]
      have hsr : -stripReward n g θ (U θ) w (vtx 0 i) (vtx ((r : ℕ) : ℤ) j₀)
          (km4_stripLine_gap r hr i j₀) = Ys w / b - Lr w := by
        dsimp only [Ys, Lr, stripReward, latticeReward, b]
        field_simp
        ring
      have hlin : d * (((j₀ : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)) / a - (i : ℝ) / a) ≤
          |d| * (1 / 2 + R) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg d)
        refine (abs_sub _ _).trans ?_
        exact add_le_add ho hi
      change (F₀ j₀ - F₀ j₀) / b + d * (((j₀ : ℝ) - (θ : ℝ) * ((r : ℕ) : ℝ)) / a - (i : ℝ) / a) -
        stripReward n g θ (U θ) w (vtx 0 i) (vtx ((r : ℕ) : ℤ) j₀) (km4_stripLine_gap r hr i j₀) ≤
        |d| * (1 / 2 + R) + Ys w / b + |Lr w|
      rw [sub_self, zero_div, zero_add]
      linarith only [neg_abs_le (Lr w), hsr, hlin]

end FPPFluctuations.Landscape.Lattice
