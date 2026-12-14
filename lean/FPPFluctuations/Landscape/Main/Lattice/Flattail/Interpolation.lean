module

public import FPPFluctuations.Landscape.Main.Lattice.Profile.Domain
public import Mathlib.MeasureTheory.Measure.Comap
import FPPFluctuations.Landscape.Main.Lattice.Flattail.Nodes
import FPPFluctuations.Curvature.Profile.Root.Finw08
import FPPFluctuations.Curvature.Profile.Rough.Finw08
import FPPFluctuations.Curvature.Brownian.Third.Finw12
import FPPFluctuations.Curvature.Upper.Scales.Reciprocal
import FPPFluctuations.Lattice.ScScale.Testing
import FPPFluctuations.Lattice.Symm
import Mathlib.Tactic.Ring

/-! Stretched exponential tails for the real attained profiles of ls:816–819. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

/-- The upper one-third scale bound extends from the unit chart by reciprocity. -/
private theorem flattail_scaleR_upper
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ v : ℝ, |v| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
      scaleR μ s v ≤ K * s ^ ((1 : ℝ) / 3) := by
  obtain ⟨_, D, _, hD, hthird⟩ := scaleR_oneThird_of_useful F hU P hP μ hμ
  obtain ⟨R, hR, hrec⟩ := envelopeB_reciprocal μ (timeConstant_swap F P hP μ hμ)
    (timeConstant_refl F P hP μ hμ) (ρ := 1) zero_lt_one (5 / 4)
  let K := max 1 (R * D)
  refine ⟨K, le_max_left _ _, fun v hv s hs => ?_⟩
  have hpow : 0 ≤ s ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (zero_le_one.trans hs) _
  by_cases hv₁ : |v| ≤ 1
  · have hDK : D ≤ K := (le_mul_of_one_le_left hD.le hR).trans (le_max_right _ _)
    exact (hthird v hv₁ s hs).2.trans (mul_le_mul_of_nonneg_right hDK hpow)
  · have hv' : 1 ≤ |v| := (lt_of_not_ge hv₁).le
    have hu : |1 / v| ≤ 1 := by
      rw [one_div, abs_inv]
      exact inv_le_one_of_one_le₀ hv'
    calc
      scaleR μ s v ≤ R * scaleR μ s (1 / v) := by
        simpa only [scaleRA_one] using
          (hrec v ((by norm_num : 1 / (5 / 4 : ℝ) ≤ 1).trans hv') hv 1 s zero_lt_one hs).1
      _ ≤ R * (D * s ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left (hthird _ hu s hs).2 (zero_le_one.trans hR)
      _ = (R * D) * s ^ ((1 : ℝ) / 3) := (mul_assoc _ _ _).symm
      _ ≤ K * s ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right (le_max_right _ _) hpow

private theorem flattail_bound_mono {a A b c C β z : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hc : c ≤ a) (hC : A ≤ C) (hβ : β ≤ b) (hz : 1 ≤ z) :
    ENNReal.ofReal (A * Real.exp (-(a * z ^ b))) ≤
      ENNReal.ofReal (C * Real.exp (-(c * z ^ β))) := by
  apply ENNReal.ofReal_le_ofReal
  have hpow := Real.rpow_le_rpow_of_exponent_le hz hβ
  have hprod : c * z ^ β ≤ a * z ^ b :=
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (zero_le_one.trans hz) _)).trans
      (mul_le_mul_of_nonneg_left hpow ha)
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hprod)) hA).trans
    (mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _))

private theorem flattail_interp_eq (μ : PtNorm 1) (v q : ℝ) (N : ℕ+)
    (w : flatProfileLocus N q) (x : ℝ) :
    flatProfilePath N q w x =
      linInterp (fun i => (regFlat μ v q 0 (N : ℕ) i w.1).toReal) x +
        (N : ℕ) * (slopeCost μ v - q * v) := by
  change linInterp (fun i => tiltedStripProfile N q i ⟨w.1, w.2 i⟩) x = _
  simp only [linInterp, km4_flattail_node_eq μ v q N w, add_sub_add_right_eq_sub]
  ring

private theorem flattail_measurable_interp (μ : PtNorm 1) (v q : ℝ) (N : ℕ+) (x : ℝ) :
    Measurable (fun w : Config 1 =>
      linInterp (fun i => (regFlat μ v q 0 (N : ℕ) i w).toReal) x) := by
  have hm (i : ℤ) := (regFlat_measurable μ v q 0 (N : ℕ) i).ereal_toReal
  unfold linInterp
  exact (hm _).add (measurable_const.mul ((hm _).sub (hm _)))

/-- The central value and interpolated increment tails in ls:816–819. -/
theorem km4_flat_profile_tails
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) :
    ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧
      ∀ (v : ℝ), |v| ≤ 5 / 4 → ∀ (N : ℕ+) (z : ℝ), 1 ≤ z →
        let q := deriv (slopeCost g.1) v
        let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
        let f := flatProfilePath N q
        (∀ i : ℤ, Q {w | z * ((N : ℕ) : ℝ) ^ ((1 : ℝ) / 3) <
          |f w i - (N : ℕ) * dualSlopeCost g.1 q|}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * z ^ β)))) ∧
        ∀ x y : ℝ, x ≠ y → Q {w | z * Real.sqrt |x - y| < |f w x - f w y|}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * z ^ β))) := by
  obtain ⟨a, A, b, ha, hA, hb, hflat⟩ := profile_flat_of_useful F _hU P _hP g.1 _hg
  obtain ⟨d, D, e, hd, hD, he, hinc⟩ := profile_root_increment_of_useful F _hU P _hP g.1 _hg
  obtain ⟨K, hK, hscale⟩ := flattail_scaleR_upper F P _hU _hP g.1 _hg
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let a' := a / K ^ b
  have ha' : 0 < a' := div_pos ha (Real.rpow_pos_of_pos hK₀ _)
  let c := min a' d
  let β := min b e
  let C := max (max A D) (Real.exp (c * K ^ β))
  have hc : 0 < c := lt_min ha' hd
  have hβ : 0 < β := lt_min hb he
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hDC : D ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨c, C, β, hc, hA.trans_le hAC, hβ, ?_⟩
  intro v hv N z hz
  let q := deriv (slopeCost g.1) v
  let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
  have hN : 1 ≤ (N : ℕ) := N.pos
  have hNℝ : 1 ≤ ((N : ℕ) : ℝ) := by exact_mod_cast hN
  obtain ⟨hL, hfull, _, _⟩ := km4_flat_profile_domain F P _hU _hP g _hg v hv N
  have hmap : Q.map Subtype.val = P := by
    rw [map_comap_subtype_coe hL, Measure.restrict_eq_self_of_ae_mem hfull]
  have htransfer {s : Set (Config 1)} (hs : MeasurableSet s) :
      Q (Subtype.val ⁻¹' s) = P s := by
    rw [← Measure.map_apply measurable_subtype_coe hs, hmap]
  have hdual : dualSlopeCost g.1 q = slopeCost g.1 v - q * v :=
    km4_flattail_dual_eq F P _hU _hP g.1 _hg v hv
  have hpath (w : flatProfileLocus N q) (x : ℝ) :
      flatProfilePath N q w x =
        linInterp (fun i => (regFlat g.1 v q 0 (N : ℕ) i w.1).toReal) x +
          (N : ℕ) * dualSlopeCost g.1 q := by
    rw [hdual]
    exact flattail_interp_eq g.1 v q N w x
  refine ⟨?_, ?_⟩
  · intro i
    let r := z * ((N : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    let s : Set (Config 1) := {w | r < |(regFlat g.1 v q 0 (N : ℕ) i w).toReal|}
    have hs : MeasurableSet s :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (regFlat_measurable g.1 v q 0 (N : ℕ) i).ereal_toReal)
    have hset : {w : flatProfileLocus N q | r <
        |flatProfilePath N q w i - (N : ℕ) * dualSlopeCost g.1 q|} = Subtype.val ⁻¹' s := by
      ext w
      change r < |flatProfilePath N q w i - (N : ℕ) * dualSlopeCost g.1 q| ↔
        r < |(regFlat g.1 v q 0 (N : ℕ) i w.1).toReal|
      rw [hpath, linInterp_intCast, add_sub_cancel_right]
    change Q {w | r < |flatProfilePath N q w i - (N : ℕ) * dualSlopeCost g.1 q|} ≤
      ENNReal.ofReal (C * Real.exp (-(c * z ^ β)))
    rw [hset, htransfer hs]
    by_cases hzK : K ≤ z
    · have hB : 1 ≤ z / K := (le_div_iff₀ hK₀).2 (by simpa only [one_mul] using hzK)
      have hr : (z / K) * scaleR g.1 (N : ℕ) v ≤ r := calc
        _ ≤ (z / K) * (K * ((N : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (hscale v hv _ hNℝ) (zero_le_one.trans hB)
        _ = r := by rw [← mul_assoc, div_mul_cancel₀ _ hK₀.ne']
      have ht : a * (z / K) ^ b = a' * z ^ b := by
        rw [Real.div_rpow (zero_le_one.trans hz) hK₀.le]
        unfold a'
        ring
      calc
        P s = P {w | r < |(regFlat g.1 v q 0 (N : ℕ) 0 w).toReal|} :=
          km4_flattail_regFlat_tail_eq F P _hP g.1 v q (N : ℕ) i r
        _ ≤ P {w | (z / K) * scaleR g.1 (N : ℕ) v <
            |(regFlat g.1 v q 0 (N : ℕ) 0 w).toReal|} :=
          measure_mono fun _ hw => hr.trans_lt hw
        _ ≤ ENNReal.ofReal (A * Real.exp (-(a * (z / K) ^ b))) :=
          hflat v hv (N : ℕ) hN (z / K) hB
        _ ≤ ENNReal.ofReal (C * Real.exp (-(c * z ^ β))) := by
          rw [ht]
          exact flattail_bound_mono ha'.le hA.le (min_le_left _ _) hAC (min_le_left _ _) hz
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hpow := Real.rpow_le_rpow (zero_le_one.trans hz) (le_of_not_ge hzK) hβ.le
      calc
        1 = Real.exp (c * z ^ β) * Real.exp (-(c * z ^ β)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ C * Real.exp (-(c * z ^ β)) :=
          mul_le_mul_of_nonneg_right
            ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow hc.le)).trans
              (le_max_right _ _)) (Real.exp_nonneg _)
  · intro x y hxy
    let s : Set (Config 1) := {w | z * Real.sqrt |x - y| <
      |linInterp (fun i => (regFlat g.1 v q 0 (N : ℕ) i w).toReal) x -
        linInterp (fun i => (regFlat g.1 v q 0 (N : ℕ) i w).toReal) y|}
    have hs : MeasurableSet s :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp
        ((flattail_measurable_interp g.1 v q N x).sub (flattail_measurable_interp g.1 v q N y)))
    have hset : {w : flatProfileLocus N q | z * Real.sqrt |x - y| <
        |flatProfilePath N q w x - flatProfilePath N q w y|} = Subtype.val ⁻¹' s := by
      ext w
      exact show z * Real.sqrt |x - y| < |flatProfilePath N q w x - flatProfilePath N q w y| ↔
        w.1 ∈ s by
        simp only [hpath, add_sub_add_right_eq_sub, s, mem_ofPred_eq]
    change Q _ ≤ ENNReal.ofReal (C * Real.exp (-(c * z ^ β)))
    rw [hset, htransfer hs]
    exact (hinc v hv (N : ℕ) hN x y hxy z hz).trans
      (flattail_bound_mono hd.le hD.le (min_le_right _ _) hDC (min_le_right _ _) hz)

end FPPFluctuations.Landscape.Lattice
