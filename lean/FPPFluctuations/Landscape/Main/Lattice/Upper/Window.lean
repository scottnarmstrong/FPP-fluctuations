module

public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Landscape.Main.Lattice.Cover.Walk
public import KPZDirectedLandscape.Frozen.Defs.FieldAt
import FPPFluctuations.Landscape.Main.Lattice.Upper.Exhaustion
import FPPFluctuations.Landscape.Main.Lattice.Upper.FixedScale
import FPPFluctuations.Landscape.Main.Lattice.Cover.Mesh
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The locally uniform parabolic upper tail of subsequential limits, including
the arbitrary initial-time windows in ls:947–952. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem km4_upper_line_quadratic {c A w t : ℝ} (hc : 0 < c) (hA : 0 < A)
    (ht : 0 < t) (hw : 1 ≤ w) (z : R4up) :
    ∃ k : ℕ, ⌈w ^ 3⌉₊ ≤ k ∧ km4UpperLine c A t k z ≤
      t ^ ((1 : ℝ) / 3) * (8 * A * w ^ 2) -
        (c * (c / (4 * A)) / 2) * |z.1.1 - z.1.2.2.1| ^ 2 / t := by
  let T := t ^ ((1 : ℝ) / 3)
  let S := t ^ ((2 : ℝ) / 3)
  let D := |z.1.1 - z.1.2.2.1|
  let d := D / S
  have hD : 0 ≤ D := abs_nonneg _
  have hT : 0 < T := Real.rpow_pos_of_pos ht _
  have hS : 0 < S := Real.rpow_pos_of_pos ht _
  have hS₂ : S ^ 2 = T * t := by
    change (t ^ ((2 : ℝ) / 3)) ^ 2 = T * t
    rw [← km4_cover_third_sq ht.le]
    change (T ^ 2) ^ 2 = T * t
    calc
      _ = T * T ^ 3 := by ring
      _ = _ := congrArg (T * ·) (km4_cover_third_pow ht.le)
  obtain ⟨k, hk, hlin⟩ := km4_upper_choose_scale hA hc hw (div_nonneg hD hS.le)
  refine ⟨k, hk, ?_⟩
  let K := (k : ℝ) ^ ((1 : ℝ) / 3)
  let curv := c * (c / (4 * A)) / 2
  change T * (A * K ^ 2 - c * K * D / S) ≤ T * (8 * A * w ^ 2) - curv * D ^ 2 / t
  change A * K ^ 2 - c * K * d ≤ 8 * A * w ^ 2 - curv * d ^ 2 at hlin
  rw [mul_div_assoc, ← show d = D / S from rfl]
  refine (mul_le_mul_of_nonneg_left hlin hT.le).trans_eq ?_
  rw [mul_sub]
  congr 1
  dsimp only [d]
  rw [div_pow, hS₂]
  field_simp

private theorem km4_upper_dilated_time {t : ℝ} (ht : 0 < t) :
    (8 * t) ^ ((1 : ℝ) / 3) = 2 * t ^ ((1 : ℝ) / 3) := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) ht.le]
  congr 1
  rw [← show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Uniform in the initial time window and in the terminal spatial coordinate. -/
theorem km4_limit_upper_window
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) (_hs : StrictMono subseq)
    (_hl : Tendsto (fun j => let v := θ (subseq j)
      latticeLaw P (subseq j) g v (latticeUnits g σ v (hσ.2.1 v) (hg₂ v))) atTop (𝓝 μ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ a b v : ℝ, 1 ≤ v →
      (μ : Measure Field) {K | ∃ (s r : ℝ) (hsr : s < r), s ∈ Icc b (b + t) ∧ r - s ≤ t ∧
          ∃ x ∈ Icc a (a + t ^ ((2 : ℝ) / 3)), ∃ y : ℝ,
            v * t ^ ((1 : ℝ) / 3) < fieldAt K s r hsr x y + c * |x - y| ^ 2 / t}
        ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ ((3 : ℝ) / 2))) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hfixed⟩ :=
    km4_upper_fixed_scale F P g ζ σ hσ hg₂ θ μ subseq _hU _hP _hg _hs _hl
  let A := 2 * C₀
  let curv := c₀ * (c₀ / (4 * A)) / 2
  let M := max 1 (16 * A)
  let L := M ^ ((3 : ℝ) / 2)
  let c := min (curv / 8) (c₀ / L)
  let G := C₀ / (1 - Real.exp (-c₀))
  let C := max G (Real.exp (c * L))
  have hA : 0 < A := by dsimp [A]; positivity
  have hM : 1 ≤ M := le_max_left _ _
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hL : 0 < L := Real.rpow_pos_of_pos hM₀ _
  have hcurv : 0 < curv := by dsimp [curv]; positivity
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hccurv : c ≤ curv / 8 := min_le_left _ _
  have hcL : c * L ≤ c₀ := (le_div_iff₀ hL).mp (min_le_right _ _)
  have hC : 0 < C := (Real.exp_pos _).trans_le (le_max_right _ _)
  refine ⟨c, C, hc, hC, ?_⟩
  intro t ht a b v hv
  let E : Set Field := {K | ∃ (s r : ℝ) (hsr : s < r), s ∈ Icc b (b + t) ∧ r - s ≤ t ∧
    ∃ x ∈ Icc a (a + t ^ ((2 : ℝ) / 3)), ∃ y : ℝ,
      v * t ^ ((1 : ℝ) / 3) < fieldAt K s r hsr x y + c * |x - y| ^ 2 / t}
  change (μ : Measure Field) E ≤ _
  by_cases hvM : M ≤ v
  · let t' := 8 * t
    let S := t ^ ((2 : ℝ) / 3)
    let a' := a - S
    let b' := b - t
    have ht' : 0 < t' := by dsimp [t']; positivity
    have hS : 0 < S := Real.rpow_pos_of_pos ht _
    have hwidth : t' ^ ((2 : ℝ) / 3) = 4 * S := by
      rw [← km4_cover_third_sq ht'.le, km4_upper_dilated_time ht,
        mul_pow, km4_cover_third_sq ht.le]
      norm_num [S]
    let I := {z : R4up // z.1.1 ∈ Ioo a' (a' + t' ^ ((2 : ℝ) / 3)) ∧
      z.1.2.1 ∈ Ioo b' (b' + t') ∧ z.1.2.2.2 - z.1.2.1 < t'}
    let bad (k : ℕ) (z : I) : Set Field := {K | km4UpperLine c₀ A t' k z.1 < K z.1}
    let B (k : ℕ) := ⋃ z, bad k z
    have hB (k : ℕ) (hk : 1 ≤ k) :
        (μ : Measure Field) (B k) ≤ ENNReal.ofReal (C₀ * Real.exp (-(c₀ * k))) := by
      apply km4_upper_exhaust μ (bad k)
        (fun z => isOpen_lt continuous_const (continuous_eval_const z.1))
      intro m z
      have hset : (⋃ i, bad k (z i)) =
          {K : Field | ∃ i, km4UpperLine c₀ A t' k (z i).1 < K (z i).1} := by
        ext K
        simp only [mem_iUnion, bad, mem_ofPred_eq]
      rw [hset]
      exact hfixed t' a' b' ht' k hk m (fun i => (z i).1) (fun i => (z i).2)
    let w := √(v / M)
    let N := ⌈w ^ 3⌉₊
    have hw : 1 ≤ w := Real.one_le_sqrt.mpr ((one_le_div hM₀).mpr hvM)
    have hw₂ : w ^ 2 = v / M := Real.sq_sqrt (by positivity)
    have hw₃ : w ^ 3 = v ^ ((3 : ℝ) / 2) / L := by
      change (√(v / M)) ^ 3 = _
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
      norm_num [L, Real.div_rpow (by positivity : 0 ≤ v) hM₀.le]
    have hN : 1 ≤ N := by
      have h := (one_le_pow₀ hw (n := 3)).trans (Nat.le_ceil (w ^ 3))
      exact_mod_cast h
    have hE : E ⊆ ⋃ j : ℕ, B (N + j) := by
      rintro K ⟨s, r, hsr, hs, hlen, x, hx, y, hbad⟩
      let z : R4up := ⟨(x, s, y, r), hsr⟩
      have hz : z.1.1 ∈ Ioo a' (a' + t' ^ ((2 : ℝ) / 3)) ∧
          z.1.2.1 ∈ Ioo b' (b' + t') ∧ z.1.2.2.2 - z.1.2.1 < t' := by
        rw [hwidth]
        change (a - S < x ∧ x < a - S + 4 * S) ∧
          (b - t < s ∧ s < b - t + 8 * t) ∧ r - s < 8 * t
        exact ⟨⟨by linarith only [hx.1, hS], by linarith only [hx.2, hS]⟩,
          ⟨by linarith only [hs.1, ht], by linarith only [hs.2, ht]⟩,
          by linarith only [hlen, ht]⟩
      obtain ⟨k, hk, hline⟩ := km4_upper_line_quadratic hc₀ hA ht' hw z
      have hh : 16 * A * w ^ 2 ≤ v := by
        rw [hw₂, ← mul_div_assoc]
        exact (div_le_iff₀ hM₀).2 (by
          rw [mul_comm v M]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hv))
      have hcoef : c * |x - y| ^ 2 / t ≤ curv * |x - y| ^ 2 / t' := by
        calc
          _ ≤ (curv / 8) * |x - y| ^ 2 / t :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hccurv (sq_nonneg _)) ht.le
          _ = _ := by dsimp only [t']; ring
      have hline' : km4UpperLine c₀ A t' k z ≤
          v * t ^ ((1 : ℝ) / 3) - c * |x - y| ^ 2 / t := by
        apply hline.trans
        rw [km4_upper_dilated_time ht]
        apply sub_le_sub _ hcoef
        calc
          _ = (16 * A * w ^ 2) * t ^ ((1 : ℝ) / 3) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg ht.le _)
      have hindex : N + (k - N) = k := by omega
      refine mem_iUnion.mpr ⟨k - N, ?_⟩
      rw [hindex]
      exact mem_iUnion.mpr ⟨⟨z, hz⟩,
        hline'.trans_lt (sub_lt_iff_lt_add.mpr hbad)⟩
    refine ((measure_mono hE).trans (km4_upper_scale_sum μ B hc₀ hC₀ N
      (fun j => hB (N + j) (hN.trans (Nat.le_add_right _ _))))).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hrate : c * v ^ ((3 : ℝ) / 2) ≤ c₀ * N := by
      have hN' : v ^ ((3 : ℝ) / 2) / L ≤ N := by
        rw [← hw₃]
        exact Nat.le_ceil _
      calc
        _ ≤ c₀ * (v ^ ((3 : ℝ) / 2) / L) := by
          rw [← mul_div_assoc]
          apply (le_div_iff₀ hL).2
          calc
            _ = (c * L) * v ^ ((3 : ℝ) / 2) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hcL (Real.rpow_nonneg (zero_le_one.trans hv) _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hN' hc₀.le
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg hrate))
      (Real.exp_nonneg _) hC.le
  · have hvL : v ^ ((3 : ℝ) / 2) ≤ L :=
      Real.rpow_le_rpow (zero_le_one.trans hv) (le_of_not_ge hvM) (by norm_num)
    calc
      _ ≤ 1 := (measure_mono (subset_univ E)).trans_eq (measure_univ (μ := (μ : Measure Field)))
      _ = ENNReal.ofReal (Real.exp (c * L) * Real.exp (-(c * L))) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ ((3 : ℝ) / 2))) := by
        apply ENNReal.ofReal_le_ofReal
        refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hC.le
        simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hvL hc.le)

/-- The time-zero specialization of the window bound, ls:952. -/
theorem km4_limit_upper
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) (_hs : StrictMono subseq)
    (_hl : Tendsto (fun j => let v := θ (subseq j)
      latticeLaw P (subseq j) g v (latticeUnits g σ v (hσ.2.1 v) (hg₂ v))) atTop (𝓝 μ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ a v : ℝ, 1 ≤ v →
      (μ : Measure Field) {K | ∃ (q : ℝ) (hq : 0 < q), q ≤ t ∧
          ∃ x ∈ Icc a (a + t ^ ((2 : ℝ) / 3)), ∃ y : ℝ,
            v * t ^ ((1 : ℝ) / 3) < fieldAt K 0 q hq x y + c * |x - y| ^ 2 / t}
        ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ ((3 : ℝ) / 2))) := by
  obtain ⟨c, C, hc, hC, hwin⟩ :=
    km4_limit_upper_window F P g ζ σ hσ hg₂ θ μ subseq _hU _hP _hg _hs _hl
  refine ⟨c, C, hc, hC, fun t ht a v hv => (measure_mono ?_).trans (hwin t ht a 0 v hv)⟩
  rintro K ⟨q, hq, hqt, x, hx, y, h⟩
  exact ⟨0, q, hq, ⟨le_rfl, by simpa only [zero_add] using ht.le⟩,
    by simpa only [sub_zero] using hqt, x, hx, y, h⟩

end FPPFluctuations.Landscape.Lattice
