module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
import FPPFluctuations.Landscape.Main.Single.Envelope.SpatialCover
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Summing the translated-interval tails for the time-uniform envelope (ls:231–236). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem summable_envelope_weights :
    Summable (fun k : ℤ => (2 + |(k : ℝ)|) ^ (-2 : ℝ)) := by
  have hn : Summable (fun n : ℕ => (2 + (n : ℝ)) ^ (-2 : ℝ)) := by
    have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_ofNat, add_comm] using
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) 2).mpr hp
  have habs (n : ℕ) : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · simpa only [Int.cast_natCast, habs] using hn
  · simpa only [Int.cast_neg, abs_neg, Int.cast_natCast, habs]
      using hn

private theorem envelope_interval_tail_le {d κ v b : ℝ}
    (hd : 0 < d) (hκ : 1 < κ) (hv : 1 ≤ v) (hb : 1 ≤ b) :
    Real.exp (-d * (v + (4 / d) * Real.log b) ^ κ) ≤
      Real.exp (-(d / 2) * v ^ κ) * b ^ (-2 : ℝ) := by
  let w := v + (4 / d) * Real.log b
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb
  have hvw : v ≤ w := le_add_of_nonneg_right (mul_nonneg (by positivity) hlog)
  have hw : 1 ≤ w := hv.trans hvw
  have h₁ : v ^ κ ≤ w ^ κ :=
    Real.rpow_le_rpow (by linarith only [hv]) hvw (by linarith only [hκ])
  have hw_pow : w ≤ w ^ κ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hw hκ.le
  have h₂ : (4 / d) * Real.log b ≤ w ^ κ :=
    (le_add_of_nonneg_left (by linarith only [hv])).trans hw_pow
  have hcancel : -(d / 2) * ((4 / d) * Real.log b) = Real.log b * (-2) := by
    field_simp [hd.ne']
    ring
  rw [Real.rpow_def_of_pos (by linarith only [hb] : 0 < b), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -d * w ^ κ ≤ -(d / 2) * v ^ κ + Real.log b * (-2)
  calc
    _ = -(d / 2) * w ^ κ + -(d / 2) * w ^ κ := by ring
    _ ≤ -(d / 2) * v ^ κ + -(d / 2) * ((4 / d) * Real.log b) :=
      add_le_add (mul_le_mul_of_nonpos_left h₁ (by linarith only [hd]))
        (mul_le_mul_of_nonpos_left h₂ (by linarith only [hd]))
    _ = _ := by rw [hcancel]

/-- Logarithmic spatial envelope with constants uniform in the time horizon (ls:233–236). -/
theorem measure_single_envelope (μ : FieldLaw) (hμ : criterion_geometry μ) :
    ∃ c C κ : ℝ, 0 < c ∧ 0 < C ∧ 1 < κ ∧
      ∀ (T : ℝ), 0 < T → ∀ v : ℝ, 1 ≤ v →
        (μ : Measure Field) {K | ∃ (q : ℝ) (hq : 0 < q), q ≤ T ∧ ∃ x y : ℝ,
          C * T ^ ((1 : ℝ) / 3) * (v + Real.log (2 + |x| / T ^ ((2 : ℝ) / 3))) -
              c * |x - y| ^ 2 / T < fieldAt K 0 q hq x y}
          ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ κ)) := by
  obtain ⟨⟨d, D, ω, κ, hd, hD, _, hκ, hgeometry⟩, _⟩ := hμ
  let A : ℝ := 4 / d
  let c : ℝ := min d (d / 2)
  let weight : ℤ → ℝ := fun k => (2 + |(k : ℝ)|) ^ (-2 : ℝ)
  let C : ℝ := max (1 + 2 * A) (D * ∑' k, weight k)
  have hA : 0 < A := div_pos (by norm_num) hd
  have hc : 0 < c := lt_min hd (by positivity)
  have hC : 1 + 2 * A ≤ C := le_max_left _ _
  refine ⟨c, C, κ, hc, (by linarith only [hC, hA]), hκ, ?_⟩
  intro T hT v hv
  let s := T ^ ((2 : ℝ) / 3)
  let a := T ^ ((1 : ℝ) / 3)
  let w (k : ℤ) := v + A * Real.log (2 + |(k : ℝ)|)
  let strip (k : ℤ) : Set Field :=
    {K | ∃ (q : ℝ) (hq : 0 < q), q ≤ T ∧
      ∃ x ∈ Icc ((k : ℝ) * s) ((k : ℝ) * s + s), ∃ y : ℝ,
        w k * a < fieldAt K 0 q hq x y + d * |x - y| ^ 2 / T}
  have hs : 0 < s := Real.rpow_pos_of_pos hT _
  have ha : 0 < a := Real.rpow_pos_of_pos hT _
  have hw (k : ℤ) : 1 ≤ w k := hv.trans <| le_add_of_nonneg_right <|
    mul_nonneg hA.le (Real.log_nonneg (by linarith only [abs_nonneg (k : ℝ)]))
  have hweight (k : ℤ) : 0 ≤ weight k := Real.rpow_nonneg (by positivity) _
  let M := D * Real.exp (-(d / 2) * v ^ κ)
  have hM : 0 ≤ M := mul_nonneg hD.le (Real.exp_pos _).le
  calc
    _ ≤ (μ : Measure Field) (⋃ k, strip k) := by
      apply measure_mono
      rintro K ⟨q, hq, hqT, x, y, hbad⟩
      obtain ⟨k, hx, hthreshold⟩ := exists_single_envelope_interval x s v A C hs hv hA.le hC
      refine mem_iUnion.mpr ⟨k, q, hq, hqT, x, hx, y, ?_⟩
      have hheight : w k * a ≤ C * a * (v + Real.log (2 + |x| / s)) := by
        calc
          _ ≤ (C * (v + Real.log (2 + |x| / s))) * a :=
            mul_le_mul_of_nonneg_right hthreshold ha.le
          _ = _ := by ring
      have hparabola : c * |x - y| ^ 2 / T ≤ d * |x - y| ^ 2 / T :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) hT.le
      change C * a * (v + Real.log (2 + |x| / s)) -
        c * |x - y| ^ 2 / T < fieldAt K 0 q hq x y at hbad
      linarith only [hheight, hparabola, hbad]
    _ ≤ ∑' k, (μ : Measure Field) (strip k) := measure_iUnion_le strip
    _ ≤ ∑' k, ENNReal.ofReal (M * weight k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      refine ((hgeometry T hT ((k : ℝ) * s) (w k) (hw k)).1).trans ?_
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ D * (Real.exp (-(d / 2) * v ^ κ) * weight k) :=
          mul_le_mul_of_nonneg_left
            (envelope_interval_tail_le hd hκ hv (by linarith only [abs_nonneg (k : ℝ)])) hD.le
        _ = M * weight k := (mul_assoc _ _ _).symm
    _ = ENNReal.ofReal (M * ∑' k, weight k) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hM (hweight k))
        (summable_envelope_weights.mul_left M), tsum_mul_left]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hcoeff : D * (∑' k, weight k) ≤ C := le_max_right _ _
      have hcoeff_nonneg : 0 ≤ D * (∑' k, weight k) :=
        mul_nonneg hD.le (tsum_nonneg hweight)
      have hexp : Real.exp (-(d / 2) * v ^ κ) ≤ Real.exp (-c * v ^ κ) :=
        Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right
          (neg_le_neg (min_le_right _ _)) (Real.rpow_nonneg (by linarith only [hv]) _)
      calc
        _ = (D * ∑' k, weight k) * Real.exp (-(d / 2) * v ^ κ) := by
          dsimp only [M]
          ring
        _ ≤ _ := mul_le_mul hcoeff hexp (Real.exp_pos _).le (hcoeff_nonneg.trans hcoeff)

end FPPFluctuations.Landscape.Single

end
