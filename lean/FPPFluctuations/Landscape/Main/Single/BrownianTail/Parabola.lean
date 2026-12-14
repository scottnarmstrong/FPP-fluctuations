module

public import FPPFluctuations.Frozen.Landscape.Defs.IsTwoSidedWienerVar2
import FPPFluctuations.Landscape.Main.Single.BrownianTail.UnitWindows
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import KPZDirectedLandscape.Brownian.Fdd.Symmetry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Gaussian decay of Brownian exponential moments restricted to the complement of an interval
(ls:264, 289, 293, 374). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private noncomputable def parabolaSup (a b d L : ℝ) (B : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ⨆ t : {t : ℝ // L ≤ |t|},
    ENNReal.ofReal (Real.exp (a * (B 0 - B t - b * |(t : ℝ)| ^ 2 + d * |(t : ℝ)|)))

private theorem measurable_parabolaSup (a b d L : ℝ) : Measurable (parabolaSup a b d L) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro t
  apply Continuous.lowerSemicontinuous
  apply ENNReal.continuous_ofReal.comp
  fun_prop

private noncomputable def parabolaShell (a b d : ℝ) (n : ℕ) (B : C(ℝ, ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(a * b) * (n : ℝ) ^ 2 + a * |d| * ((n : ℝ) + 1))) *
    (brownianUnitWeight a n B + brownianUnitWeight a (-(n : ℝ) - 1) B)

private theorem measurable_parabolaShell (a b d : ℝ) (n : ℕ) :
    Measurable (parabolaShell a b d n) :=
  measurable_const.mul ((measurable_brownianUnitWeight _ _).add
    (measurable_brownianUnitWeight _ _))

private theorem parabola_le_shell (a b d t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n : ℕ) (hn : (n : ℝ) ≤ |t|) (ht : |t| ≤ (n : ℝ) + 1) (B : C(ℝ, ℝ)) :
    ENNReal.ofReal (Real.exp (a * (B 0 - B t - b * |t| ^ 2 + d * |t|))) ≤
      parabolaShell a b d n B := by
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hsq : (n : ℝ) ^ 2 ≤ |t| ^ 2 := by gcongr
  have hquad := mul_le_mul_of_nonneg_left hsq hb
  have hlin : d * |t| ≤ |d| * ((n : ℝ) + 1) :=
    (mul_le_mul_of_nonneg_right (le_abs_self d) (abs_nonneg t)).trans
      (mul_le_mul_of_nonneg_left ht (abs_nonneg d))
  have hdet : a * (B 0 - B t - b * |t| ^ 2 + d * |t|) ≤
      (-(a * b) * (n : ℝ) ^ 2 + a * |d| * ((n : ℝ) + 1)) + a * (B 0 - B t) := by
    calc
      _ ≤ a * (B 0 - B t - b * (n : ℝ) ^ 2 + |d| * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hquad, hlin]) ha
      _ = _ := by ring
  have hwin :
      ENNReal.ofReal (Real.exp (a * (B 0 - B t))) ≤
        brownianUnitWeight a n B + brownianUnitWeight a (-(n : ℝ) - 1) B := by
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hn ht
      exact (brownianUnitWeight_bound a n t ha ⟨by linarith, by linarith⟩ B).trans
        le_self_add
    · rw [abs_of_neg ht0] at hn ht
      exact (brownianUnitWeight_bound a (-(n : ℝ) - 1) t ha
        ⟨by linarith, by linarith⟩ B).trans le_add_self
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hdet)).trans ?_
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right hwin _

private theorem lintegral_parabolaShell_le {W : Brownian.PathLaw}
    (hW : Brownian.is_two_sided_brownian 2 0 W) (a b d : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (∫⁻ B, parabolaShell a b d n B ∂(W : Measure C(ℝ, ℝ))) ≤
      ENNReal.ofReal (10 * Real.exp
        (-(a * b) * (n : ℝ) ^ 2 + (a * |d| + 4 * a ^ 2) * ((n : ℝ) + 1))) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hR : 1 ≤ (n : ℝ) + 1 := by linarith only [hn]
  have hpos : |(n : ℝ)| ≤ (n : ℝ) + 1 := by rw [abs_of_nonneg hn]; linarith
  have hneg : |-(n : ℝ) - 1| ≤ (n : ℝ) + 1 := by
    rw [abs_of_nonpos (by linarith only [hn])]
    linarith
  unfold parabolaShell
  rw [lintegral_const_mul _ (f := fun B =>
    brownianUnitWeight a n B + brownianUnitWeight a (-(n : ℝ) - 1) B)
    ((measurable_brownianUnitWeight _ _).add
    (measurable_brownianUnitWeight _ _)),
    lintegral_add_left (f := brownianUnitWeight a n)
      (g := brownianUnitWeight a (-(n : ℝ) - 1)) (measurable_brownianUnitWeight _ _)]
  refine (mul_le_mul_right (add_le_add
    (lintegral_brownianUnitWeight_le hW a n (n + 1) ha hR hpos)
    (lintegral_brownianUnitWeight_le hW a (-(n : ℝ) - 1) (n + 1) ha hR hneg)) _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  calc
    _ = 10 * (Real.exp (-(a * b) * (n : ℝ) ^ 2 + a * |d| * ((n : ℝ) + 1)) *
        Real.exp (4 * a ^ 2 * ((n : ℝ) + 1))) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

private theorem parabola_exponent_le (A P L r k : ℝ)
    (hA : 0 < A) (hL : 0 ≤ L) (hLr : L ≤ r + 1) (hkr : k ≤ r) :
    -A * r ^ 2 + P * (r + 1) ≤
      P ^ 2 / (2 * A) + P + A / 4 + 1 / A - A / 8 * L ^ 2 - k := by
  have hlin : -A * r ^ 2 / 2 + P * r ≤ P ^ 2 / (2 * A) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * A)).mpr
    nlinarith only [sq_nonneg (A * r - P)]
  have hgeom : -A * r ^ 2 / 4 + r ≤ 1 / A := by
    apply (le_div_iff₀ hA).mpr
    nlinarith only [sq_nonneg (A * r - 2)]
  have hsq : L ^ 2 ≤ (r + 1) ^ 2 := by gcongr
  have hcut : L ^ 2 ≤ 2 * r ^ 2 + 2 := by nlinarith only [hsq, sq_nonneg (r - 1)]
  have hcut' := mul_le_mul_of_nonneg_left hcut (by positivity : 0 ≤ A / 8)
  linarith only [hlin, hgeom, hcut', hkr]

private theorem lintegral_parabolaSup_le {W : Brownian.PathLaw}
    (hW : Brownian.is_two_sided_brownian 2 0 W) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (d : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℝ, 0 ≤ L →
      (∫⁻ B, parabolaSup a b d L B ∂(W : Measure C(ℝ, ℝ))) ≤
        ENNReal.ofReal (C * Real.exp (-c * L ^ 2)) := by
  let A := a * b
  let P := a * |d| + 4 * a ^ 2
  let H := P ^ 2 / (2 * A) + P + A / 4 + 1 / A
  let S : ℝ := ∑' k : ℕ, Real.exp (-(k : ℝ))
  have hA : 0 < A := mul_pos ha hb
  have hS : 0 < S := Real.summable_exp_neg_nat.tsum_pos
    (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  refine ⟨A / 8, 10 * Real.exp H * S, by positivity, by positivity, ?_⟩
  intro L hL
  let N := ⌊L⌋₊
  have hpoint (B : C(ℝ, ℝ)) :
      parabolaSup a b d L B ≤ ∑' k : ℕ, parabolaShell a b d (N + k) B := by
    apply iSup_le
    intro t
    let n := ⌊|(t : ℝ)|⌋₊
    have hNn : N ≤ n := Nat.floor_mono t.property
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hNn
    have hwin := parabola_le_shell a b d t ha.le hb.le n
      (Nat.floor_le (abs_nonneg _)) (Nat.lt_floor_add_one _).le B
    rw [hk] at hwin
    exact hwin.trans (ENNReal.le_tsum (f := fun j => parabolaShell a b d (N + j) B) k)
  have hterm (k : ℕ) :
      (∫⁻ B, parabolaShell a b d (N + k) B ∂(W : Measure C(ℝ, ℝ))) ≤
        ENNReal.ofReal (10 * Real.exp H * Real.exp (-(A / 8) * L ^ 2)) *
          ENNReal.ofReal (Real.exp (-(k : ℝ))) := by
    refine (lintegral_parabolaShell_le hW a b d ha.le (N + k)).trans ?_
    have hLr : L ≤ ((N + k : ℕ) : ℝ) + 1 := (Nat.lt_floor_add_one L).le.trans
      (add_le_add_left (Nat.cast_le.mpr (Nat.le_add_right N k)) _)
    have hkr : (k : ℝ) ≤ ((N + k : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_left k N)
    have hexp := parabola_exponent_le A P L ((N + k : ℕ) : ℝ) k
      hA hL hLr hkr
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 10 * Real.exp (H - A / 8 * L ^ 2 - (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
      _ = _ := by
        rw [show H - A / 8 * L ^ 2 - (k : ℝ) =
          H + (-(A / 8) * L ^ 2) + -(k : ℝ) by ring, Real.exp_add, Real.exp_add]
        ring
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_tsum (fun k => (measurable_parabolaShell a b d (N + k)).aemeasurable)]
  refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
    (fun _ => (Real.exp_pos _).le) Real.summable_exp_neg_nat,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  change _ * S = _
  ring

/-- Uniform exponential tail moment for a Brownian increment with quadratic confinement
and a linear allowance (ls:289, 293, 374). -/
theorem single_brownian_parabola_moment (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (d : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x L : ℝ, 0 ≤ L →
      (∫⁻ B, ⨆ z : {z : ℝ // L ≤ |z - x|},
        ENNReal.ofReal (Real.exp (a * (B x - B z - b * |(z : ℝ) - x| ^ 2 +
          d * |(z : ℝ) - x|))) ∂(W : Measure C(ℝ, ℝ))) ≤
        ENNReal.ofReal (C * Real.exp (-c * L ^ 2)) := by
  have hBW := (isTwoSidedWienerVar2_iff_kp2 W).mp hW
  obtain ⟨c, C, hc, hC, htail⟩ := lintegral_parabolaSup_le hBW a b ha hb d
  refine ⟨c, C, hc, hC, fun x L hL => ?_⟩
  have hshift (B : C(ℝ, ℝ)) :
      (⨆ z : {z : ℝ // L ≤ |z - x|},
        ENNReal.ofReal (Real.exp (a * (B x - B z - b * |(z : ℝ) - x| ^ 2 +
          d * |(z : ℝ) - x|)))) ≤ parabolaSup a b d L (Brownian.reanchor x B) := by
    apply iSup_le
    intro z
    let t : {t : ℝ // L ≤ |t|} := ⟨(z : ℝ) - x, z.property⟩
    refine le_trans (le_of_eq ?_) (le_iSup _ t)
    change _ = ENNReal.ofReal (Real.exp (a * ((B (x + 0) - B x) -
      (B (x + ((z : ℝ) - x)) - B x) - b * |(z : ℝ) - x| ^ 2 + d * |(z : ℝ) - x|)))
    rw [add_zero, show x + ((z : ℝ) - x) = z by ring, sub_self, zero_sub, neg_sub]
  refine (lintegral_mono hshift).trans ?_
  rw [← lintegral_map (measurable_parabolaSup a b d L) (Brownian.measurable_reanchor x),
    Brownian.map_reanchor hBW x]
  exact htail L hL

end FPPFluctuations.Landscape.Single
