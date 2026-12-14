module

public import FPPFluctuations.Landscape.Main.Rank.Reveal.BoundedTests

/-! Averaging the short-interval comparison and cancelling the coefficient minor
in the two-copy product (ls:519–529). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private theorem rank_reveal_integral_comparison {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {c e : ℝ} (h : ∀ v, |f v - c * g v| ≤ e * g v) :
    |(∫ v, f v ∂μ) - c * (∫ v, g v ∂μ)| ≤ e * (∫ v, g v ∂μ) := by
  have hi : Integrable (fun v => f v - c * g v) μ := hf.sub (hg.const_mul c)
  rw [← integral_const_mul c, ← integral_sub hf (hg.const_mul c), ← integral_const_mul e]
  exact abs_integral_le_integral_abs.trans
    (integral_mono hi.abs (hg.const_mul e) h)

/-- The reference increment stays nonnegative and the relative error survives averaging
over a common tail. -/
theorem rank_reveal_averaged_comparison {N : ℕ} (μ : Measure (Fin N → ℝ)) [IsFiniteMeasure μ]
    {U V : (Fin N → ℝ) → ℝ} (hU : Measurable U) (hV : Measurable V) {Bu Bv : ℝ}
    (hUb : ∀ w, |U w| ≤ Bu) (hVb : ∀ w, |V w| ≤ Bv)
    (n : Fin N) (w : Fin N → ℝ) (s t c e : ℝ)
    (hpos : ∀ v, 0 ≤ V (rankRevealInput n w s v) - V (rankRevealInput n w t v))
    (herror : ∀ v, |(U (rankRevealInput n w s v) - U (rankRevealInput n w t v)) -
        c * (V (rankRevealInput n w s v) - V (rankRevealInput n w t v))| ≤
          e * (V (rankRevealInput n w s v) - V (rankRevealInput n w t v))) :
    0 ≤ rankRevealIncrement μ V n w s t ∧
      |rankRevealIncrement μ U n w s t - c * rankRevealIncrement μ V n w s t| ≤
        e * rankRevealIncrement μ V n w s t := by
  have hi {F : (Fin N → ℝ) → ℝ} (hF : Measurable F) {B : ℝ} (hb : ∀ w, |F w| ≤ B)
      (x : ℝ) : Integrable (fun v => F (rankRevealInput n w x v)) μ :=
    rank_integrable_of_bounded (hF.comp (rank_reveal_input_measurable n w x))
      (fun v => hb (rankRevealInput n w x v))
  rw [rank_reveal_increment_eq_integral μ hU hUb, rank_reveal_increment_eq_integral μ hV hVb]
  exact ⟨integral_nonneg hpos, rank_reveal_integral_comparison
    ((hi hU hUb s).sub (hi hU hUb t)) ((hi hV hVb s).sub (hi hV hVb t)) herror⟩

private theorem rank_reveal_single_product_error {a b x y d C e : ℝ} (hd : 0 ≤ d)
    (hx : |x| ≤ C) (hy : |y| ≤ C)
    (ha : |a - x * d| ≤ e * d) (hb : |b - y * d| ≤ e * d) :
    |a * b - (x * y) * d ^ 2| ≤ (2 * C * e + e ^ 2) * d ^ 2 := by
  let ea := a - x * d
  let eb := b - y * d
  have hxd : |x * d| ≤ C * d := rank_abs_mul_le hx (abs_of_nonneg hd).le
  have hyd : |y * d| ≤ C * d := rank_abs_mul_le hy (abs_of_nonneg hd).le
  have hexpand : a * b - (x * y) * d ^ 2 =
      (x * d) * eb + ea * (y * d) + ea * eb := by
    dsimp [ea, eb]
    ring
  rw [hexpand]
  calc
    _ ≤ (|(x * d) * eb| + |ea * (y * d)|) + |ea * eb| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ (C * d * (e * d) + e * d * (C * d)) + e * d * (e * d) :=
      add_le_add (add_le_add (rank_abs_mul_le hxd hb) (rank_abs_mul_le ha hyd))
        (rank_abs_mul_le ha hb)
    _ = _ := by ring

/-- The two products have the same rank-one contribution. -/
theorem rank_reveal_swapped_product_error {a b c d x y z u D C e : ℝ} (hD : 0 ≤ D)
    (hx : |x| ≤ C) (hy : |y| ≤ C) (hz : |z| ≤ C) (hu : |u| ≤ C)
    (hminor : x * y = z * u)
    (ha : |a - x * D| ≤ e * D) (hb : |b - y * D| ≤ e * D)
    (hc : |c - z * D| ≤ e * D) (hd : |d - u * D| ≤ e * D) :
    |a * b - c * d| ≤ (2 * (2 * C * e + e ^ 2)) * D ^ 2 := by
  calc
    _ ≤ |a * b - (x * y) * D ^ 2| + |(x * y) * D ^ 2 - c * d| := abs_sub_le ..
    _ = |a * b - (x * y) * D ^ 2| + |c * d - (z * u) * D ^ 2| := by
      rw [← abs_sub_comm (c * d), hminor]
    _ ≤ (2 * C * e + e ^ 2) * D ^ 2 + (2 * C * e + e ^ 2) * D ^ 2 :=
      add_le_add (rank_reveal_single_product_error hD hx hy ha hb)
        (rank_reveal_single_product_error hD hz hu hc hd)
    _ = _ := by ring

end FPPFluctuations.Landscape.Rank
