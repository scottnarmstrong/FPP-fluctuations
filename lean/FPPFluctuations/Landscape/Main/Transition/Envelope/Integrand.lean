module

public import FPPFluctuations.Landscape.Main.Transition.Kernel.Barrier
import FPPFluctuations.Landscape.Main.Transition.Contour.Estimates
import FPPFluctuations.Landscape.Main.Transition.Tail.WindowAndWedge
import FPPFluctuations.Landscape.Main.Transition.Extend.GraphLimit
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# A uniform majorant of the barrier scattering integrand

On the contour `ℭ` of eq:contour, the cubic decay of eq:contour, the balance
`Re λ² = 1` and the hitting-transform bound eq:complex give a product majorant of the
double-contour integrand of eq:scatter, uniform over barriers below a fixed parabola
and times in a compact subinterval of `(0, ∞)` (landscape.tex lines 626–708).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- The contour bound eq:complex, common to finite wedges and profiles. -/
private theorem envelope_barrierTransform_bound (c : ℝ) (hc : 0 < c) :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧
      ∀ (M : ℝ) (g : FiniteWedge ⊕ ParabolicBarrier), barrier_below_parabola g M c →
      ∀ u v : ℝ,
        ‖barrierTransform g (scatterContour u) (scatterContour v)‖ ≤
          Cb * Real.exp (((scatterContour u).val.re + (scatterContour v).val.re) * M +
            C * ((scatterContour u).val.re + (scatterContour v).val.re) ^ 2) := by
  obtain ⟨_, _, Cb₁, C₁, hCb₁, hC₁, hw⟩ := wedgeTransform_analytic_and_bound c hc
  obtain ⟨_, _, Cb₂, C₂, hCb₂, hC₂, hp⟩ := profileTransform_analytic_and_bound c hc
  refine ⟨max Cb₁ Cb₂, max C₁ C₂, lt_max_of_lt_left hCb₁, lt_max_of_lt_left hC₁, ?_⟩
  intro M g hg u v
  set s := (scatterContour u).val.re + (scatterContour v).val.re
  have hs : 0 ≤ s ^ 2 := sq_nonneg s
  rcases g with f | h
  · refine (hw M f hg u v).trans ?_
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by
      nlinarith only [hs, le_max_left C₁ C₂])) (Real.exp_pos _).le
      (hCb₁.le.trans (le_max_left _ _))
  · refine (hp M h hg u v).trans ?_
    exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by
      nlinarith only [hs, le_max_right C₁ C₂])) (Real.exp_pos _).le
      (hCb₁.le.trans (le_max_left _ _))

/-- A cubic with negative leading coefficient is bounded above on `[0, ∞)`. -/
private theorem envelope_cubic_bounded {α : ℝ} (hα : 0 < α) (β γ : ℝ) :
    ∃ K : ℝ, ∀ s : ℝ, 0 ≤ s → -α * s ^ 3 + β * s ^ 2 + γ * s ≤ K := by
  let T := (|β| + |γ|) / α + 1
  have hT : α * T = |β| + |γ| + α := by
    dsimp only [T]
    field_simp
  have hβ := abs_nonneg β
  have hγ := abs_nonneg γ
  refine ⟨|β| * T ^ 2 + |γ| * T, fun s hs => ?_⟩
  have h1 : β * s ^ 2 ≤ |β| * s ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self β) (sq_nonneg s)
  have h2 : γ * s ≤ |γ| * s := mul_le_mul_of_nonneg_right (le_abs_self γ) hs
  have hT0 : 1 ≤ T := by dsimp only [T]; have := div_nonneg (add_nonneg hβ hγ) hα.le; linarith
  rcases le_total s T with hsT | hsT
  · have h3 : |β| * s ^ 2 ≤ |β| * T ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsT 2) hβ
    have h4 : |γ| * s ≤ |γ| * T := mul_le_mul_of_nonneg_left hsT hγ
    have h5 : 0 ≤ α * s ^ 3 := by positivity
    linarith only [h1, h2, h3, h4, h5]
  · have hs1 : 1 ≤ s := hT0.trans hsT
    have h3 : |β| + |γ| ≤ α * s := by nlinarith only [hT, hsT, hα]
    have h4 : (|β| + |γ|) * s ^ 2 ≤ α * s * s ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg s)
    have h5 : |γ| * s ≤ |γ| * s ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hs1]) hγ
    have h6 : 0 ≤ |β| * T ^ 2 + |γ| * T := by positivity
    have h7 : α * s * s ^ 2 = α * s ^ 3 := by ring
    linarith only [h1, h2, h4, h5, h6, h7]

/-- Real part of the exponent of the scattering integrand. -/
private theorem envelope_exponent_re (r ξi ξj v w : ℝ) (z y : ℂ) :
    ((r : ℂ) * (z ^ 3 + y ^ 3) / 3 - (ξi : ℂ) * z ^ 2 + (ξj : ℂ) * y ^ 2 - (v : ℂ) * z -
        (w : ℂ) * y).re =
      r * ((z ^ 3).re + (y ^ 3).re) / 3 - ξi * (z ^ 2).re + ξj * (y ^ 2).re - v * z.re -
        w * y.re := by
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.div_ofNat_re]

/-- The modulus of one contour variable contributes a Gaussian factor. -/
private theorem envelope_one_variable (r₀ c₀ C B M : ℝ) (hk : 0 < r₀ * c₀ / 3) :
    ∃ K : ℝ, ∀ n a : ℝ, 0 ≤ n → n ^ 2 = 1 + 2 * a ^ 2 →
      -(r₀ * c₀ / 3) * n ^ 3 + 2 * C * n ^ 2 + (|B| + |M|) * n ≤ K - a ^ 2 := by
  obtain ⟨K, hK⟩ := envelope_cubic_bounded hk (2 * C + 1) (|B| + |M|)
  refine ⟨K, fun n a hn hna => ?_⟩
  have := hK n hn
  nlinarith only [this, hna, sq_nonneg a]

/-- Pointwise exponent bound behind the integrand majorant. -/
private theorem envelope_exponent_le {r r₀ r₁ c₀ C₀ C B M v x ξi ξj Ξ K zre zn wre wn a b : ℝ}
    (hr₀ : r₀ ≤ r) (hr₁ : r ≤ r₁) (hr : 0 < r) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hC : 0 < C)
    (hvB : B ≤ v) (hxB : B ≤ x) (hξi : |ξi| ≤ Ξ) (hξj : |ξj| ≤ Ξ)
    (hz1 : 1 ≤ zre) (hzn : zre ≤ zn) (hw1 : 1 ≤ wre) (hwn : wre ≤ wn)
    (hK : ∀ n a : ℝ, 0 ≤ n → n ^ 2 = 1 + 2 * a ^ 2 →
      -(r₀ * c₀ / 3) * n ^ 3 + 2 * C * n ^ 2 + (|B| + |M|) * n ≤ K - a ^ 2)
    (hza : zn ^ 2 = 1 + 2 * a ^ 2) (hwb : wn ^ 2 = 1 + 2 * b ^ 2)
    (z3 y3 : ℝ) (hz3 : z3 ≤ C₀ - c₀ * zn ^ 3) (hy3 : y3 ≤ C₀ - c₀ * wn ^ 3) :
    r * (z3 + y3) / 3 - ξi * 1 + ξj * 1 - v * zre - x * wre +
        ((zre + wre) * M + C * (zre + wre) ^ 2) ≤
      (2 * |r₁| * C₀ / 3 + 2 * Ξ + 2 * K) + -v + -x + -a ^ 2 + -b ^ 2 := by
  have hzn0 : 0 ≤ zn := by linarith
  have hwn0 : 0 ≤ wn := by linarith
  have hKa := hK zn a hzn0 hza
  have hKb := hK wn b hwn0 hwb
  have hcube (n : ℝ) (hn : 0 ≤ n) (t : ℝ) (ht : t ≤ C₀ - c₀ * n ^ 3) :
      r * t ≤ |r₁| * C₀ - r₀ * c₀ * n ^ 3 := by
    have h1 : r * t ≤ r * (C₀ - c₀ * n ^ 3) := mul_le_mul_of_nonneg_left ht hr.le
    have h2 : r * C₀ ≤ |r₁| * C₀ := mul_le_mul_of_nonneg_right (hr₁.trans (le_abs_self _)) hC₀.le
    have h3 : r₀ * (c₀ * n ^ 3) ≤ r * (c₀ * n ^ 3) :=
      mul_le_mul_of_nonneg_right hr₀ (by positivity)
    linarith
  have hlin (t s : ℝ) (hs1 : 1 ≤ s) (ht : B ≤ t) : -(t * s) ≤ -t + |B| * s := by
    nlinarith only [mul_nonneg (show 0 ≤ t + |B| by linarith only [ht, neg_abs_le B])
      (show 0 ≤ s - 1 by linarith only [hs1]), abs_nonneg B]
  have hM : (zre + wre) * M ≤ |M| * zn + |M| * wn := by
    have := mul_le_mul_of_nonneg_left (le_abs_self M) (show 0 ≤ zre + wre by linarith)
    nlinarith only [this, abs_nonneg M, hzn, hwn]
  have hsq : C * (zre + wre) ^ 2 ≤ 2 * C * zn ^ 2 + 2 * C * wn ^ 2 := by
    have h1 : zre ^ 2 ≤ zn ^ 2 := pow_le_pow_left₀ (by linarith) hzn 2
    have h2 : wre ^ 2 ≤ wn ^ 2 := pow_le_pow_left₀ (by linarith) hwn 2
    have h3 : (zre + wre) ^ 2 ≤ 2 * zn ^ 2 + 2 * wn ^ 2 := by
      nlinarith only [sq_nonneg (zre - wre), h1, h2]
    nlinarith only [mul_le_mul_of_nonneg_left h3 hC.le]
  have hBz : |B| * zre ≤ |B| * zn := mul_le_mul_of_nonneg_left hzn (abs_nonneg B)
  have hBw : |B| * wre ≤ |B| * wn := mul_le_mul_of_nonneg_left hwn (abs_nonneg B)
  have hcz := hcube zn hzn0 z3 hz3
  have hcy := hcube wn hwn0 y3 hy3
  have hv := hlin v zre hz1 hvB
  have hx := hlin x wre hw1 hxB
  have hi : -ξi ≤ Ξ := (neg_le_abs ξi).trans hξi
  have hj : ξj ≤ Ξ := (le_abs_self ξj).trans hξj
  have hz3' : r * (z3 + y3) / 3 = (r * z3) / 3 + (r * y3) / 3 := by ring
  nlinarith only [hz3', hcz, hcy, hv, hx, hi, hj, hM, hsq, hBz, hBw, hKa, hKb]

/-- The integrand majorant with the explicit height factor `exp (-x)`: a uniform product
majorant of the scattering integrand of eq:scatter, for heights bounded below, barriers
below a fixed parabola and times in a compact subinterval of `(0, ∞)` (landscape.tex
lines 626–630, 695–701). -/
theorem exists_barrierScatterIntegrand_exp_majorant {m : ℕ} (M c r₀ r₁ B : ℝ) (hc : 0 < c)
    (hr₀ : 0 < r₀) (ξ : Fin m → ℝ) :
    ∃ E : ℝ → ℝ, Integrable E ∧ (∀ a, 0 ≤ E a) ∧
      ∀ g : FiniteWedge ⊕ ParabolicBarrier, barrier_below_parabola g M c →
      ∀ r : Set.Ioi (0 : ℝ), (r : ℝ) ∈ Set.Icc r₀ r₁ → ∀ u v : Fin m × ℝ, B ≤ u.2 → B ≤ v.2 →
      ∀ a b, ‖barrierScatterIntegrand g r ξ u v a b‖ ≤
        Real.exp (-u.2) * Real.exp (-v.2) * E a * E b := by
  obtain ⟨Cb, C, hCb, hC, hT⟩ := envelope_barrierTransform_bound c hc
  obtain ⟨C₀, c₀, hC₀, hc₀, hest⟩ := scatterContour_estimates
  obtain ⟨K, hK⟩ := envelope_one_variable r₀ c₀ C B M (by positivity)
  let Ξ := ∑ i, |ξ i|
  have hΞ (i : Fin m) : |ξ i| ≤ Ξ :=
    Finset.single_le_sum (f := fun j => |ξ j|) (fun j _ => abs_nonneg (ξ j)) (Finset.mem_univ i)
  let D := ‖(2 * (Real.pi : ℂ) * Complex.I) ^ 2‖
  have hD : 0 < D := norm_pos_iff.mpr (pow_ne_zero 2 Complex.two_pi_I_ne_zero)
  let L := 2 * |r₁| * C₀ / 3 + 2 * Ξ + 2 * K
  let k := 4 * Cb / D * Real.exp L
  have hk : 0 ≤ k := by positivity
  let A := Real.sqrt k
  have hA : A * A = k := Real.mul_self_sqrt hk
  refine ⟨fun a => A * Real.exp (-a ^ 2), ?_, fun _ => by positivity, ?_⟩
  · have := (integrable_exp_neg_mul_sq one_pos).const_mul A
    simpa only [neg_mul, one_mul] using this
  intro g hg r hr u v hu hv a b
  obtain ⟨hz1, hz2, hzn, hz3, hta⟩ := hest a
  obtain ⟨hy1, hy2, hyn, hy3, htb⟩ := hest b
  have hTab := hT M g hg a b
  unfold barrierScatterIntegrand
  dsimp only
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_exp, envelope_exponent_re, hz2, hy2]
  set z := (scatterContour a : ℂ)
  set y := (scatterContour b : ℂ)
  set R := (r : ℝ) * ((z ^ 3).re + (y ^ 3).re) / 3 - ξ u.1 * 1 + ξ v.1 * 1 - u.2 * z.re -
    v.2 * y.re
  set S := (z.re + y.re) * M + C * (z.re + y.re) ^ 2
  have hexp : R + S ≤ L + -u.2 + -v.2 + -a ^ 2 + -b ^ 2 :=
    envelope_exponent_le hr.1 hr.2 r.2 hc₀ hC₀ hC hu hv (hΞ u.1) (hΞ v.1) hz1
      (Complex.re_le_norm z) hy1 (Complex.re_le_norm y) hK hzn hyn _ _ hz3 hy3
  clear_value R S
  calc
    _ ≤ Real.exp R * (Cb * Real.exp S) * 2 * 2 / D := by gcongr
    _ = 4 * Cb / D * Real.exp (R + S) := by rw [Real.exp_add]; ring
    _ ≤ 4 * Cb / D * Real.exp (L + -u.2 + -v.2 + -a ^ 2 + -b ^ 2) := by gcongr
    _ = _ := by
      simp only [Real.exp_add]
      rw [show Real.exp (-u.2) * Real.exp (-v.2) * (A * Real.exp (-a ^ 2)) *
          (A * Real.exp (-b ^ 2)) = (A * A) * Real.exp (-u.2) * Real.exp (-v.2) *
            Real.exp (-a ^ 2) * Real.exp (-b ^ 2) by ring, hA]
      ring

/-- A uniform product majorant of the scattering integrand of eq:scatter, for heights
bounded below, barriers below a fixed parabola and times in a compact subinterval of
`(0, ∞)` (landscape.tex lines 626–630, 695–701). -/
theorem exists_barrierScatterIntegrand_majorant {m : ℕ} (M c r₀ r₁ B : ℝ) (hc : 0 < c)
    (hr₀ : 0 < r₀) (ξ : Fin m → ℝ) :
    ∃ (E : ℝ → ℝ) (w : ℝ → ℝ), Integrable E ∧ (∀ a, 0 ≤ E a) ∧ (∀ x, 0 ≤ w x) ∧
      ∀ g : FiniteWedge ⊕ ParabolicBarrier, barrier_below_parabola g M c →
      ∀ r : Set.Ioi (0 : ℝ), (r : ℝ) ∈ Set.Icc r₀ r₁ → ∀ u v : Fin m × ℝ, B ≤ u.2 → B ≤ v.2 →
      ∀ a b, ‖barrierScatterIntegrand g r ξ u v a b‖ ≤ w u.2 * w v.2 * E a * E b := by
  obtain ⟨E, hE, hE0, h⟩ := exists_barrierScatterIntegrand_exp_majorant M c r₀ r₁ B hc hr₀ ξ
  exact ⟨E, fun x => Real.exp (-x), hE, hE0, fun _ => (Real.exp_pos _).le, h⟩

end FPPFluctuations.Landscape.Transition
