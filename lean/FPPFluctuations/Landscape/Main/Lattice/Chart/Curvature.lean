module

public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import FPPFluctuations.Frozen.Curvature.ContDiffTwoSlopeCostOfUseful
import FPPFluctuations.Curvature.Found.Useful.Symm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.Compact

/-! Reciprocity and positive second derivative on arbitrary bounded slope charts
(ls:778–790, pl:3317–3323). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem km4_deriv_deriv {f : ℝ → ℝ} :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private theorem km4_slope_second_reciprocal {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hrec : ∀ x : ℝ, 0 < x → f x = x * f x⁻¹) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 f x = x⁻¹ ^ 3 * iteratedDeriv 2 f x⁻¹ := by
  have hd := hf.differentiable (by norm_num)
  have hd' := hf.differentiable_deriv_two
  have hfirst (y : ℝ) (hy : 0 < y) : deriv f y = f y⁻¹ - y⁻¹ * deriv f y⁻¹ := by
    have hinv := hasDerivAt_inv hy.ne'
    have hcomp := (hd y⁻¹).hasDerivAt.comp y hinv
    have hprod := (hasDerivAt_id y).mul hcomp
    have hlocal : f =ᶠ[𝓝 y] fun z => z * f z⁻¹ :=
      (eventually_gt_nhds hy).mono fun z hz => hrec z hz
    have hresult := (hprod.congr_of_eventuallyEq hlocal).deriv
    rw [hresult]
    change 1 * f y⁻¹ + y * (deriv f y⁻¹ * -(y ^ 2)⁻¹) = _
    field_simp
    ring
  have hinv := hasDerivAt_inv hx.ne'
  have hcomp := (hd x⁻¹).hasDerivAt.comp x hinv
  have hcomp' := (hd' x⁻¹).hasDerivAt.comp x hinv
  have hdiff := HasDerivAt.sub hcomp (hinv.mul hcomp')
  have hlocal : deriv f =ᶠ[𝓝 x] fun y => f y⁻¹ - y⁻¹ * deriv f y⁻¹ :=
    (eventually_gt_nhds hx).mono fun y hy => hfirst y hy
  rw [km4_deriv_deriv, (hdiff.congr_of_eventuallyEq hlocal).deriv]
  change deriv f x⁻¹ * -(x ^ 2)⁻¹ -
    (-(x ^ 2)⁻¹ * deriv f x⁻¹ + x⁻¹ * (deriv (deriv f) x⁻¹ * -(x ^ 2)⁻¹)) = _
  field_simp
  ring

private theorem km4_slope_second_even {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (heven : ∀ x : ℝ, f (-x) = f x) (x : ℝ) :
    iteratedDeriv 2 f (-x) = iteratedDeriv 2 f x := by
  have hd := hf.differentiable (by norm_num)
  have hd' := hf.differentiable_deriv_two
  have hn (y : ℝ) : HasDerivAt (fun z : ℝ => -z) (-1) y := HasDerivAt.neg (hasDerivAt_id y)
  have hfirst (y : ℝ) : deriv f y = -(deriv f (-y)) := by
    have hcomp := (hd (-y)).hasDerivAt.comp y (hn y)
    have hlocal : f =ᶠ[𝓝 y] fun z => f (-z) :=
      Filter.Eventually.of_forall fun z => (heven z).symm
    simpa only [mul_neg, mul_one] using (hcomp.congr_of_eventuallyEq hlocal).deriv
  have hcomp := HasDerivAt.neg ((hd' (-x)).hasDerivAt.comp x (hn x))
  have hlocal : deriv f =ᶠ[𝓝 x] fun y => -(deriv f (-y)) :=
    Filter.Eventually.of_forall hfirst
  rw [km4_deriv_deriv]
  simpa only [mul_neg, mul_one, neg_neg] using (hcomp.congr_of_eventuallyEq hlocal).deriv.symm

private theorem km4_curvature_on_compact {f : ℝ → ℝ} (hSmooth : ContDiff ℝ 2 f)
    (hrec : ∀ x : ℝ, 0 < x → f x = x * f x⁻¹)
    (heven : ∀ x : ℝ, f (-x) = f x) {c : ℝ} (hc : 0 < c)
    (hlocal : ∀ t : ℝ, |t| ≤ 1 → c ≤ iteratedDeriv 2 f t) :
    ∀ A : ℝ, 0 ≤ A → ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ θ : ℝ, |θ| ≤ A →
      c' ≤ iteratedDeriv 2 f θ ∧ iteratedDeriv 2 f θ ≤ C' := by
  have hposChart (x : ℝ) (hx : 1 < x) : 0 < iteratedDeriv 2 f x := by
    have hx₀ : 0 < x := zero_lt_one.trans hx
    have hinv : |x⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr hx₀), inv_le_one₀ hx₀]
      exact hx.le
    rw [km4_slope_second_reciprocal hSmooth hrec hx₀]
    exact mul_pos (pow_pos (inv_pos.mpr hx₀) _) (hc.trans_le (hlocal _ hinv))
  have hpos (x : ℝ) : 0 < iteratedDeriv 2 f x := by
    by_cases hx : |x| ≤ 1
    · exact hc.trans_le (hlocal x hx)
    · have h := hposChart |x| (lt_of_not_ge hx)
      rcases abs_choice x with heq | heq
      · rwa [heq] at h
      · rwa [heq, km4_slope_second_even hSmooth heven] at h
  intro A hA
  have hcont := hSmooth.continuous_iteratedDeriv 2 le_rfl
  have hne : (Icc (-A) A).Nonempty := ⟨0, neg_nonpos.mpr hA, hA⟩
  obtain ⟨u, _hu, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  obtain ⟨v, _hv, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  refine ⟨_, _, hpos u, hpos v, fun θ hθ => ?_⟩
  exact ⟨isMinOn_iff.mp hmin θ (abs_le.mp hθ), isMaxOn_iff.mp hmax θ (abs_le.mp hθ)⟩

/-- The useful-law slope cost is twice continuously differentiable and its curvature is bounded
above and away from zero on every bounded chart. -/
theorem km4_compact_slope_curvature
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : PtNorm 1) (hg : IsTimeConstant P g) :
    ContDiff ℝ 2 (slopeCost g) ∧ ∀ A : ℝ, 0 ≤ A →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ θ : ℝ, |θ| ≤ A →
        c ≤ iteratedDeriv 2 (slopeCost g) θ ∧ iteratedDeriv 2 (slopeCost g) θ ≤ C := by
  obtain ⟨hSmooth, c, _C, hc, _hC, hlocal, _⟩ :=
    contDiff_two_slopeCost_of_useful F hU.exp_moment hU.atom_zero hU.atom_min P hP g hg
  have hrec (x : ℝ) (hx : 0 < x) : slopeCost g x = x * slopeCost g x⁻¹ := by
    simpa only [abs_of_pos hx, one_div] using
      slopeCost_eq_abs_mul_slopeCost_inv F P hP g hg hx.ne'
  exact ⟨hSmooth, km4_curvature_on_compact hSmooth hrec (slopeCost_neg F P hP g hg) hc
    (fun t ht => (hlocal t ht).1)⟩

end FPPFluctuations.Landscape.Lattice
