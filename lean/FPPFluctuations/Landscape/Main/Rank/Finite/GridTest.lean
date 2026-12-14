module

public import KPZDirectedLandscape.Brownian.Glue.Law
import KPZDirectedLandscape.Brownian.Fdd.Increment
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The finite-grid transform and its finiteness for positive parameters. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

abbrev PositiveParameter := Set.Ioi (0 : ℝ)

/-- The drift-corrected exponential payoff at a single site. -/
noncomputable def rankPayoff (lam nu : PositiveParameter) (v x : ℝ) (B : C(ℝ, ℝ)) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((lam.1 + nu.1) *
    (v - B x - 2 * lam.1 * max (-x) 0 - 2 * nu.1 * max x 0)))

/-- The Brownian transform restricted to the sites of a finite grid. -/
noncomputable def rankGridTest (lam nu : PositiveParameter) (J : Finset ℝ) (g : J → ℝ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (1 / (lam.1 + nu.1)) *
    ∫⁻ B, ⨆ x : J, rankPayoff lam nu (g x) x B ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))

/-- The grids have vanishing mesh on every compact interval, ls:475. -/
def rankGridsFill (J : ℕ → Finset ℝ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ y ∈ Icc (-R) R, ∃ j ∈ J n, |j - y| < ε

private theorem measurable_rankPayoff (lam nu : PositiveParameter) (v x : ℝ) :
    Measurable (rankPayoff lam nu v x) := by
  unfold rankPayoff
  exact (measurable_const.mul (((measurable_const.sub
    (ContinuousMap.measurable_eval x)).sub measurable_const).sub measurable_const)).exp.ennreal_ofReal

private theorem integrable_rankPayoff (lam nu : PositiveParameter) (v x : ℝ) :
    Integrable (fun B : C(ℝ, ℝ) => Real.exp ((lam.1 + nu.1) *
      (v - B x - 2 * lam.1 * max (-x) 0 - 2 * nu.1 * max x 0)))
      (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
  let c := lam.1 + nu.1
  let a := v - 2 * lam.1 * max (-x) 0 - 2 * nu.1 * max x 0
  have hW := Brownian.is_two_sided_brownian_brownianLaw 2 0
  have hX := Brownian.hasLaw_increment hW 0 x
  have hG : Integrable (fun y : ℝ => Real.exp (-c * y))
      (gaussianReal (0 * (x - 0)) (2 * Real.toNNReal |x - 0|)) :=
    integrable_exp_mul_gaussianReal _
  rw [← hX.map_eq] at hG
  have hI := hG.comp_aemeasurable hX.aemeasurable
  refine (hI.const_mul (Real.exp (c * a))).congr ?_
  filter_upwards [hW.1] with B hB
  change Real.exp (c * a) * Real.exp (-c * (B x - B 0)) = _
  rw [hB, sub_zero, ← Real.exp_add]
  congr 1
  dsimp [c, a]
  ring

theorem rank_gridTest_lt_top (lam nu : PositiveParameter) (J : Finset ℝ) (g : J → ℝ) :
    rankGridTest lam nu J g < ⊤ := by
  classical
  have hbound (B : C(ℝ, ℝ)) :
      (⨆ x : J, rankPayoff lam nu (g x) x B) ≤ ∑ x : J, rankPayoff lam nu (g x) x B := by
    refine iSup_le fun x => ?_
    exact Finset.single_le_sum (f := fun y : J => rankPayoff lam nu (g y) y B)
      (fun _ _ => zero_le)
      (Finset.mem_univ x)
  have hfinite (x : J) :
      (∫⁻ B, rankPayoff lam nu (g x) x B ∂
        (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))) < ⊤ :=
    (integrable_rankPayoff lam nu (g x) x).lintegral_lt_top
  unfold rankGridTest
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((lintegral_mono hbound).trans_lt ?_)
  rw [lintegral_finsetSum _ (fun x _ => measurable_rankPayoff lam nu (g x) x)]
  exact ENNReal.sum_lt_top.mpr fun x _ => hfinite x

end FPPFluctuations.Landscape.Rank
