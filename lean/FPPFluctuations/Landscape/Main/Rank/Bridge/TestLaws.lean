module

public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.IsLUB

/-! Measurability, order and height shifts for the full Brownian test (ls:252–257). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

/-- For a fixed profile and Brownian path, the site payoff is continuous in the site. -/
theorem rank_continuous_payoff_profile (lam nu : PositiveParameter) (h B : C(ℝ, ℝ)) :
    Continuous (fun x => rankPayoff lam nu (h x) x B) := by
  unfold rankPayoff
  apply ENNReal.continuous_ofReal.comp
  fun_prop

/-- For a fixed height and site, the payoff is measurable in the Brownian path. -/
theorem rank_measurable_payoff_path (lam nu : PositiveParameter) (v x : ℝ) :
    Measurable (rankPayoff lam nu v x) := by
  unfold rankPayoff
  exact (measurable_const.mul (((measurable_const.sub
    (ContinuousMap.measurable_eval x)).sub measurable_const).sub measurable_const)).exp.ennreal_ofReal

private theorem rank_iSup_payoff_rat (lam nu : PositiveParameter) (h B : C(ℝ, ℝ)) :
    (⨆ q : ℚ, rankPayoff lam nu (h q) q B) = ⨆ x : ℝ, rankPayoff lam nu (h x) x B := by
  let f : ℝ → ℝ≥0∞ := fun x => rankPayoff lam nu (h x) x B
  change (⨆ q : ℚ, f q) = ⨆ x : ℝ, f x
  rw [← iSup_range' f (fun q : ℚ => (q : ℝ))]
  exact Rat.denseRange_cast.ciSup (rank_continuous_payoff_profile lam nu h B)
    ⟨⊤, fun _ _ => le_top⟩

private theorem rank_measurable_joint_payoff_sup (lam nu : PositiveParameter) :
    Measurable (fun p : C(ℝ, ℝ) × C(ℝ, ℝ) =>
      ⨆ x : ℝ, rankPayoff lam nu (p.1 x) x p.2) := by
  simp_rw [← rank_iSup_payoff_rat lam nu]
  refine Measurable.iSup fun q => ?_
  unfold rankPayoff
  have he : Measurable (fun B : C(ℝ, ℝ) => B (q : ℝ)) :=
    ContinuousMap.measurable_eval (q : ℝ)
  exact (measurable_const.mul ((((he.comp measurable_fst).sub
    (he.comp measurable_snd)).sub measurable_const).sub measurable_const)).exp.ennreal_ofReal

theorem rank_measurable_profileTest (lam nu : PositiveParameter) :
    Measurable (rankProfileTest lam nu) := by
  unfold rankProfileTest
  exact measurable_const.mul ((rank_measurable_joint_payoff_sup lam nu).lintegral_prod_right'
    (ν := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))))

theorem rank_monotone_profileTest (lam nu : PositiveParameter) (h g : C(ℝ, ℝ))
    (hhg : ∀ x, h x ≤ g x) :
    rankProfileTest lam nu h ≤ rankProfileTest lam nu g := by
  unfold rankProfileTest
  refine mul_le_mul_right (lintegral_mono fun B => iSup_mono fun x => ?_) _
  unfold rankPayoff
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (add_pos lam.property nu.property).le
  exact sub_le_sub_right (sub_le_sub_right (sub_le_sub_right (hhg x) _) _) _

private theorem rank_payoff_add_height (lam nu : PositiveParameter) (v x b : ℝ) (B : C(ℝ, ℝ)) :
    rankPayoff lam nu (v + b) x B =
      ENNReal.ofReal (Real.exp ((lam.1 + nu.1) * b)) * rankPayoff lam nu v x B := by
  unfold rankPayoff
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

theorem rank_profileTest_add_const (lam nu : PositiveParameter) (h : C(ℝ, ℝ)) (b : ℝ) :
    rankProfileTest lam nu (h + ContinuousMap.const ℝ b) =
      ENNReal.ofReal (Real.exp ((lam.1 + nu.1) * b)) * rankProfileTest lam nu h := by
  unfold rankProfileTest
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, rank_payoff_add_height,
    ← ENNReal.mul_iSup]
  have hm : Measurable (fun B : C(ℝ, ℝ) => ⨆ x : ℝ, rankPayoff lam nu (h x) x B) := by
    simp_rw [← rank_iSup_payoff_rat lam nu]
    exact Measurable.iSup fun q => rank_measurable_payoff_path lam nu (h q) q
  rw [lintegral_const_mul _ hm, mul_left_comm]

end FPPFluctuations.Landscape.Rank
