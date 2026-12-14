module

public import FPPFluctuations.Landscape.Main.Rank.Product.TailAverage
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
import FPPFluctuations.Landscape.Main.Rank.Product.Reveal
import FPPFluctuations.Curvature.Stability.Gauss.Cov.TwoSample
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Prod

/-! The two-copy form of the finite independent-coordinate covariance decomposition
from the pinned landscape draft, ls:519–529. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private theorem rank_integral_reveal_covariance_eq_half {N : ℕ} (μ : Measure (Fin N → ℝ))
    [IsProbabilityMeasure μ] (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {U V : (Fin N → ℝ) → ℝ} (hU : Measurable U) (hV : Measurable V) {c : ℝ}
    (hUb : ∀ w, |U w| ≤ c) (hVb : ∀ w, |V w| ≤ c) (n : Fin N) :
    (∫ w, cov[rankRevealAverage μ U n w, rankRevealAverage μ V n w; ρ] ∂μ) =
      (1 / 2) * ∫ w, (∫ p : ℝ × ℝ,
        (rankRevealAverage μ U n w p.1 - rankRevealAverage μ U n w p.2) *
        (rankRevealAverage μ V n w p.1 - rankRevealAverage μ V n w p.2) ∂(ρ.prod ρ)) ∂μ := by
  let F : (Fin N → ℝ) × (ℝ × ℝ) → ℝ := fun q =>
    (rankRevealAverage μ U n q.1 q.2.1 - rankRevealAverage μ U n q.1 q.2.2) *
    (rankRevealAverage μ V n q.1 q.2.1 - rankRevealAverage μ V n q.1 q.2.2)
  have hUm := rank_measurable_revealAverage μ hU n
  have hVm := rank_measurable_revealAverage μ hV n
  have hfirst : Measurable (fun q : (Fin N → ℝ) × (ℝ × ℝ) => (q.1, q.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hsecond : Measurable (fun q : (Fin N → ℝ) × (ℝ × ℝ) => (q.1, q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hFm : Measurable F :=
    ((hUm.comp hfirst).sub (hUm.comp hsecond)).mul
      ((hVm.comp hfirst).sub (hVm.comp hsecond))
  have hdiff {W : (Fin N → ℝ) → ℝ} (hWb : ∀ w, |W w| ≤ c)
      (w : Fin N → ℝ) (s t : ℝ) :
      |rankRevealAverage μ W n w s - rankRevealAverage μ W n w t| ≤ c + c :=
    calc
      _ ≤ |rankRevealAverage μ W n w s| + |rankRevealAverage μ W n w t| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (rankRevealAverage μ W n w s) 0 (rankRevealAverage μ W n w t)
      _ ≤ c + c := add_le_add
        (rank_abs_revealAverage_le μ hWb n w s) (rank_abs_revealAverage_le μ hWb n w t)
  have hFb (q : (Fin N → ℝ) × (ℝ × ℝ)) : |F q| ≤ (c + c) * (c + c) :=
    rank_abs_mul_le (hdiff hUb q.1 q.2.1 q.2.2) (hdiff hVb q.1 q.2.1 q.2.2)
  have hInt : Integrable F (μ.prod (ρ.prod ρ)) := rank_integrable_of_bounded hFm hFb
  have hpoint (w : Fin N → ℝ) :
      cov[rankRevealAverage μ U n w, rankRevealAverage μ V n w; ρ] =
        (1 / 2) * ∫ p, F (w, p) ∂(ρ.prod ρ) := by
    have hu : Measurable (rankRevealAverage μ U n w) :=
      hUm.comp (measurable_const.prodMk measurable_id)
    have hv : Measurable (rankRevealAverage μ V n w) :=
      hVm.comp (measurable_const.prodMk measurable_id)
    exact FPPCurvature.covariance_eq_half_integral_prod ρ _ _
      (rank_memLp_of_bounded hu (rank_abs_revealAverage_le μ hUb n w) 2)
      (rank_memLp_of_bounded hv (rank_abs_revealAverage_le μ hVb n w) 2)
  simp_rw [hpoint]
  exact hInt.integral_prod_left.integral_smul (1 / 2 : ℝ)

/-- Covariance from revealing the coordinates in order and taking two independent current values
at each stage. The two evaluations use the same revealed prefix. -/
theorem rank_covariance_reveal_sum {N : ℕ} (P : ProbabilityMeasure (Fin N → ℝ))
    (hP : iIndepFun (fun i w => w i) (P : Measure (Fin N → ℝ)))
    (U V : (Fin N → ℝ) → ℝ) (hU : Measurable U) (hV : Measurable V)
    (hbound : ∃ c : ℝ, ∀ w, |U w| ≤ c ∧ |V w| ≤ c) :
    let μ := (P : Measure (Fin N → ℝ))
    let μn := fun n : Fin N => μ.map (fun w => w n)
    cov[U, V; μ] =
      (1 / 2) * ∑ n : Fin N, ∫ w,
        (∫ p : ℝ × ℝ,
          (rankRevealAverage μ U n w p.1 - rankRevealAverage μ U n w p.2) *
          (rankRevealAverage μ V n w p.1 - rankRevealAverage μ V n w p.2)
          ∂((μn n).prod (μn n))) ∂μ := by
  dsimp only
  let μ := (P : Measure (Fin N → ℝ))
  let ν := fun n : Fin N => μ.map (fun w => w n)
  have hEval (n : Fin N) : AEMeasurable (fun w : Fin N → ℝ => w n) μ :=
    (measurable_pi_apply n).aemeasurable
  let (n : Fin N) : IsProbabilityMeasure (ν n) :=
    (Measure.isProbabilityMeasure_map_iff (hEval n)).mpr inferInstance
  have hPi : μ = Measure.pi ν := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map hEval).mp hP
    change μ.map id = Measure.pi ν at h
    simpa only [Measure.map_id] using h
  obtain ⟨c, hc⟩ := hbound
  have hUb (w : Fin N → ℝ) := (hc w).1
  have hVb (w : Fin N → ℝ) := (hc w).2
  have hsum : cov[U, V; μ] =
      ∑ n : Fin N, ∫ w, cov[rankRevealAverage μ U n w, rankRevealAverage μ V n w; ν n] ∂μ := by
    simpa only [← hPi] using rank_covariance_eq_sum_reveal_covariance ν hU hV hUb hVb
  rw [hsum]
  simp_rw [rank_integral_reveal_covariance_eq_half μ _ hU hV hUb hVb]
  rw [Finset.mul_sum]

end FPPFluctuations.Landscape.Rank
