module

public import FPPFluctuations.Landscape.Main.Rank.Product.TailAverage
public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Integral.Prod

/-! The covariance increments of the prefix averages telescope to the full covariance. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private noncomputable def rankPrefixMoment {N : ℕ} (P : Measure (Fin N → ℝ))
    (U V : (Fin N → ℝ) → ℝ) (k : ℕ) : ℝ :=
  ∫ w, rankPrefixAverage P U k w * rankPrefixAverage P V k w ∂P

private theorem rank_prefixMoment_zero {N : ℕ} (P : Measure (Fin N → ℝ))
    [IsProbabilityMeasure P] (U V : (Fin N → ℝ) → ℝ) :
    rankPrefixMoment P U V 0 = (∫ w, U w ∂P) * (∫ w, V w ∂P) := by
  simp [rankPrefixMoment, rankPrefixAverage]

private theorem rank_prefixMoment_full {N : ℕ} (P : Measure (Fin N → ℝ))
    [IsProbabilityMeasure P] (U V : (Fin N → ℝ) → ℝ) :
    rankPrefixMoment P U V N = ∫ w, U w * V w ∂P := by
  simp [rankPrefixMoment, rankPrefixAverage]

private theorem rank_prefixMoment_increment {N : ℕ} (ν : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] {U V : (Fin N → ℝ) → ℝ}
    (hU : Measurable U) (hV : Measurable V) {c : ℝ}
    (hUb : ∀ w, |U w| ≤ c) (hVb : ∀ w, |V w| ≤ c) (n : Fin N) :
    let P := Measure.pi ν
    (∫ w, cov[rankRevealAverage P U n w, rankRevealAverage P V n w; ν n] ∂P) =
      rankPrefixMoment P U V (n.val + 1) - rankPrefixMoment P U V n.val := by
  dsimp only
  let P := Measure.pi ν
  let F : (Fin N → ℝ) → ℝ := fun w =>
    rankPrefixAverage P U (n.val + 1) w * rankPrefixAverage P V (n.val + 1) w
  let G : (Fin N → ℝ) → ℝ := fun w =>
    rankPrefixAverage P U n.val w * rankPrefixAverage P V n.val w
  have hF : Measurable F :=
    (rank_measurable_prefixAverage P hU _).mul (rank_measurable_prefixAverage P hV _)
  have hG : Measurable G :=
    (rank_measurable_prefixAverage P hU _).mul (rank_measurable_prefixAverage P hV _)
  have hFb (w : Fin N → ℝ) : |F w| ≤ c * c :=
    rank_abs_mul_le (rank_abs_prefixAverage_le P hUb _ w) (rank_abs_prefixAverage_le P hVb _ w)
  have hGb (w : Fin N → ℝ) : |G w| ≤ c * c :=
    rank_abs_mul_le (rank_abs_prefixAverage_le P hUb _ w) (rank_abs_prefixAverage_le P hVb _ w)
  have hstage (w : Fin N → ℝ) :
      cov[rankRevealAverage P U n w, rankRevealAverage P V n w; ν n] =
        (∫ z, F (Function.update w n z) ∂(ν n)) - G w := by
    have hu : Measurable (rankRevealAverage P U n w) :=
      (rank_measurable_revealAverage P hU n).comp (measurable_const.prodMk measurable_id)
    have hv : Measurable (rankRevealAverage P V n w) :=
      (rank_measurable_revealAverage P hV n).comp (measurable_const.prodMk measurable_id)
    rw [covariance_eq_sub
      (rank_memLp_of_bounded hu (rank_abs_revealAverage_le P hUb n w) 2)
      (rank_memLp_of_bounded hv (rank_abs_revealAverage_le P hVb n w) 2),
      rank_integral_revealAverage ν n hU hUb w, rank_integral_revealAverage ν n hV hVb w]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simp only [Pi.mul_apply, rank_revealAverage_eq_prefixAverage, F, P]
  change (∫ w, cov[rankRevealAverage P U n w, rankRevealAverage P V n w; ν n] ∂P) =
    (∫ w, F w ∂P) - ∫ w, G w ∂P
  simp_rw [hstage]
  have hInt : Integrable (fun w => ∫ z, F (Function.update w n z) ∂(ν n)) P :=
    rank_integrable_of_bounded
      (rank_measurable_integral (ν n) (hF.comp (rank_measurable_update n)))
      (fun w => rank_abs_integral_le (ν n) (fun z => hFb (Function.update w n z)))
  rw [integral_sub hInt (rank_integrable_of_bounded hG hGb),
    rank_integral_resample_right ν n hF hFb]

/-- Covariance is the sum of the expected current-marginal covariances. -/
theorem rank_covariance_eq_sum_reveal_covariance {N : ℕ} (ν : Fin N → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] {U V : (Fin N → ℝ) → ℝ}
    (hU : Measurable U) (hV : Measurable V) {c : ℝ}
    (hUb : ∀ w, |U w| ≤ c) (hVb : ∀ w, |V w| ≤ c) :
    let P := Measure.pi ν
    cov[U, V; P] =
      ∑ n : Fin N, ∫ w, cov[rankRevealAverage P U n w, rankRevealAverage P V n w; ν n] ∂P := by
  dsimp only
  simp_rw [rank_prefixMoment_increment ν hU hV hUb hVb]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => rankPrefixMoment (Measure.pi ν) U V (k + 1) - rankPrefixMoment (Measure.pi ν) U V k),
    Finset.sum_range_sub, rank_prefixMoment_full, rank_prefixMoment_zero,
    covariance_eq_sub (rank_memLp_of_bounded hU hUb 2) (rank_memLp_of_bounded hV hVb 2)]
  rfl

end FPPFluctuations.Landscape.Rank
