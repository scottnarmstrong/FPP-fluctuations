module

public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
public import FPPFluctuations.Landscape.Main.Rank.Uniform.ContactDecay
import FPPFluctuations.Landscape.Main.Rank.Compare.LineDerivative
import FPPFluctuations.Landscape.Main.Rank.Bridge.Exhaustion
import FPPFluctuations.Landscape.Main.Rank.Bridge.TestLaws
import FPPFluctuations.Landscape.Main.Rank.Contact.LiftLog
import FPPFluctuations.Landscape.Main.Rank.Decay.GaussianDecay
import FPPFluctuations.Landscape.Main.Rank.Uniform.Uniform

/-! Passing the relative increment estimate from finite grids to the full
Brownian test, including for a zero reference increment (ls:499–502). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

/-- Difference of real-valued tests on the ordered pair of profiles. -/
noncomputable def rankCompareIncrement (a b : PositiveParameter) (g₀ g₁ : C(ℝ, ℝ)) : ℝ :=
  (rankProfileTest a b g₁).toReal - (rankProfileTest a b g₀).toReal

theorem rank_compare_barrier_upper {A γ m : ℝ} {h : C(ℝ, ℝ)}
    (hh : h ∈ rankBarrierClass A γ m) (y : ℝ) : h y ≤ A - (1 / A) * y ^ 2 := by
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  exact hh.1 y

theorem rank_compare_profile_increment_nonneg (a b : PositiveParameter)
    {g₀ g₁ : C(ℝ, ℝ)} (hle : ∀ y, g₀ y ≤ g₁ y)
    (M c : ℝ) (hc : 0 < c) (hu : ∀ y, g₁ y ≤ M - c * y ^ 2) :
    0 ≤ rankCompareIncrement a b g₀ g₁ :=
  sub_nonneg.mpr (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top (rank_profileTest_lt_top_of_upper_parabola a b M c hc g₁ hu).ne
      (rank_monotone_profileTest a b g₀ g₁ hle))
    (rank_profileTest_lt_top_of_upper_parabola a b M c hc g₁ hu).ne |>.mpr
      (rank_monotone_profileTest a b g₀ g₁ hle))

private theorem rank_compare_line_close {h g₀ g₁ : C(ℝ, ℝ)} {r t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hle : ∀ y, g₀ y ≤ g₁ y)
    (hc₀ : ∀ y, |g₀ y - h y| ≤ r) (hc₁ : ∀ y, |g₁ y - h y| ≤ r) (y : ℝ) :
    |(g₀ + t • (g₁ - g₀)) y - h y| ≤ r := by
  change |g₀ y + t * (g₁ y - g₀ y) - h y| ≤ r
  have ha := mul_nonneg ht.1 (sub_nonneg.mpr (hle y))
  have hb := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr (hle y))
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp (hc₀ y)).1, ha],
    by linarith only [(abs_le.mp (hc₁ y)).2, hb]⟩

private theorem rank_compare_pass_grid (lam nu alpha : PositiveParameter)
    {g₀ g₁ : C(ℝ, ℝ)} (hle : ∀ y, g₀ y ≤ g₁ y)
    (M c : ℝ) (hc : 0 < c) (hu : ∀ y, g₁ y ≤ M - c * y ^ 2)
    (v ε : ℝ) (J : ℕ → Finset ℝ) (hmono : Monotone J) (hfill : rankGridsFill J)
    (hgrid : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j : J n, g₀ j < g₁ j →
      |rankGridRatioProduct lam nu alpha (J n) (g₀ + t • (g₁ - g₀)) j - v| ≤ ε) :
    |rankCompareIncrement lam nu g₀ g₁ - v * rankCompareIncrement alpha alpha g₀ g₁| ≤
      ε * rankCompareIncrement alpha alpha g₀ g₁ := by
  have hlim (a b : PositiveParameter) (g : C(ℝ, ℝ)) (hg : ∀ y, g y ≤ M - c * y ^ 2) :
      Tendsto (fun n => (rankGridTest a b (J n) (fun j => g j)).toReal) atTop
        (𝓝 (rankProfileTest a b g).toReal) :=
    (ENNReal.continuousAt_toReal
      (rank_profileTest_lt_top_of_upper_parabola a b M c hc g hg).ne).tendsto.comp
      (rank_test_grid_exhaustion a b g J hmono hfill)
  have hdelta (a b : PositiveParameter) :=
    (hlim a b g₁ hu).sub (hlim a b g₀ fun y => (hle y).trans (hu y))
  refine le_of_tendsto_of_tendsto ((hdelta lam nu).sub ((hdelta alpha alpha).const_mul v)).abs
    ((hdelta alpha alpha).const_mul ε) ?_
  filter_upwards [hgrid] with n hn
  exact (rank_grid_increment_comparison lam nu alpha (J n) g₀ g₁ hle v ε hn).2

private theorem rank_compare_gaussian_bound {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d)
    (x : ℝ) : C * Real.exp (C * |x| - d * x ^ 2) ≤ C * Real.exp (C ^ 2 / (4 * d)) := by
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  have hsq : 0 ≤ d * (|x| - C / (2 * d)) ^ 2 := mul_nonneg hd.le (sq_nonneg _)
  have he : d * (|x| - C / (2 * d)) ^ 2 =
      d * x ^ 2 - C * |x| + C ^ 2 / (4 * d) := by
    calc
      _ = d * |x| ^ 2 - C * |x| + C ^ 2 / (4 * d) := by
        field_simp
        ring
      _ = _ := by rw [sq_abs]
  rw [he] at hsq
  linarith only [hsq]

/-- The factorized contact coefficient is uniformly bounded on the Hölder class. -/
theorem rank_compare_contact_bounded (lam nu alpha : PositiveParameter)
    (hal : alpha.1 < lam.1) (han : alpha.1 < nu.1)
    (A : Set.Ici (1 : ℝ)) (γ m : ℝ) :
    ∃ B ≥ (0 : ℝ), ∀ (h : C(ℝ, ℝ)) (hh : h ∈ rankBarrierClass A γ m) (x : ℝ),
      |rankContactRatioProduct lam nu alpha hal han A (1 / (A : ℝ))
        (one_div_pos.mpr (zero_lt_one.trans_le A.property)) h (rank_compare_barrier_upper hh) x| ≤ B := by
  have hc : 0 < 1 / (A : ℝ) := one_div_pos.mpr (zero_lt_one.trans_le A.property)
  obtain ⟨C, d, hC, hd, hdecay⟩ := rank_contactRatio_product_decay lam nu alpha hal han A _ hc
  refine ⟨C * Real.exp (C ^ 2 / (4 * d)), mul_nonneg hC.le (Real.exp_nonneg _), fun h hh x => ?_⟩
  have hb := hdecay h (rank_compare_barrier_upper hh) x
  change 0 ≤ rankContactRatioProduct lam nu alpha hal han A _ hc h _ x ∧
    rankContactRatioProduct lam nu alpha hal han A _ hc h _ x ≤ _ at hb
  rw [abs_of_nonneg hb.1]
  exact hb.2.trans (rank_compare_gaussian_bound hC.le hd x)

/-- Every fixed positive radius has a finite bound on the relative error, uniform in the profiles. -/
theorem rank_compare_error_bounded (lam nu alpha : PositiveParameter)
    (hal : alpha.1 < lam.1) (han : alpha.1 < nu.1)
    (A : Set.Ici (1 : ℝ)) (γ m : ℝ) (r : ℝ) :
    ∃ E ≥ (0 : ℝ), ∀ (h : C(ℝ, ℝ)) (hh : h ∈ rankBarrierClass A γ m)
      (x : ℝ) (g₀ g₁ : C(ℝ, ℝ)), (∀ y, g₀ y ≤ g₁ y) →
      (∀ y, |g₀ y - h y| ≤ r) → (∀ y, |g₁ y - h y| ≤ r) →
      let v := rankContactRatioProduct lam nu alpha hal han A (1 / (A : ℝ))
        (one_div_pos.mpr (zero_lt_one.trans_le A.property)) h (rank_compare_barrier_upper hh) x
      |rankCompareIncrement lam nu g₀ g₁ - v * rankCompareIncrement alpha alpha g₀ g₁| ≤
        E * rankCompareIncrement alpha alpha g₀ g₁ := by
  let c : ℝ := 1 / (A : ℝ)
  have hc : 0 < c := one_div_pos.mpr (zero_lt_one.trans_le A.property)
  obtain ⟨C, d, hC, hd, hdecay⟩ := rank_gridDerivativeRatio_decay lam nu alpha hal han (A + r) c hc
  obtain ⟨B, hB, hb⟩ := rank_compare_contact_bounded lam nu alpha hal han A γ m
  let K := C * Real.exp (C ^ 2 / (4 * d))
  refine ⟨K + B, add_nonneg (mul_nonneg hC.le (Real.exp_nonneg _)) hB, ?_⟩
  intro h hh x g₀ g₁ hle hc₀ hc₁
  dsimp only
  obtain ⟨J, hmono, hfill⟩ := rank_contact_exists_mono_filling
  have hu (g : C(ℝ, ℝ)) (hg : ∀ y, |g y - h y| ≤ r) (y : ℝ) :
      g y ≤ A + r - c * y ^ 2 := by
    have hh' : h y ≤ A - c * y ^ 2 := rank_compare_barrier_upper hh y
    linarith only [hh', (le_abs_self (g y - h y)).trans (hg y)]
  apply rank_compare_pass_grid lam nu alpha hle _ c hc (hu g₁ hc₁) _ _ J hmono hfill
  refine Eventually.of_forall fun n t ht j _ => ?_
  let g := g₀ + t • (g₁ - g₀)
  have hq := hdecay (J n) (fun j => g j) j
    (fun k => hu g (rank_compare_line_close ht hle hc₀ hc₁) k)
  change 0 ≤ rankGridRatioProduct lam nu alpha (J n) g j ∧
    rankGridRatioProduct lam nu alpha (J n) g j ≤ _ at hq
  refine (abs_sub _ _).trans (add_le_add ?_ (hb h hh x))
  rw [abs_of_nonneg hq.1]
  exact hq.2.trans (rank_compare_gaussian_bound hC.le hd j)

/-- Any positive relative error is valid throughout a sufficiently small radius range. -/
theorem rank_compare_error_small (lam nu alpha : PositiveParameter)
    (hal : alpha.1 < lam.1) (han : alpha.1 < nu.1)
    (A : Set.Ici (1 : ℝ)) (γ m : ℝ) (hγ : 0 < γ) (ε : ℝ) (hε : 0 < ε) :
    ∃ r₀ > (0 : ℝ), ∀ r ≤ r₀, ∀ (h : C(ℝ, ℝ)) (hh : h ∈ rankBarrierClass A γ m)
      (x : ℝ) (g₀ g₁ : C(ℝ, ℝ)), (∀ y, g₀ y ≤ g₁ y) →
      (∀ y, r < |y - x| → g₀ y = g₁ y) →
      (∀ y, |g₀ y - h y| ≤ r) → (∀ y, |g₁ y - h y| ≤ r) →
      let v := rankContactRatioProduct lam nu alpha hal han A (1 / (A : ℝ))
        (one_div_pos.mpr (zero_lt_one.trans_le A.property)) h (rank_compare_barrier_upper hh) x
      |rankCompareIncrement lam nu g₀ g₁ - v * rankCompareIncrement alpha alpha g₀ g₁| ≤
        ε * rankCompareIncrement alpha alpha g₀ g₁ := by
  obtain ⟨r₀, hr₀, R, _, δ, hδ, hcmp⟩ :=
    rank_gridDerivativeRatio_uniform lam nu alpha hal han A γ m hγ ε hε
  refine ⟨r₀, hr₀, fun r hr h hh x g₀ g₁ hle hloc hc₀ hc₁ => ?_⟩
  obtain ⟨J, hmono, hfill⟩ := rank_contact_exists_mono_filling
  let c : ℝ := 1 / (A : ℝ)
  have hc : 0 < c := one_div_pos.mpr (zero_lt_one.trans_le A.property)
  have hu (y : ℝ) : g₁ y ≤ A + r - c * y ^ 2 := by
    have hh' : h y ≤ A - c * y ^ 2 := rank_compare_barrier_upper hh y
    linarith only [hh', (le_abs_self (g₁ y - h y)).trans (hc₁ y)]
  apply rank_compare_pass_grid lam nu alpha hle (A + r) c hc hu _ _ J hmono hfill
  filter_upwards [hfill R δ hδ] with n hn t ht j hj
  have hsite : |(j : ℝ) - x| ≤ r :=
    le_of_not_gt fun hfar => hj.ne (hloc j hfar)
  exact hcmp h hh x _ (J n) j
    (fun y => (rank_compare_line_close ht hle hc₀ hc₁ y).trans hr) (hsite.trans hr) hn

end FPPFluctuations.Landscape.Rank
