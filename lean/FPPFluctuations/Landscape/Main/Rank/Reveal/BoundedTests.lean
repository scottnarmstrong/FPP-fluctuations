module

public import FPPFluctuations.Landscape.Main.Rank.Bridge.Profile
public import FPPFluctuations.Landscape.Main.Rank.Product.TailAverage
import FPPFluctuations.Landscape.Main.Rank.Bridge.Exhaustion
import FPPFluctuations.Landscape.Main.Rank.Bridge.TestLaws

/-! Bounded real profile tests and the increments of their prefix averages (ls:513–529). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

theorem rank_reveal_real_test_measurable {Ω : Type*} [MeasurableSpace Ω]
    {G : Ω → C(ℝ, ℝ)} (hG : Measurable G) (a b : PositiveParameter) :
    Measurable (fun w => (rankProfileTest a b (G w)).toReal) :=
  (rank_measurable_profileTest a b).ennreal_toReal.comp hG

/-- All profiles in the amplitude tube can be compared with the same upper parabola. -/
theorem rank_reveal_real_test_bounded {Ω : Type*}
    (a b : PositiveParameter) {A γ m r : ℝ} (hA : 1 ≤ A)
    {h : C(ℝ, ℝ)} (hh : h ∈ rankBarrierClass A γ m)
    {G : Ω → C(ℝ, ℝ)} (hclose : ∀ w y, |G w y - h y| ≤ r) :
    ∃ B : ℝ, ∀ w, |(rankProfileTest a b (G w)).toReal| ≤ B := by
  let g : C(ℝ, ℝ) := ⟨fun y => A + r - (1 / A) * y ^ 2, by fun_prop⟩
  have hg (w : Ω) (y : ℝ) : G w y ≤ g y := by
    have hu := hh.1 y
    have hd := (abs_le.mp (hclose w y)).2
    change G w y ≤ A + r - (1 / A) * y ^ 2
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    linarith
  have hfinite := rank_profileTest_lt_top_of_upper_parabola a b (A + r) (1 / A)
    (one_div_pos.mpr (zero_lt_one.trans_le hA)) g (fun _ => le_rfl)
  exact ⟨(rankProfileTest a b g).toReal, fun w => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hfinite.ne (rank_monotone_profileTest a b (G w) g
      (hg w))⟩

/-- One complete input, formed by joining a fixed prefix, a current value, and a common tail. -/
@[expose] def rankRevealInput {N : ℕ} (n : Fin N) (w : Fin N → ℝ)
    (s : ℝ) (v : Fin N → ℝ) : Fin N → ℝ :=
  fun i => if i < n then w i else if i = n then s else v i

theorem rank_reveal_input_measurable {N : ℕ} (n : Fin N) (w : Fin N → ℝ) (s : ℝ) :
    Measurable (rankRevealInput n w s) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i < n
  · simpa only [rankRevealInput, ite_eq_left hi] using (measurable_const (a := w i))
  · by_cases he : i = n
    · simpa only [rankRevealInput, ite_eq_right hi, ite_eq_left he] using (measurable_const (a := s))
    · simpa only [rankRevealInput, ite_eq_right hi, ite_eq_right he] using (measurable_pi_apply i)

theorem rank_reveal_input_mono {N : ℕ} (n : Fin N) (w v : Fin N → ℝ)
    {s t : ℝ} (hst : s ≤ t) : rankRevealInput n w s v ≤ rankRevealInput n w t v := by
  intro i
  by_cases hi : i < n
  · simp only [rankRevealInput, ite_eq_left hi, le_rfl]
  · by_cases he : i = n
    · simpa only [rankRevealInput, ite_eq_right hi, ite_eq_left he] using hst
    · simp only [rankRevealInput, ite_eq_right hi, ite_eq_right he, le_rfl]

theorem rank_reveal_input_eq_off {N : ℕ} (n : Fin N) (w v : Fin N → ℝ)
    (s t : ℝ) {i : Fin N} (hi : i ≠ n) :
    rankRevealInput n w s v i = rankRevealInput n w t v i := by
  simp only [rankRevealInput, ite_eq_right hi]

/-- Difference of two prefix averages with a common revealed prefix. -/
@[expose] noncomputable def rankRevealIncrement {N : ℕ} (μ : Measure (Fin N → ℝ))
    (U : (Fin N → ℝ) → ℝ) (n : Fin N) (w : Fin N → ℝ) (s t : ℝ) : ℝ :=
  rankRevealAverage μ U n w s - rankRevealAverage μ U n w t

theorem rank_reveal_increment_swap {N : ℕ} (μ : Measure (Fin N → ℝ))
    (U : (Fin N → ℝ) → ℝ) (n : Fin N) (w : Fin N → ℝ) (s t : ℝ) :
    rankRevealIncrement μ U n w s t = -rankRevealIncrement μ U n w t s := by
  simp only [rankRevealIncrement, neg_sub]

theorem rank_reveal_increment_eq_integral {N : ℕ} (μ : Measure (Fin N → ℝ))
    [IsFiniteMeasure μ] {U : (Fin N → ℝ) → ℝ}
    (hU : Measurable U) {B : ℝ} (hUb : ∀ w, |U w| ≤ B)
    (n : Fin N) (w : Fin N → ℝ) (s t : ℝ) :
    rankRevealIncrement μ U n w s t =
      ∫ v, (U (rankRevealInput n w s v) - U (rankRevealInput n w t v)) ∂μ := by
  have hi (x : ℝ) : Integrable (fun v => U (rankRevealInput n w x v)) μ :=
    rank_integrable_of_bounded (hU.comp (rank_reveal_input_measurable n w x))
      (fun v => hUb (rankRevealInput n w x v))
  exact (integral_sub (hi s) (hi t)).symm

theorem rank_reveal_increment_measurable {N : ℕ} (μ : Measure (Fin N → ℝ)) [SFinite μ]
    {U : (Fin N → ℝ) → ℝ} (hU : Measurable U) (n : Fin N) :
    Measurable (fun q : (Fin N → ℝ) × (ℝ × ℝ) =>
      rankRevealIncrement μ U n q.1 q.2.1 q.2.2) := by
  have hu := rank_measurable_revealAverage μ hU n
  exact (hu.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
    (hu.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem rank_reveal_increment_bound {N : ℕ} (μ : Measure (Fin N → ℝ)) [IsProbabilityMeasure μ]
    {U : (Fin N → ℝ) → ℝ} {B : ℝ} (hU : ∀ w, |U w| ≤ B)
    (n : Fin N) (w : Fin N → ℝ) (s t : ℝ) :
    |rankRevealIncrement μ U n w s t| ≤ B + B := by
  calc
    _ ≤ |rankRevealAverage μ U n w s| + |rankRevealAverage μ U n w t| := by
      simpa only [rankRevealIncrement, sub_zero, zero_sub, abs_neg] using
        abs_sub_le (rankRevealAverage μ U n w s) 0 (rankRevealAverage μ U n w t)
    _ ≤ _ := add_le_add (rank_abs_revealAverage_le μ hU n w s)
      (rank_abs_revealAverage_le μ hU n w t)

end FPPFluctuations.Landscape.Rank
