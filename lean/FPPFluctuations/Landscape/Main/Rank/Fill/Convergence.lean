module

public import FPPFluctuations.Landscape.Main.Rank.Lift.Side
public import FPPFluctuations.Landscape.Main.Rank.Finite.GridTest
import FPPFluctuations.Landscape.Main.Rank.Fill.GridCrossing
import FPPFluctuations.Landscape.Main.Rank.Lift.PositiveSurvival
import FPPFluctuations.Landscape.Prereq.Brownian.Contact.Atomless
import FPPFluctuations.Landscape.Prereq.Brownian.Tail.Sublinear
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Moving-grid side survival converges at positive lifts (ls:475).
Compact-window atomlessness excludes a contact without a strict crossing. -/

public section

open Filter MeasureTheory ProbabilityTheory Set FPPFluctuations.Landscape.Brownian
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private def fillWindow (n : ℕ) : Set ℝ :=
  Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)

private theorem fill_window_left_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity

private theorem fill_window_endpoints_le (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact (div_le_one (by positivity)).mpr (by linarith) |>.trans (by linarith)

private theorem fill_exists_mem_window {t : ℝ} (ht : 0 < t) : ∃ n, t ∈ fillWindow n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / t) t)
  have hleft := (le_max_left (1 / t) t).trans hn.le
  have hright := (le_max_right (1 / t) t).trans hn.le
  refine ⟨n, ?_, by linarith only [hright]⟩
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  have hmul := (div_le_iff₀ ht).mp hleft
  linarith only [hmul, ht]

private def fillProfileEvent (side : ContactSide) (nu : PositiveParameter)
    (a : ℝ) (h : C(ℝ, ℝ)) (v : ℝ) : Set C(ℝ, ℝ) :=
  {B | ∀ t > 0, 0 < rankFillGap side nu a h v B t}

private theorem fill_measurable_profileEvent (side : ContactSide) (nu : PositiveParameter)
    (a : ℝ) (h : C(ℝ, ℝ)) (v : ℝ) :
    MeasurableSet (fillProfileEvent side nu a h v) := by
  have heq : fillProfileEvent side nu a h v =
      ⋂ n : ℕ, {B | MapsTo (rankFillGap side nu a h v B) (fillWindow n) (Ioi 0)} := by
    ext B
    rw [mem_iInter]
    constructor
    · intro havoid n t ht
      exact havoid t ((fill_window_left_pos n).trans_le ht.1)
    · intro havoid t ht
      obtain ⟨n, hn⟩ := fill_exists_mem_window ht
      exact havoid n hn
  rw [heq]
  refine MeasurableSet.iInter fun n => ?_
  exact ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Ioi).preimage
    (rank_fillGap_continuous_path side nu a h v)).measurableSet

private theorem fill_measureReal_profileEvent (side : ContactSide) (nu : PositiveParameter)
    (a : ℝ) (h : C(ℝ, ℝ)) (v : ℝ) :
    rankProfileSide side nu a h v = Real.exp (nu.1 * v) *
      (brownianLaw 2 0 : Measure C(ℝ, ℝ)).real (fillProfileEvent side nu a h v) := by
  unfold rankProfileSide
  congr 2
  ext B
  simp only [fillProfileEvent, Set.mem_ofPred_eq, rank_fillGap_apply, sub_pos]

private def fillZeroMinimum (side : ContactSide) (nu : PositiveParameter)
    (a : ℝ) (h : C(ℝ, ℝ)) (v : ℝ) (n : ℕ) : Set C(ℝ, ℝ) :=
  {B | IsLeast (rankFillGap side nu a h v B '' fillWindow n) 0}

private theorem fill_measure_zeroMinimum (side : ContactSide) (nu : PositiveParameter)
    (a : ℝ) (h : C(ℝ, ℝ)) (v : ℝ) (n : ℕ) :
    (brownianLaw 2 0 : Measure C(ℝ, ℝ)) (fillZeroMinimum side nu a h v n) = 0 := by
  let barrier : C(ℝ, ℝ) := -rankFillGap side nu a h v 0
  have hgap (B : C(ℝ, ℝ)) : (fun t => B t - barrier t) = rankFillGap side nu a h v B := by
    funext t
    simp only [barrier, ContinuousMap.neg_apply, rank_fillGap_apply,
      ContinuousMap.zero_apply, add_zero]
    ring
  simpa only [hgap, fillZeroMinimum, fillWindow] using
    measure_barrier_min_eq_zero (is_two_sided_brownian_brownianLaw 2 0)
      (fill_window_left_pos n) (fill_window_endpoints_le n) barrier 0

private theorem fill_ae_avoid_or_cross (side : ContactSide) (nu : PositiveParameter)
    (a : ℝ) (h : C(ℝ, ℝ)) (v : ℝ) :
    ∀ᵐ B ∂(brownianLaw 2 0 : Measure C(ℝ, ℝ)),
      B ∈ fillProfileEvent side nu a h v ∨ ∃ t > 0, rankFillGap side nu a h v B t < 0 := by
  let E := ⋃ n : ℕ, fillZeroMinimum side nu a h v n
  have hE : (brownianLaw 2 0 : Measure C(ℝ, ℝ)) E = 0 :=
    measure_iUnion_null_iff.mpr (fill_measure_zeroMinimum side nu a h v)
  have hAE : ∀ᵐ B ∂(brownianLaw 2 0 : Measure C(ℝ, ℝ)), B ∉ E :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hE)
  filter_upwards [hAE] with B hB
  by_contra! hbad
  have hnot : ¬ ∀ t > 0, 0 < rankFillGap side nu a h v B t := hbad.1
  push Not at hnot
  obtain ⟨t, ht, hzero⟩ := hnot
  obtain ⟨n, hn⟩ := fill_exists_mem_window ht
  apply hB (mem_iUnion.mpr ⟨n, ?_⟩)
  refine ⟨⟨t, hn, hzero.antisymm (hbad.2 t ht)⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hbad.2 s ((fill_window_left_pos n).trans_le hs.1)

private theorem fill_tendsto_measureReal {μ : Measure C(ℝ, ℝ)} [IsFiniteMeasure μ]
    {E : ℕ → Set C(ℝ, ℝ)} {A : Set C(ℝ, ℝ)} (hE : ∀ n, MeasurableSet (E n))
    (hA : MeasurableSet A)
    (hlim : ∀ᵐ B ∂μ, ∀ᶠ n in atTop, B ∈ E n ↔ B ∈ A) :
    Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real A)) := by
  let F (n : ℕ) : C(ℝ, ℝ) → ℝ := (E n).indicator 1
  let f : C(ℝ, ℝ) → ℝ := A.indicator 1
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μ :=
    Eventually.of_forall fun n => (measurable_const.indicator (hE n)).aestronglyMeasurable
  have hbound : ∀ᶠ n in atTop, ∀ᵐ B ∂μ, ‖F n B‖ ≤ 1 := by
    apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro B
    by_cases hmem : B ∈ E n
    · simp [F, indicator_of_mem hmem]
    · simp [F, indicator_of_notMem hmem]
  have hpoint : ∀ᵐ B ∂μ, Tendsto (fun n => F n B) atTop (𝓝 (f B)) := by
    filter_upwards [hlim] with B hB
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hB] with n hn
    by_cases hmem : B ∈ A
    · simp only [F, f, indicator_of_mem hmem, indicator_of_mem (hn.mpr hmem)]
    · simp only [F, f, indicator_of_notMem hmem, indicator_of_notMem (hn.not.mpr hmem)]
  simpa only [F, f, integral_indicator_one (hE _), integral_indicator_one hA] using
    tendsto_integral_filter_of_dominated_convergence (fun _ : C(ℝ, ℝ) => 1)
      hmeas hbound (integrable_const 1) hpoint

/-- At every positive lift the continuous side factor is positive and is the limit
of the moving-grid side factors under a common parabolic upper bound (ls:475). -/
theorem rank_tendsto_gridSide_of_filling (side : ContactSide) (nu : PositiveParameter)
    (M c : ℝ) (hc : 0 < c) (J : ℕ → Finset ℝ) (hJ : rankGridsFill J)
    (g : ℕ → C(ℝ, ℝ)) (h : C(ℝ, ℝ)) (hg : Tendsto g atTop (𝓝 h))
    (hupper : ∀ n y, g n y ≤ M - c * y ^ 2) (x : ℕ → ℝ) (a : ℝ)
    (hx : Tendsto x atTop (𝓝 a)) (z : ℕ → ℝ) (v : ℝ) (hz : Tendsto z atTop (𝓝 v))
    (hv : h a < v) :
    0 < rankProfileSide side nu a h v ∧
      Tendsto (fun n => rankGridSide side nu (x n) (J n) (fun j => g n j) (z n))
        atTop (𝓝 (rankProfileSide side nu a h v)) := by
  refine ⟨rank_profileSide_pos_of_lift side nu M c hc h
    (rank_fill_limit_envelope hg hupper) a v hv, ?_⟩
  let μ : Measure C(ℝ, ℝ) := brownianLaw 2 0
  let E (n : ℕ) := rankFillGridEvent side nu (x n) (J n) (g n) (z n)
  let A := fillProfileEvent side nu a h v
  have hW := is_two_sided_brownian_brownianLaw 2 0
  have hmem : ∀ᵐ B ∂μ, ∀ᶠ n in atTop, B ∈ E n ↔ B ∈ A := by
    filter_upwards [hW.1, ae_tendsto_sublinear hW, fill_ae_avoid_or_cross side nu a h v]
      with B hB0 hsub hcases
    rcases hcases with havoid | ⟨t, ht, hcross⟩
    · have hB : Tendsto (fun s : ℝ => B s / |s|) atTop (𝓝 0) := by
        simpa only [zero_mul, sub_zero] using hsub.1
      filter_upwards [rank_fill_eventually_gap_pos side nu hc hg hupper hx hz hv B hB0 hB havoid]
        with n hn
      exact iff_of_true (rank_fill_mem_gridEvent_of_pos side nu (x n) (J n) (g n) (z n) B hn)
        havoid
    · have hfail : B ∉ A := fun havoid => hcross.not_gt (havoid t ht)
      filter_upwards [rank_fill_eventually_not_gridEvent side nu hJ hg hx hz B ht hcross]
        with n hn
      exact iff_of_false hn hfail
  have hprob := fill_tendsto_measureReal (μ := μ)
    (fun n => rank_fill_measurable_gridEvent side nu (x n) (J n) (g n) (z n))
    (fill_measurable_profileEvent side nu a h v) hmem
  have hexp : Tendsto (fun n => Real.exp (nu.1 * z n)) atTop (𝓝 (Real.exp (nu.1 * v))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hz)
  rw [fill_measureReal_profileEvent]
  exact hexp.mul hprob

end FPPFluctuations.Landscape.Rank
