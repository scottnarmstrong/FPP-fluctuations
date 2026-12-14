module

public import FPPFluctuations.Landscape.Main.Rank.Covariation.Comparison
public import Mathlib.Topology.ContinuousMap.Compact
import FPPFluctuations.Landscape.Main.Rank.Covariation.Maximal
import FPPFluctuations.Landscape.Main.Rank.Partition.InMeasure
import FPPFluctuations.Landscape.Main.Rank.Square.SquareEnergy
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Compact-uniform limits of clipped left-point sums (ls:616). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

omit [IsProbabilityMeasure P] in
private theorem clipped_transform_memLp_eval
    (hX : Martingale X ℱ P) (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hmax : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X t w|) 4 P)
    {n : ℕ} {u : Fin (n + 1) → ℝ≥0} (hu : Monotone u) (hub : ∀ i, u i ≤ T) (t : ℝ≥0) :
    MemLp (fun w => rankClippedTransform u (fun s => X s w) t) 2 P := by
  simp_rw [rank_clipped_transform_eq_sum_cut hu]
  apply memLp_finsetSum
  intro i _
  exact rank_square_memLp_mul (rank_square_memLp_eval hX hcont hmax ((min_le_right _ _).trans (hub _)))
    ((rank_square_memLp_eval hX hcont hmax ((min_le_right _ _).trans (hub _))).sub
      (rank_square_memLp_eval hX hcont hmax ((min_le_right _ _).trans (hub _))))

omit [IsProbabilityMeasure P] in
private theorem clipped_transform_path_memLp [CompactSpace (Icc (0 : ℝ≥0) T)]
    (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hmax : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X t w|) 4 P)
    {n : ℕ} {u : Fin (n + 1) → ℝ≥0} (hu : Monotone u) (hub : ∀ i, u i ≤ T)
    {F : Ω → C(Icc (0 : ℝ≥0) T, ℝ)} (hF : Measurable F)
    (heq : ∀ᵐ w ∂P, ∀ t : Icc (0 : ℝ≥0) T, F w t = rankClippedTransform u (fun s => X s w) t) :
    MemLp F 2 P := by
  let A (w : Ω) : ℝ := ⨆ s : Icc (0 : ℝ≥0) T, |X s w|
  have hA : MemLp (fun w => A w ^ 2) 2 P := by
    simpa only [pow_two] using rank_square_memLp_mul hmax hmax
  refine hA.of_le_mul (c := 2 * (n : ℝ)) hF.aestronglyMeasurable ?_
  filter_upwards [hcont, heq] with w hw hwF
  have hn : 0 ≤ A w := (abs_nonneg _).trans (rank_square_abs_le_max w hw bot_le)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply (ContinuousMap.norm_le (F w) (by positivity)).mpr
  intro t
  rw [hwF t, rank_clipped_transform_eq_sum_cut hu]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, 2 * A w ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hleft := rank_square_abs_le_max w hw ((min_le_right (t : ℝ≥0) _).trans (hub i.castSucc))
      have hright : |X (min t (u i.succ)) w - X (min t (u i.castSucc)) w| ≤ 2 * A w :=
        (abs_sub _ _).trans (by
          linarith only [rank_square_abs_le_max w hw ((min_le_right (t : ℝ≥0) _).trans (hub i.succ)),
            rank_square_abs_le_max w hw ((min_le_right (t : ℝ≥0) _).trans (hub i.castSucc))])
      exact (mul_le_mul hleft hright (abs_nonneg _) hn).trans_eq (by ring)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem cut_interval_partitions {k : ℕ → ℕ} {u : ∀ n : ℕ, Fin (k n + 2) → ℝ≥0}
    (hu : RankIntervalPartitions 0 T k u) {t : ℝ≥0} (ht : t ≤ T) :
    RankIntervalPartitions 0 t k (fun n i => min t (u n i)) := by
  refine ⟨fun n => ⟨fun i j hij => min_le_min_left _ ((hu.1 n).1 hij), ?_, ?_⟩, ?_⟩
  · change min t (u n 0) = 0
    rw [(hu.1 n).2.1, min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le)]
  · change min t (u n (Fin.last (k n + 1))) = t
    rw [(hu.1 n).2.2, min_eq_left ht]
  · intro ε hε
    filter_upwards [hu.2 ε hε] with n hn i
    have hab := (hu.1 n).1 (Fin.castSucc_le_succ i)
    rcases le_total (u n i.castSucc) t with ha | ha
    · rw [min_eq_right ha]
      exact (sub_le_sub_right (NNReal.coe_le_coe.mpr (min_le_right _ _)) _).trans (hn i)
    · rw [min_eq_left ha, min_eq_left (ha.trans hab), sub_self]
      exact hε.le

omit [IsProbabilityMeasure P] in
private theorem tendstoInMeasure_zero_of_integral_sq {f : ℕ → Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 P)
    (h : Tendsto (fun n => ∫ w, f n w ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop 0 := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  simp only [sub_zero, rank_square_norm_two (hf _)]
  simpa only [Real.sqrt_zero, ENNReal.ofReal_zero, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp h)

/-- A sequence of fine grids defines a limit in the compact maximum norm, and every
vanishing-mesh sequence up to any time in the interval gives the same evaluation. -/
theorem rank_exists_compact_transform_limit
    (hX : Martingale X ℱ P) (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hmax : ∀ H : ℝ≥0, MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) H, |X t w|) 4 P)
    {k : ℕ → ℕ} {u : ∀ n : ℕ, Fin (k n + 2) → ℝ≥0}
    (hu : RankIntervalPartitions 0 T k u) :
    ∃ L : Ω → C(Icc (0 : ℝ≥0) T, ℝ), (∀ t, AEMeasurable (fun w => L w t) P) ∧
      ∀ (t : Icc (0 : ℝ≥0) T) (π : ∀ n : ℕ, Fin (n + 2) → ℝ≥0),
        RankTimePartitions t π →
        TendstoInMeasure P (fun n w => rankClippedTransform (π n) (fun s => X s w) t)
          atTop (fun w => L w t) := by
  classical
  let _ : CompactSpace (Icc (0 : ℝ≥0) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨bad, hbad, hmeas, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hcont)
  have hcGood (w : Ω) (h : w ∉ bad) : Continuous (fun t => X t w) :=
    not_not.mp (fun hc => h (hbad hc))
  let F (n : ℕ) (w : Ω) : C(Icc (0 : ℝ≥0) T, ℝ) :=
    if h : w ∉ bad then
      ⟨fun t => rankClippedTransform (u n) (fun s => X s w) t,
        (rank_clipped_transform_continuous (u n) (hcGood w h)).comp continuous_subtype_val⟩
    else 0
  have hgood : ∀ᵐ w ∂P, w ∉ bad := compl_mem_ae_iff.mpr hnull
  have hF (n : ℕ) : ∀ᵐ w ∂P, ∀ t : Icc (0 : ℝ≥0) T,
      F n w t = rankClippedTransform (u n) (fun s => X s w) t := by
    filter_upwards [hgood] with w hw t
    simp only [F, dite_eq_left hw, ContinuousMap.coe_mk]
  have hub (n : ℕ) (i : Fin (k n + 2)) : u n i ≤ T :=
    ((hu.1 n).1 (Fin.le_last i)).trans_eq (hu.1 n).2.2
  have hval (s : ℝ≥0) (hs : s ≤ T) := rank_square_memLp_eval hX hcont (hmax T) hs
  have hM (n : ℕ) : Martingale (fun t w => rankClippedTransform (u n) (fun s => X s w) t) ℱ P :=
    rank_clipped_transform_martingale (hu.1 n).1 hX
      (fun s hs => hval s (hs.trans (hub n _)))
  have hm (n : ℕ) : Measurable (F n) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have heq : (fun w => F n w t) =
        badᶜ.indicator (fun w => rankClippedTransform (u n) (fun s => X s w) t) := by
      funext w
      by_cases hw : w ∈ bad
      · simp [F, hw]
      · simp [F, hw]
    rw [heq]
    exact (((hM n).stronglyMeasurable t).mono (ℱ.le t)).measurable.indicator hmeas.compl
  have hLp (n : ℕ) : MemLp (F n) 2 P := clipped_transform_path_memLp hcont (hmax T) (hu.1 n).1 (hub n) (hm n) (hF n)
  let A (n : ℕ) := (hLp n).toLp (F n)
  have hdist (i j : ℕ) : dist (A i) (A j) ≤ Real.sqrt
      (4 * ∫ w, (rankClippedTransform (u i) (fun s => X s w) T -
        rankClippedTransform (u j) (fun s => X s w) T) ^ 2 ∂P) := by
    have hdiff := (hLp i).sub (hLp j)
    have hbound := rank_compact_martingale_integral_sq ((hM i).sub (hM j))
      (F := F i - F j) (by
        filter_upwards [hF i, hF j] with w hi hj t
        simp only [Pi.sub_apply, ContinuousMap.sub_apply, hi, hj])
      (ContinuousMap.measurable_iff_eval.mpr fun t =>
        ((ContinuousMap.measurable_eval t).comp (hm i)).sub
          ((ContinuousMap.measurable_eval t).comp (hm j))) hdiff.norm
      ((clipped_transform_memLp_eval hX hcont (hmax T) (hu.1 i).1 (hub i) T).sub
        (clipped_transform_memLp_eval hX hcont (hmax T) (hu.1 j).1 (hub j) T))
    rw [dist_eq_norm, show A i - A j = hdiff.toLp (F i - F j) from (MemLp.toLp_sub _ _).symm,
      Lp.norm_def, eLpNorm_congr_ae hdiff.coeFn_toLp,
      ← eLpNorm_norm _ hdiff.aestronglyMeasurable, rank_square_norm_two hdiff.norm,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hbound
  have hCauchy : CauchySeq A := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_contra! h
    choose i hi j hj hbad using h
    have hti : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
    have htj : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
    have hui : RankIntervalPartitions 0 T (k ∘ i) (fun n => u (i n)) :=
      ⟨fun n => hu.1 (i n), fun δ hδ => hti.eventually (hu.2 δ hδ)⟩
    have huj : RankIntervalPartitions 0 T (k ∘ j) (fun n => u (j n)) :=
      ⟨fun n => hu.1 (j n), fun δ hδ => htj.eventually (hu.2 δ hδ)⟩
    have hlim := (rank_clipped_transform_terminal_comparison hX hcont (hmax T) hui huj).const_mul 4
    have hs := hlim.sqrt
    simp only [mul_zero, Real.sqrt_zero] at hs
    obtain ⟨n, hn⟩ := (hs.eventually_lt_const hε).exists
    exact (not_lt_of_ge (hbad n)) ((hdist (i n) (j n)).trans_lt hn)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨L, ?_, ?_⟩
  · intro t
    exact (ContinuousMap.measurable_eval t).comp_aemeasurable (Lp.aestronglyMeasurable L).aemeasurable
  · intro t π hπ
    have hTL := tendstoInMeasure_of_tendsto_Lp hL
    have hTL' : TendstoInMeasure P F atTop L :=
      hTL.congr (fun n => (hLp n).coeFn_toLp) EventuallyEq.rfl
    have hEvalF : TendstoInMeasure P (fun n w => F n w t) atTop (fun w => L w t) := by
      rw [tendstoInMeasure_iff_norm] at hTL' ⊢
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hTL' ε hε)
        (fun _ => bot_le) (fun n => measure_mono ?_)
      intro w hw
      exact hw.trans ((F n w - L w).norm_coe_le_norm t)
    have hEval := hEvalF.congr (fun n => (hF n).mono fun _ hw => hw t) EventuallyEq.rfl
    have hcut := cut_interval_partitions hu t.property.2
    have hπ' : RankIntervalPartitions 0 (t : ℝ≥0) id π := hπ
    have hlim := rank_clipped_transform_terminal_comparison hX hcont (hmax t) hπ' hcut
    -- Clipping before evaluating at the terminal time leaves the same transform.
    have hcl (n : ℕ) (w : Ω) :
        rankClippedTransform (fun i => min (t : ℝ≥0) (u n i)) (fun s => X s w) t =
          rankClippedTransform (u n) (fun s => X s w) t := by
      rw [rank_clipped_transform_eq_sum_cut (hu.1 n).1,
        rank_clipped_transform_eq_sum_cut (hcut.1 n).1]
      simp only [← min_assoc, min_self]
    simp_rw [hcl] at hlim
    have hπb (n : ℕ) (i : Fin (n + 2)) : π n i ≤ T :=
      (((hπ.1 n).1 (Fin.le_last i)).trans_eq (hπ.1 n).2.2).trans t.property.2
    have he := tendstoInMeasure_zero_of_integral_sq (fun n =>
      (clipped_transform_memLp_eval hX hcont (hmax T) (hπ.1 n).1 (hπb n) t).sub
        (clipped_transform_memLp_eval hX hcont (hmax T) (hu.1 n).1 (hub n) t)) hlim
    simpa only [Pi.sub_apply, sub_add_cancel, Pi.zero_apply, zero_add] using rank_tendstoInMeasure_add he hEval

end FPPFluctuations.Landscape.Rank
