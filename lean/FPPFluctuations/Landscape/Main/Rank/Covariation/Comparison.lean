module

public import FPPFluctuations.Landscape.Main.Rank.Covariation.Refinement
public import FPPFluctuations.Landscape.Main.Rank.Partition.Interval
import FPPFluctuations.Landscape.Main.Rank.Partition.Transform
import FPPFluctuations.Landscape.Main.Rank.Square.SquareEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The terminal second moment of the difference of two left-point sums (ls:616). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

private theorem terminal_transform_difference
    (hX : Martingale X ℱ P) (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hmax : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X t w|) 4 P)
    {k : ℕ → ℕ} (u : ∀ n : ℕ, Fin (k n + 2) → ℝ≥0)
    (hu : ∀ n, Monotone (u n)) (hub : ∀ n i, u n i ≤ T)
    (a b : ∀ n : ℕ, Fin (k n + 1) → ℝ≥0)
    (ha : ∀ n i, a n i ≤ u n i.castSucc) (hb : ∀ n i, b n i ≤ u n i.castSucc)
    (hclose : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, dist (a n i) (b n i) < ε) :
    Tendsto (fun n => ∫ w, (∑ i : Fin (k n + 1),
      (X (a n i) w - X (b n i) w) * (X (u n i.succ) w - X (u n i.castSucc) w)) ^ 2 ∂P)
      atTop (𝓝 0) := by
  let M (w : Ω) : ℝ := ⨆ t : Icc (0 : ℝ≥0) T, |X t w|
  let c (n : ℕ) (i : Fin (k n + 1)) (w : Ω) := X (a n i) w - X (b n i) w
  let d (n : ℕ) (i : Fin (k n + 1)) (w : Ω) := X (u n i.succ) w - X (u n i.castSucc) w
  let q (n : ℕ) (w : Ω) := ∑ i, d n i w ^ 2
  let B (n : ℕ) (w : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun i => |c n i w|)
  have hca (n : ℕ) (i : Fin (k n + 1)) : StronglyMeasurable[ℱ (u n i.castSucc)] (c n i) :=
    ((hX.stronglyMeasurable _).mono (ℱ.mono (ha n i))).sub
      ((hX.stronglyMeasurable _).mono (ℱ.mono (hb n i)))
  have hv (n : ℕ) (i : Fin (k n + 2)) := rank_square_memLp_eval hX hcont hmax (hub n i)
  have hc (n : ℕ) (i : Fin (k n + 1)) : MemLp (c n i) 4 P :=
    (rank_square_memLp_eval hX hcont hmax ((ha n i).trans (hub n _))).sub
      (rank_square_memLp_eval hX hcont hmax ((hb n i).trans (hub n _)))
  have hBmeas (n : ℕ) : Measurable (B n) := by
    have heq : B n = Finset.univ.sup' Finset.univ_nonempty (fun i w => |c n i w|) := by
      funext w
      rw [Finset.sup'_apply]
    rw [heq]
    apply Finset.measurable_sup'
    intro i _
    simpa only [Real.norm_eq_abs] using ((hca n i).mono (ℱ.le _)).measurable.norm
  have hle (n : ℕ) (i : Fin (k n + 1)) (w : Ω) : |c n i w| ≤ B n w :=
    Finset.le_sup' (fun j => |c n j w|) (Finset.mem_univ _)
  have hBn (n : ℕ) (w : Ω) : 0 ≤ B n w := (abs_nonneg _).trans (hle n 0 w)
  have hB_le (n : ℕ) : ∀ᵐ w ∂P, B n w ≤ 2 * M w := by
    filter_upwards [hcont] with w hw
    apply Finset.sup'_le
    intro i _
    exact (abs_sub _ _).trans (by
      linarith only [rank_square_abs_le_max w hw ((ha n i).trans (hub n i.castSucc)),
        rank_square_abs_le_max w hw ((hb n i).trans (hub n i.castSucc))])
  have hB (n : ℕ) : MemLp (B n) 4 P := by
    apply hmax.of_le_mul (c := 2) (hBmeas n).aestronglyMeasurable
    filter_upwards [hB_le n] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hBn n w), Real.norm_eq_abs]
    exact hw.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hB4 : Tendsto (fun n => ∫ w, B n w ^ 4 ∂P) atTop (𝓝 0) := by
    have hl : Tendsto (fun n => ∫ w, B n w ^ 4 ∂P) atTop (𝓝 (∫ _w, (0 : ℝ) ∂P)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun w => 16 * M w ^ 4)
      · exact Eventually.of_forall fun n => ((hBmeas n).pow_const _).aestronglyMeasurable
      · refine Eventually.of_forall fun n => ?_
        filter_upwards [hB_le n] with w hw
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ B n w ^ 4)]
        exact (pow_le_pow_left₀ (hBn n w) hw 4).trans_eq (by ring)
      · exact (rank_square_integral_fourth hmax).const_mul _
      · filter_upwards [hcont] with w hw
        have huc := Metric.uniformContinuousOn_iff.mp
          (isCompact_Icc.uniformContinuousOn_of_continuous hw.continuousOn :
            UniformContinuousOn (fun t => X t w) (Icc 0 T))
        have hlim : Tendsto (fun n => B n w) atTop (𝓝 0) := by
          apply tendsto_order.2
          constructor
          · exact fun ε hε => Eventually.of_forall fun n => hε.trans_le (hBn n w)
          · intro ε hε
            obtain ⟨δ, hδ, hδ'⟩ := huc ε hε
            filter_upwards [hclose δ hδ] with n hn
            rw [show B n w = Finset.univ.sup' Finset.univ_nonempty (fun i => |c n i w|) from rfl,
              Finset.sup'_lt_iff]
            intro i _
            exact hδ' _ ⟨bot_le, (ha n i).trans (hub n _)⟩
              _ ⟨bot_le, (hb n i).trans (hub n _)⟩ (hn i)
        simpa only [zero_pow (by decide : (4 : ℕ) ≠ 0)] using hlim.pow 4
    simpa only [integral_zero] using hl
  let C := Real.sqrt (68 * ∫ w, M w ^ 4 ∂P)
  change Tendsto (fun n => ∫ w, (∑ i, c n i w * d n i w) ^ 2 ∂P) atTop (𝓝 0)
  refine squeeze_zero (fun n => integral_nonneg fun w => sq_nonneg _)
    (g := fun n => Real.sqrt (∫ w, B n w ^ 4 ∂P) * C) ?_ ?_
  · intro n
    have hq : MemLp (q n) 2 P := rank_square_energy_memLp (hv n)
    have hBsq : MemLp (fun w => B n w ^ 2) 2 P := by
      simpa only [pow_two] using rank_square_memLp_mul (hB n) (hB n)
    have hsingle (i : Fin (k n + 1)) : Integrable (fun w => (c n i w * d n i w) ^ 2) P :=
      rank_square_integral_sq (rank_square_memLp_mul (hc n i) ((hv n _).sub (hv n _)))
    rw [rank_partition_transform_orthogonal hX (hu n) (hv n) (c n) (hca n) (hc n),
      ← integral_finsetSum _ (fun i _ => hsingle i)]
    calc
      _ ≤ ∫ w, B n w ^ 2 * q n w ∂P := by
        apply integral_mono (integrable_finsetSum _ (fun i _ => hsingle i))
          (rank_square_integrable_mul hBsq hq)
        intro w
        change (∑ i, (c n i w * d n i w) ^ 2) ≤ B n w ^ 2 * ∑ i, d n i w ^ 2
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [mul_pow, ← sq_abs (c n i w)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hle n i w) 2) (sq_nonneg _)
      _ ≤ Real.sqrt (∫ w, B n w ^ 4 ∂P) * Real.sqrt (∫ w, q n w ^ 2 ∂P) := by
        have h₂ : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
        have hBn' : (0 : Ω → ℝ) ≤ᵐ[P] (fun w => B n w ^ 2) :=
          ae_of_all _ fun w => sq_nonneg _
        have hqn : (0 : Ω → ℝ) ≤ᵐ[P] q n :=
          ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        have hpow : (∫ w, (B n w ^ 2) ^ 2 ∂P) = ∫ w, B n w ^ 4 ∂P := by
          apply integral_congr_ae
          exact ae_of_all _ fun w => by ring
        rw [← hpow]
        simpa only [Real.rpow_two] using
          integral_mul_le_Lp_mul_Lq_of_nonneg h₂ hBn' hqn (by simpa using hBsq)
            (by simpa using hq)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (rank_square_energy_integral hX hcont hmax (hu n) (hub n)))
        (Real.sqrt_nonneg _)
  · simpa only [Real.sqrt_zero, zero_mul] using (hB4.sqrt.mul_const C)

/-- The terminal difference of clipped sums on two sequences with vanishing mesh tends
to zero in squared mean. The two sequences can have different numbers of cells. -/
theorem rank_clipped_transform_terminal_comparison
    (hX : Martingale X ℱ P) (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hmax : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X t w|) 4 P)
    {k l : ℕ → ℕ} {u : ∀ n : ℕ, Fin (k n + 2) → ℝ≥0}
    {v : ∀ n : ℕ, Fin (l n + 2) → ℝ≥0}
    (hu : RankIntervalPartitions 0 T k u) (hv : RankIntervalPartitions 0 T l v) :
    Tendsto (fun n => ∫ w, (rankClippedTransform (u n) (fun s => X s w) T -
      rankClippedTransform (v n) (fun s => X s w) T) ^ 2 ∂P) atTop (𝓝 0) := by
  classical
  have h (n : ℕ) := rank_partition_common_refinement (hu.1 n).1 (hv.1 n).1
    ((hu.1 n).2.1.trans (hv.1 n).2.1.symm) ((hu.1 n).2.2.trans (hv.1 n).2.2.symm)
  choose r z hz hz0 hzT _ hzu hzv using h
  choose i hi using hzu
  choose j hj using hzv
  let a (n : ℕ) (p : Fin (r n + 1)) := u n (i n p).castSucc
  let b (n : ℕ) (p : Fin (r n + 1)) := v n (j n p).castSucc
  have hzb (n : ℕ) (p : Fin (r n + 2)) : z n p ≤ T :=
    ((hz n) (Fin.le_last p)).trans_eq ((hzT n).trans (hu.1 n).2.2)
  have hclose : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ p, dist (a n p) (b n p) < ε := by
    intro ε hε
    filter_upwards [hu.2 (ε / 3) (by positivity), hv.2 (ε / 3) (by positivity)] with n hn hm p
    have hdist (s t : ℝ≥0) (hst : s ≤ t) : dist s t = (t : ℝ) - s := by
      change dist (s : ℝ) (t : ℝ) = _
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
    refine (dist_triangle (a n p) (z n p.castSucc) (b n p)).trans_lt ?_
    rw [hdist _ _ (hi n p).1, dist_comm (z n p.castSucc), hdist _ _ (hj n p).1]
    have h₁ := hn (i n p)
    have h₂ := hm (j n p)
    have ha := NNReal.coe_le_coe.mpr (((hz n) (Fin.castSucc_le_succ p)).trans (hi n p).2)
    have hb := NNReal.coe_le_coe.mpr (((hz n) (Fin.castSucc_le_succ p)).trans (hj n p).2)
    linarith only [h₁, h₂, ha, hb, hε]
  have hlim := terminal_transform_difference hX hcont hmax z hz hzb a b
    (fun n p => (hi n p).1) (fun n p => (hj n p).1) hclose
  convert hlim using 1
  funext n
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  dsimp only
  rw [rank_clipped_transform_refined (hu.1 n).1 (hz n) (hz0 n) (hzT n) (i n) (hi n),
    rank_clipped_transform_refined (hv.1 n).1 (hz n)
      ((hz0 n).trans ((hu.1 n).2.1.trans (hv.1 n).2.1.symm))
      ((hzT n).trans ((hu.1 n).2.2.trans (hv.1 n).2.2.symm)) (j n) (hj n),
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [min_eq_right (hzb n p.succ), min_eq_right (hzb n p.castSucc)]
  exact (sub_mul _ _ _).symm

end FPPFluctuations.Landscape.Rank
