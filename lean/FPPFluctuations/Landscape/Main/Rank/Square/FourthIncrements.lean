module

public import FPPFluctuations.Landscape.Main.Rank.Square.SquareEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Vanishing fourth increments on deterministic partitions of vanishing mesh (ls:616). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

/-- Monotone grids from zero to the terminal time with mesh tending to zero. -/
@[expose] def RankTimePartitions (t : ℝ≥0) (π : ∀ n : ℕ, Fin (n + 2) → ℝ≥0) : Prop :=
  (∀ n, Monotone (π n) ∧ π n 0 = 0 ∧ π n (Fin.last (n + 1)) = t) ∧
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i : Fin (n + 1), (π n i.succ : ℝ) - π n i.castSucc ≤ ε

private noncomputable def rankSquareMaxIncrement {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (π : ∀ n : ℕ, Fin (n + 2) → ℝ≥0) (n : ℕ) (w : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (n + 1) => |X (π n i.succ) w - X (π n i.castSucc) w|)

private theorem rank_square_le_maxIncrement {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (π : ∀ n : ℕ, Fin (n + 2) → ℝ≥0) (n : ℕ) (w : Ω) (i : Fin (n + 1)) :
    |X (π n i.succ) w - X (π n i.castSucc) w| ≤ rankSquareMaxIncrement X π n w :=
  Finset.le_sup' (fun j : Fin (n + 1) => |X (π n j.succ) w - X (π n j.castSucc) w|)
    (Finset.mem_univ i)

private theorem rank_square_tendsto_maxIncrement {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    {T : ℝ≥0} {π : ∀ n : ℕ, Fin (n + 2) → ℝ≥0} (hπ : RankTimePartitions T π)
    {w : Ω} (hw : Continuous (fun t => X t w)) :
    Tendsto (fun n => rankSquareMaxIncrement X π n w) atTop (𝓝 0) := by
  have hb (n : ℕ) (i : Fin (n + 2)) : π n i ∈ Icc 0 T :=
    ⟨bot_le, (hπ.1 n).2.2 ▸ (hπ.1 n).1 (Fin.le_last i)⟩
  have huc := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T) hw.continuousOn)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    exact Eventually.of_forall fun n => hl.trans_le
      ((abs_nonneg _).trans (rank_square_le_maxIncrement X π n w 0))
  · intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := huc ε hε
    filter_upwards [hπ.2 (δ / 2) (by positivity)] with n hn
    rw [rankSquareMaxIncrement, Finset.sup'_lt_iff]
    intro i _
    have htime : π n i.castSucc ≤ π n i.succ :=
      (hπ.1 n).1 (Fin.le_iff_val_le_val.mpr (Nat.le_succ i.val))
    have hd : dist (π n i.succ) (π n i.castSucc) < δ := by
      change dist (π n i.succ : ℝ) (π n i.castSucc : ℝ) < δ
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr htime))]
      exact (hn i).trans_lt (by linarith)
    exact hclose _ (hb n _) _ (hb n _) hd

private theorem rank_square_fourth_limit {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X ℱ P)
    (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w)) {T : ℝ≥0}
    (hmax : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X t w|) 4 P)
    {π : ∀ n : ℕ, Fin (n + 2) → ℝ≥0} (hπ : RankTimePartitions T π) :
    Tendsto (fun n => ∑ i : Fin (n + 1),
      ∫ w, (X (π n i.succ) w - X (π n i.castSucc) w) ^ 4 ∂P) atTop (𝓝 0) := by
  let M (w : Ω) : ℝ := ⨆ t : Icc (0 : ℝ≥0) T, |X t w|
  let d (n : ℕ) (i : Fin (n + 1)) (w : Ω) := X (π n i.succ) w - X (π n i.castSucc) w
  let B := rankSquareMaxIncrement X π
  let q (n : ℕ) (w : Ω) := ∑ i, d n i w ^ 2
  let C := Real.sqrt (68 * ∫ w, M w ^ 4 ∂P)
  have hb (n : ℕ) (i : Fin (n + 2)) : π n i ≤ T :=
    (hπ.1 n).2.2 ▸ (hπ.1 n).1 (Fin.le_last i)
  have hv (n : ℕ) (i : Fin (n + 2)) := rank_square_memLp_eval hX hcont hmax (hb n i)
  have hB₀ (n : ℕ) (w : Ω) : 0 ≤ B n w :=
    (abs_nonneg _).trans (rank_square_le_maxIncrement X π n w 0)
  have hB_le (n : ℕ) : ∀ᵐ w ∂P, B n w ≤ 2 * M w := by
    filter_upwards [hcont] with w hw
    apply Finset.sup'_le
    intro i _
    exact (abs_sub _ _).trans (by
      linarith only [rank_square_abs_le_max w hw (hb n i.succ),
        rank_square_abs_le_max w hw (hb n i.castSucc)])
  have hBmeas (n : ℕ) : Measurable (B n) := by
    have heq : B n = Finset.univ.sup' Finset.univ_nonempty (fun i w => |d n i w|) := by
      funext w
      rw [Finset.sup'_apply]
      rfl
    rw [heq]
    apply Finset.measurable_sup'
    intro i _
    have hd : Measurable (d n i) :=
      ((hX.stronglyMeasurable (π n i.succ)).mono (ℱ.le _)).measurable.sub
        ((hX.stronglyMeasurable (π n i.castSucc)).mono (ℱ.le _)).measurable
    simpa only [Real.norm_eq_abs] using hd.norm
  have hB (n : ℕ) : MemLp (B n) 4 P := by
    apply hmax.of_le_mul (c := 2) (hBmeas n).aestronglyMeasurable
    filter_upwards [hB_le n] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hB₀ n w), Real.norm_eq_abs]
    exact hw.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hq (n : ℕ) : MemLp (q n) 2 P := rank_square_energy_memLp (hv n)
  have hlim : Tendsto (fun n => ∫ w, B n w ^ 4 ∂P) atTop (𝓝 0) := by
    have hc : Tendsto (fun n => ∫ w, B n w ^ 4 ∂P) atTop (𝓝 (∫ _w, (0 : ℝ) ∂P)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun w => 16 * M w ^ 4)
      · exact Eventually.of_forall fun n => ((hBmeas n).pow_const _).aestronglyMeasurable
      · refine Eventually.of_forall fun n => ?_
        filter_upwards [hB_le n] with w hw
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ B n w ^ 4)]
        exact (pow_le_pow_left₀ (hB₀ n w) hw 4).trans_eq (by ring)
      · exact (rank_square_integral_fourth hmax).const_mul _
      · filter_upwards [hcont] with w hw
        simpa only [zero_pow (by decide : (4 : ℕ) ≠ 0)] using
          (rank_square_tendsto_maxIncrement X hπ hw).pow 4
    simpa only [integral_zero] using hc
  change Tendsto (fun n => ∑ i, ∫ w, d n i w ^ 4 ∂P) atTop (𝓝 0)
  refine squeeze_zero (fun n => Finset.sum_nonneg fun i _ => integral_nonneg fun w => by positivity)
    (g := fun n => Real.sqrt (∫ w, B n w ^ 4 ∂P) * C) ?_ ?_
  · intro n
    have hfour (i : Fin (n + 1)) : Integrable (fun w => d n i w ^ 4) P :=
      rank_square_integral_fourth ((hv _ _).sub (hv _ _))
    have hBsq : MemLp (fun w => B n w ^ 2) 2 P := by
      simpa only [pow_two] using rank_square_memLp_mul (hB n) (hB n)
    rw [← integral_finsetSum _ (fun i _ => hfour i)]
    calc
      _ ≤ ∫ w, B n w ^ 2 * q n w ∂P := by
        apply integral_mono (integrable_finsetSum _ (fun i _ => hfour i))
          (rank_square_integrable_mul hBsq (hq n))
        intro w
        change (∑ i, d n i w ^ 4) ≤ B n w ^ 2 * ∑ i, d n i w ^ 2
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hsq : d n i w ^ 2 ≤ B n w ^ 2 := by
          rw [← sq_abs (d n i w)]
          exact pow_le_pow_left₀ (abs_nonneg _) (rank_square_le_maxIncrement X π n w i) 2
        rw [show d n i w ^ 4 = d n i w ^ 2 * d n i w ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ ≤ Real.sqrt (∫ w, B n w ^ 4 ∂P) * Real.sqrt (∫ w, q n w ^ 2 ∂P) := by
        have h₂ : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
        have hBn : (0 : Ω → ℝ) ≤ᵐ[P] (fun w => B n w ^ 2) :=
          ae_of_all _ fun w => sq_nonneg _
        have hqn : (0 : Ω → ℝ) ≤ᵐ[P] q n :=
          ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        have hpow : (∫ w, (B n w ^ 2) ^ 2 ∂P) = ∫ w, B n w ^ 4 ∂P := by
          apply integral_congr_ae
          exact ae_of_all _ fun w => by ring
        rw [← hpow]
        simpa only [Real.rpow_two] using
          integral_mul_le_Lp_mul_Lq_of_nonneg h₂ hBn hqn (by simpa using hBsq)
            (by simpa using hq n)
      _ ≤ Real.sqrt (∫ w, B n w ^ 4 ∂P) * C :=
        mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (rank_square_energy_integral hX hcont hmax (hπ.1 n).1 (hb n)))
          (Real.sqrt_nonneg _)
  · simpa only [Real.sqrt_zero, zero_mul] using (hlim.sqrt.mul_const C)

/-- Square energies are uniformly bounded in (L^2), and fourth increments vanish on fine grids. -/
theorem rank_partition_squareEnergy {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (X : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P)
    (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w)) (T : ℝ≥0)
    (hmax : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X t w|) 4 P) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (n : ℕ) (u : Fin (n + 1) → ℝ≥0),
      Monotone u → (∀ i, u i ≤ T) →
      eLpNorm (fun w => ∑ i : Fin n, (X (u i.succ) w - X (u i.castSucc) w) ^ 2) 2 P ≤ C) ∧
    ∀ π : ∀ n : ℕ, Fin (n + 2) → ℝ≥0, RankTimePartitions T π →
      Tendsto (fun n => ∑ i : Fin (n + 1),
        ∫ w, (X (π n i.succ) w - X (π n i.castSucc) w) ^ 4 ∂P) atTop (𝓝 0) := by
  constructor
  · refine ⟨ENNReal.ofReal (Real.sqrt (68 * ∫ w, (⨆ t : Icc (0 : ℝ≥0) T, |X t w|) ^ 4 ∂P)),
      ENNReal.ofReal_lt_top, ?_⟩
    intro n u hu hb
    rw [rank_square_norm_two
      (rank_square_energy_memLp (fun i => rank_square_memLp_eval hX hcont hmax (hb i)))]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (rank_square_energy_integral hX hcont hmax hu hb))
  · intro π hπ
    exact rank_square_fourth_limit hX hcont hmax hπ

end FPPFluctuations.Landscape.Rank
