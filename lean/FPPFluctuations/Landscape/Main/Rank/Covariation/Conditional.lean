module

public import FPPFluctuations.Landscape.Main.Rank.Partition.Interval
import FPPFluctuations.Landscape.Main.Rank.Partition.InMeasure
import FPPFluctuations.Landscape.Main.Rank.Square.SquareEnergy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Conditional and realized increment products have the same limits (ls:616). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem centered_condExp_zero {s : MeasurableSpace Ω} (hs : s ≤ m)
    {f : Ω → ℝ} (hf : Integrable f P) :
    P[f - P[f | s] | s] =ᵐ[P] 0 := by
  refine (condExp_sub hf integrable_condExp s).trans ?_
  rw [condExp_of_stronglyMeasurable hs stronglyMeasurable_condExp integrable_condExp, sub_self]

private theorem integral_mul_eq_zero_of_condExp {s : MeasurableSpace Ω} (hs : s ≤ m)
    {g f : Ω → ℝ} (hg : StronglyMeasurable[s] g) (hf : Integrable f P)
    (hgf : Integrable (g * f) P) (hz : P[f | s] =ᵐ[P] 0) :
    (∫ w, g w * f w ∂P) = 0 := by
  calc
    _ = ∫ w, P[g * f | s] w ∂P := (integral_condExp hs).symm
    _ = ∫ w, (0 : ℝ) ∂P := by
      apply integral_congr_ae
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hg hgf hf, hz] with w hw hzw
      simp only [hw, Pi.mul_apply, hzw, Pi.zero_apply, mul_zero]
    _ = 0 := integral_zero Ω ℝ

private theorem centered_condExp_integral_sq_le {s : MeasurableSpace Ω} (hs : s ≤ m)
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ w, (f w - P[f | s] w) ^ 2 ∂P) ≤ ∫ w, f w ^ 2 ∂P := by
  let _ : MeasurableSpace Ω := m
  let g := P[f | s]
  let d := f - g
  have hg : MemLp g 2 P := hf.condExp (by norm_num)
  have he : MemLp d 2 P := hf.sub hg
  have hzero : (∫ w, g w * d w ∂P) = 0 :=
    integral_mul_eq_zero_of_condExp (P := P) hs stronglyMeasurable_condExp
      (he.integrable (by norm_num)) (rank_square_integrable_mul (P := P) hg he)
      (centered_condExp_zero (P := P) hs (hf.integrable (by norm_num)))
  have heq (w : Ω) : f w ^ 2 = (d w ^ 2 + g w ^ 2) + 2 * (g w * d w) := by
    change f w ^ 2 = ((f w - g w) ^ 2 + g w ^ 2) + 2 * (g w * (f w - g w))
    ring
  change (∫ w, d w ^ 2 ∂P) ≤ _
  simp_rw [heq]
  have hsum : Integrable (fun w => d w ^ 2 + g w ^ 2) P :=
    (rank_square_integral_sq he).add (rank_square_integral_sq hg)
  have hcross : Integrable (fun w => 2 * (g w * d w)) P :=
    (rank_square_integrable_mul hg he).const_mul 2
  rw [integral_add hsum hcross,
    integral_add (rank_square_integral_sq (P := P) he) (rank_square_integral_sq (P := P) hg),
    integral_const_mul, hzero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))

private theorem centered_partition_integral_sq {ℱ : Filtration ℝ≥0 m}
    {n : ℕ} {u : Fin (n + 1) → ℝ≥0} (hu : Monotone u) (f : Fin n → Ω → ℝ)
    (hf : ∀ i, MemLp (f i) 2 P) (hm : ∀ i, StronglyMeasurable[ℱ (u i.succ)] (f i)) :
    (∫ w, (∑ i, (f i w - P[f i | ℱ (u i.castSucc)] w)) ^ 2 ∂P) ≤
      ∑ i, ∫ w, f i w ^ 2 ∂P := by
  classical
  let d (i : Fin n) : Ω → ℝ := f i - P[f i | ℱ (u i.castSucc)]
  change (∫ w, (∑ i, d i w) ^ 2 ∂P) ≤ _
  have hd (i : Fin n) : MemLp (d i) 2 P := (hf i).sub ((hf i).condExp (by norm_num))
  have hprod (i j : Fin n) : Integrable (fun w => d i w * d j w) P :=
    rank_square_integrable_mul (hd i) (hd j)
  have hlt (i j : Fin n) (hij : i < j) : (∫ w, d i w * d j w ∂P) = 0 := by
    have him : StronglyMeasurable[ℱ (u i.succ)] (d i) :=
      (hm i).sub (stronglyMeasurable_condExp.mono (ℱ.mono (hu (Fin.castSucc_le_succ i))))
    have hij' : u i.succ ≤ u j.castSucc := hu (by simpa using Nat.succ_le_of_lt hij)
    exact integral_mul_eq_zero_of_condExp (ℱ.le _) (him.mono (ℱ.mono hij'))
      ((hd j).integrable (by norm_num)) (hprod i j)
      (centered_condExp_zero (ℱ.le _) ((hf j).integrable (by norm_num)))
  have hne (i j : Fin n) (hij : i ≠ j) : (∫ w, d i w * d j w ∂P) = 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · simpa only [mul_comm] using hlt j i h
  calc
    _ = ∑ i, ∫ w, d i w ^ 2 ∂P := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum _ (fun j _ => hprod i j)]
        exact Finset.sum_eq_single i (fun j _ hj => hne i j (Ne.symm hj)) (by simp)
      · intro i _
        exact integrable_finsetSum _ (fun j _ => hprod i j)
    _ ≤ _ := Finset.sum_le_sum (fun i _ => centered_condExp_integral_sq_le (ℱ.le _) (hf i))

/-- The sum of the realized products minus their left conditional means tends to zero. -/
theorem rank_centered_increment_products_tendsto
    {ℱ : Filtration ℝ≥0 m} {X Y : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w) ∧ Continuous (fun t => Y t w))
    {T : ℝ≥0}
    (hmaxX : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X t w|) 4 P)
    (hmaxY : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |Y t w|) 4 P)
    {π : ∀ n : ℕ, Fin (n + 2) → ℝ≥0} (hπ : RankTimePartitions T π) :
    TendstoInMeasure P (fun n w => ∑ i : Fin (n + 1),
      ((X (π n i.succ) w - X (π n i.castSucc) w) *
        (Y (π n i.succ) w - Y (π n i.castSucc) w) -
        P[(fun v => (X (π n i.succ) v - X (π n i.castSucc) v) *
          (Y (π n i.succ) v - Y (π n i.castSucc) v)) | ℱ (π n i.castSucc)] w))
      atTop 0 := by
  let dX (n : ℕ) (i : Fin (n + 1)) (w : Ω) := X (π n i.succ) w - X (π n i.castSucc) w
  let dY (n : ℕ) (i : Fin (n + 1)) (w : Ω) := Y (π n i.succ) w - Y (π n i.castSucc) w
  let f (n : ℕ) (i : Fin (n + 1)) (w : Ω) := dX n i w * dY n i w
  let e (n : ℕ) (w : Ω) := ∑ i, (f n i w - P[f n i | ℱ (π n i.castSucc)] w)
  change TendstoInMeasure P e atTop 0
  have hcX := hcont.mono (fun _ h => h.1)
  have hcY := hcont.mono (fun _ h => h.2)
  have hub (n : ℕ) (j : Fin (n + 2)) : π n j ≤ T :=
    ((hπ.1 n).1 (Fin.le_last j)).trans_eq (hπ.1 n).2.2
  have hdx (n : ℕ) (i : Fin (n + 1)) : MemLp (dX n i) 4 P :=
    (rank_square_memLp_eval hX hcX hmaxX (hub n i.succ)).sub
      (rank_square_memLp_eval hX hcX hmaxX (hub n i.castSucc))
  have hdy (n : ℕ) (i : Fin (n + 1)) : MemLp (dY n i) 4 P :=
    (rank_square_memLp_eval hY hcY hmaxY (hub n i.succ)).sub
      (rank_square_memLp_eval hY hcY hmaxY (hub n i.castSucc))
  have hf (n : ℕ) (i : Fin (n + 1)) : MemLp (f n i) 2 P :=
    rank_square_memLp_mul (hdx n i) (hdy n i)
  have hm (n : ℕ) (i : Fin (n + 1)) : StronglyMeasurable[ℱ (π n i.succ)] (f n i) := by
    have hs := ℱ.mono ((hπ.1 n).1 (Fin.castSucc_le_succ i))
    exact ((hX.stronglyMeasurable _).sub ((hX.stronglyMeasurable _).mono hs)).mul
      ((hY.stronglyMeasurable _).sub ((hY.stronglyMeasurable _).mono hs))
  have he (n : ℕ) : MemLp (e n) 2 P := by
    apply memLp_finsetSum
    intro i _
    exact (hf n i).sub ((hf n i).condExp (by norm_num))
  have hbound (n : ℕ) : (∫ w, e n w ^ 2 ∂P) ≤
      (∑ i, ∫ w, dX n i w ^ 4 ∂P) + ∑ i, ∫ w, dY n i w ^ 4 ∂P := by
    refine (centered_partition_integral_sq (hπ.1 n).1 (f n) (hf n) (hm n)).trans ?_
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← integral_add (rank_square_integral_fourth (hdx n i))
      (rank_square_integral_fourth (hdy n i))]
    refine integral_mono (rank_square_integral_sq (hf n i))
      ((rank_square_integral_fourth (hdx n i)).add (rank_square_integral_fourth (hdy n i))) ?_
    intro w
    change (dX n i w * dY n i w) ^ 2 ≤ dX n i w ^ 4 + dY n i w ^ 4
    nlinarith only [sq_nonneg (dX n i w ^ 2 - dY n i w ^ 2), sq_nonneg (dX n i w * dY n i w)]
  have hlimX := (rank_partition_squareEnergy P ℱ X hX hcX T hmaxX).2 π hπ
  have hlimY := (rank_partition_squareEnergy P ℱ Y hY hcY T hmaxY).2 π hπ
  have hlim := hlimX.add hlimY
  simp only [zero_add] at hlim
  have hsq : Tendsto (fun n => ∫ w, e n w ^ 2 ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => integral_nonneg (fun _ => sq_nonneg _)) hbound
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  simp only [sub_zero, rank_square_norm_two (he _)]
  simpa only [Real.sqrt_zero, ENNReal.ofReal_zero, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp hsq)

/-- For a covariation characterized by realized products, the conditional sums converge
to the same covariation. -/
theorem rank_conditional_increment_products_tendsto
    {ℱ : Filtration ℝ≥0 m} {X Y Q : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w) ∧ Continuous (fun t => Y t w))
    (hmax : ∀ T : ℝ≥0, MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X t w|) 4 P ∧
      MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |Y t w|) 4 P)
    (hQ : IsRankCovariation P X Y Q)
    (T : ℝ≥0) (π : ∀ n : ℕ, Fin (n + 2) → ℝ≥0) (hπ : RankTimePartitions T π) :
    TendstoInMeasure P (fun n w => ∑ i : Fin (n + 1),
      P[(fun v => (X (π n i.succ) v - X (π n i.castSucc) v) *
        (Y (π n i.succ) v - Y (π n i.castSucc) v)) | ℱ (π n i.castSucc)] w)
      atTop (Q T) := by
  have he := rank_centered_increment_products_tendsto hX hY hcont (hmax T).1 (hmax T).2 hπ
  simpa only [Finset.sum_sub_distrib, sub_sub_cancel, Pi.zero_apply, sub_zero] using
    rank_tendstoInMeasure_sub (hQ.2.2 T π hπ) he

end FPPFluctuations.Landscape.Rank
