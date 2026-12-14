module

public import FPPFluctuations.Curvature.Stability.Gauss.Walk.Defs
public import KPZDirectedLandscape.Brownian.Glue.Law
import FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Order.Lattice

/-! The integer Gaussian walk and variance-one Brownian motion have the same priced
finite tests after scaling by the square root of the edge variance (ls:828–833). -/

public section

open MeasureTheory ProbabilityTheory Set FPPCurvature KPZDirectedLandscape
open scoped NNReal

namespace FPPFluctuations.Landscape.Lattice

private def adjacentIncrement (K : ℕ) (B : C(ℝ, ℝ)) (e : GridEdge K) : ℝ :=
  B (((e : ℤ) + 1 : ℤ) : ℝ) - B (e : ℤ)

private theorem hasLaw_adjacentIncrement (K : ℕ) :
    HasLaw (adjacentIncrement K) (gaussIncrLaw (GridEdge K) 1)
      (Brownian.brownianLaw 1 0 : Measure C(ℝ, ℝ)) := by
  let W := Brownian.brownianLaw 1 0
  have hW := Brownian.is_two_sided_brownian_brownianLaw 1 0
  have hone (e : GridEdge K) :
      ((((e : ℤ) + 1 : ℤ) : ℝ) - ((e : ℤ) : ℝ)) = 1 := by push_cast; ring
  have hmarg (e : GridEdge K) : HasLaw (fun B => adjacentIncrement K B e)
      (gaussianReal 0 1) (W : Measure C(ℝ, ℝ)) := by
    simpa only [adjacentIncrement, hone, zero_mul, abs_one, Real.toNNReal_one, one_mul] using
      Brownian.hasLaw_increment hW (e : ℤ) (((e : ℤ) + 1 : ℤ) : ℝ)
  let d := (Fintype.equivFin (GridEdge K)).symm
  have hind : iIndepFun (fun e B => adjacentIncrement K B e) (W : Measure C(ℝ, ℝ)) := by
    apply iIndepFun.of_precomp (g := d) d.surjective
    apply hW.2.2 _ (fun i => (d i : ℤ)) (fun i => (((d i : ℤ) + 1 : ℤ) : ℝ))
    · intro i
      exact sub_pos.mp (by rw [hone]; exact zero_lt_one)
    · intro i j hij
      have hne : (d i : ℤ) ≠ (d j : ℤ) := fun h => hij (d.injective (Subtype.ext h))
      rcases lt_or_gt_of_ne hne with h | h
      · apply Set.disjoint_left.mpr
        intro x hx hy
        have hle : (((d i : ℤ) + 1 : ℤ) : ℝ) ≤ (d j : ℤ) := by
          exact_mod_cast (show (d i : ℤ) + 1 ≤ (d j : ℤ) by omega)
        exact (not_lt_of_ge hle) (hx.2.trans' hy.1)
      · apply Set.disjoint_left.mpr
        intro x hx hy
        have hle : (((d j : ℤ) + 1 : ℤ) : ℝ) ≤ (d i : ℤ) := by
          exact_mod_cast (show (d j : ℤ) + 1 ≤ (d i : ℤ) by omega)
        exact (not_lt_of_ge hle) (hy.2.trans' hx.1)
  exact hind.hasLaw_pi hmarg

private theorem sum_adjacent (B : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    (∑ e ∈ Finset.Ico a b, (B (e + 1) - B e)) = B b - B a := by
  have aux (n : ℕ) :
      (∑ e ∈ Finset.Ico a (a + n), (B (e + 1) - B e)) = B (a + n) - B a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, ← Finset.insert_Ico_right_eq_Ico_add_one (by omega),
        Finset.sum_insert (by simp), ih]
      ring
  have he : a + ((b - a).toNat : ℤ) = b := by omega
  simpa only [he] using aux (b - a).toNat

private theorem gridWalk_adjacentIncrement {K : ℕ} (B : C(ℝ, ℝ)) {i : ℤ}
    (hi : |i| ≤ (K : ℤ)) : gridWalk (adjacentIncrement K B) i = B i - B 0 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hi
  let b (e : ℤ) := B (((e + 1 : ℤ)) : ℝ) - B e
  change (∑ e : GridEdge K, gridCoeff i (e : ℤ) * b e) = _
  rw [Finset.sum_coe_sort _ (fun e => gridCoeff i e * b e)]
  rcases le_total 0 i with hp | hn
  · have hc (e : ℤ) : gridCoeff i e * b e = if 0 ≤ e ∧ e < i then b e else 0 := by
      unfold gridCoeff
      split_ifs with h h'
      · rw [one_mul]
      · omega
      · rw [zero_mul]
    simp_rw [hc, ← Finset.sum_filter]
    rw [show (Finset.Ico (-(K : ℤ)) (K : ℤ)).filter (fun e => 0 ≤ e ∧ e < i) =
        Finset.Ico 0 i by
      ext e
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega]
    simpa only [Int.cast_zero] using sum_adjacent (fun e : ℤ => B e) hp
  · have hc (e : ℤ) : gridCoeff i e * b e = if i ≤ e ∧ e < 0 then -b e else 0 := by
      rw [gridCoeff, ite_eq_right (by omega : ¬ (0 ≤ e ∧ e < i))]
      split_ifs
      · rw [neg_one_mul]
      · rw [zero_mul]
    simp_rw [hc, ← Finset.sum_filter]
    rw [show (Finset.Ico (-(K : ℤ)) (K : ℤ)).filter (fun e : ℤ => i ≤ e ∧ e < 0) =
        Finset.Ico i 0 by
      ext e
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega, Finset.sum_neg_distrib]
    simpa only [Int.cast_zero, neg_sub] using
      congrArg Neg.neg (sum_adjacent (fun e : ℤ => B e) hn)

private theorem gauss_integrable_price_test {Ω I : Type*} [MeasurableSpace Ω]
    [Fintype I] [Nonempty I] {μ : Measure Ω} {f : I → Ω → ℝ}
    (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun ω => ⨅ i, f i ω) μ := by
  classical
  refine (integrable_finsetSum Finset.univ fun i _ => (hf i).norm).mono'
    (AEMeasurable.iInf (fun i => (hf i).aemeasurable)).aestronglyMeasurable ?_
  filter_upwards with ω
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun i => f i ω) Finset.univ_nonempty
  have heq : (⨅ j, f j ω) = f i ω := le_antisymm
    (ciInf_le (Finite.bddBelow_range _) i) (le_ciInf fun j => hi j (Finset.mem_univ j))
  rw [heq]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (f j ω)) (Finset.mem_univ i)

/-- The native walk price test equals the integrable test of the scaled Brownian values. -/
theorem km4_gauss_price_test_eq_brownian {I : Type*} [Fintype I] [Nonempty I]
    {K : ℕ} (y : I → ℤ) (hy : ∀ i, |y i| ≤ (K : ℤ)) (u : I → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) :
    (∫ ξ, ⨅ i, u i + gridWalk ξ (y i)
      ∂gaussIncrLaw (GridEdge K) (Real.toNNReal (2 * κ))) =
    (∫ B : C(ℝ, ℝ), ⨅ i, u i + Real.sqrt (2 * κ) * B (y i)
      ∂(Brownian.brownianLaw 1 0 : Measure C(ℝ, ℝ))) ∧
    Integrable (fun B : C(ℝ, ℝ) => ⨅ i, u i + Real.sqrt (2 * κ) * B (y i))
      (Brownian.brownianLaw 1 0 : Measure C(ℝ, ℝ)) := by
  let s := Real.sqrt (2 * κ)
  have hs : s ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  have hW := Brownian.is_two_sided_brownian_brownianLaw 1 0
  have hX := hasLaw_adjacentIncrement K
  have hmap := gaussIncrLaw_map_smul (GridEdge K) 1 s
  rw [hs, mul_one] at hmap
  have hm : Measurable (fun ξ : GridEdge K → ℝ => s • ξ) :=
    measurable_pi_iff.mpr fun e => measurable_const.mul (measurable_pi_apply e)
  have hscaled : HasLaw (fun B => s • adjacentIncrement K B)
      (gaussIncrLaw (GridEdge K) (Real.toNNReal (2 * κ)))
      (Brownian.brownianLaw 1 0 : Measure C(ℝ, ℝ)) := by
    rw [← hmap]
    exact (hasLaw_map hm.aemeasurable).comp hX
  let price (ξ : GridEdge K → ℝ) := ⨅ i, u i + gridWalk ξ (y i)
  have hprice : Measurable price := Measurable.iInf fun i =>
    measurable_const.add (Finset.measurable_sum _ fun e _ =>
      measurable_const.mul (measurable_pi_apply e))
  have htest : ∀ᵐ B ∂(Brownian.brownianLaw 1 0 : Measure C(ℝ, ℝ)),
      price (s • adjacentIncrement K B) = ⨅ i, u i + s * B (y i) := by
    filter_upwards [hW.1] with B hB
    simp only [price, gridWalk_smul, fun i => gridWalk_adjacentIncrement B (hy i), hB, sub_zero]
  have hInt : Integrable (fun B : C(ℝ, ℝ) => ⨅ i, u i + s * B (y i))
      (Brownian.brownianLaw 1 0 : Measure C(ℝ, ℝ)) := by
    apply gauss_integrable_price_test (f := fun i (B : C(ℝ, ℝ)) => u i + s * B (y i))
    intro i
    have hl := Brownian.hasLaw_increment hW 0 (y i : ℤ)
    have hinc := hl.integrable (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))
    have hval : Integrable (fun B : C(ℝ, ℝ) => B (y i))
        (Brownian.brownianLaw 1 0 : Measure C(ℝ, ℝ)) :=
      hinc.congr (hW.1.mono fun B hB => sub_eq_self.mpr hB)
    exact (integrable_const (u i)).add (hval.const_mul s)
  refine ⟨?_, hInt⟩
  change (∫ ξ, price ξ ∂_) = _
  rw [← hscaled.integral_comp hprice.aestronglyMeasurable]
  exact integral_congr_ae htest

end FPPFluctuations.Landscape.Lattice
