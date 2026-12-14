module

public import FPPFluctuations.Landscape.Main.Rank.Partition.Grids
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import FPPFluctuations.Landscape.Main.Rank.Square.Orthogonal

/-! Clipped left-point sums and their representation on common refinements (ls:616). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

/-- The left-point sum with the current cell cut at the evaluation time. -/
noncomputable def rankClippedTransform {n : ℕ} (u : Fin (n + 1) → ℝ≥0)
    (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∑ i : Fin n, x (u i.castSucc) * (x (min t (u i.succ)) - x (min t (u i.castSucc)))

theorem rank_clipped_transform_continuous {n : ℕ} (u : Fin (n + 1) → ℝ≥0)
    {x : ℝ≥0 → ℝ} (hx : Continuous x) : Continuous (rankClippedTransform u x) := by
  unfold rankClippedTransform
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul
    ((hx.comp (continuous_id.min continuous_const)).sub
      (hx.comp (continuous_id.min continuous_const)))

theorem rank_clipped_transform_eq_sum_cut {n : ℕ} {u : Fin (n + 1) → ℝ≥0}
    (hu : Monotone u) (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    rankClippedTransform u x t =
      ∑ i : Fin n, x (min t (u i.castSucc)) *
        (x (min t (u i.succ)) - x (min t (u i.castSucc))) := by
  unfold rankClippedTransform
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : u i.castSucc ≤ t
  · rw [min_eq_right h]
  · have hs : t ≤ u i.succ := (le_of_not_ge h).trans (hu (Fin.castSucc_le_succ i))
    rw [min_eq_left (le_of_not_ge h), min_eq_left hs, sub_self, mul_zero, mul_zero]

private theorem sum_fin_sub_adjacent {n : ℕ} (a : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (a i.succ - a i.castSucc)) = a (Fin.last n) - a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i => a i.castSucc)
    change (∑ i : Fin n, (a i.succ.castSucc - a i.castSucc.castSucc)) =
      a (Fin.last n).castSucc - a 0 at h
    change (∑ i : Fin n, (a i.succ.castSucc - a i.castSucc.castSucc)) +
      (a (Fin.last n).succ - a (Fin.last n).castSucc) = _
    rw [h]
    simp only [Fin.succ_last]
    ring

private theorem clamp_cell_eq {a b s : ℝ≥0} (ha : a ≤ s) (hb : s ≤ b) :
    max a (min b s) = s := by rw [min_eq_right hb, max_eq_right ha]

/-- On each refined cell, the original coefficient is the value at the left endpoint
of any original cell containing it. The formula also holds when the refined cell is cut. -/
theorem rank_clipped_transform_refined {n k : ℕ} {u : Fin (n + 1) → ℝ≥0}
    {v : Fin (k + 1) → ℝ≥0}
    (hu : Monotone u) (hv : Monotone v)
    (h0 : v 0 = u 0) (hT : v (Fin.last k) = u (Fin.last n))
    (j : Fin k → Fin n)
    (hj : ∀ i, u (j i).castSucc ≤ v i.castSucc ∧ v i.succ ≤ u (j i).succ)
    (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    rankClippedTransform u x t =
      ∑ i : Fin k, x (u (j i).castSucc) * (x (min t (v i.succ)) - x (min t (v i.castSucc))) := by
  classical
  let a (l : Fin n) (s : ℝ≥0) := x (min t (max (u l.castSucc) (min (u l.succ) s)))
  have ha0 (l : Fin n) : a l (v 0) = x (min t (u l.castSucc)) := by
    simp only [a, h0, max_eq_left ((min_le_right _ _).trans (hu (Fin.zero_le l.castSucc)))]
  have haT (l : Fin n) : a l (v (Fin.last k)) = x (min t (u l.succ)) := by
    simp only [a, hT, min_eq_left (hu (Fin.le_last l.succ)),
      max_eq_right (hu (Fin.castSucc_le_succ l))]
  calc
    rankClippedTransform u x t =
        ∑ l : Fin n, ∑ i : Fin k, x (u l.castSucc) * (a l (v i.succ) - a l (v i.castSucc)) := by
      unfold rankClippedTransform
      apply Finset.sum_congr rfl
      intro l _
      have ht := sum_fin_sub_adjacent (a l ∘ v)
      simp only [Function.comp_apply, ha0, haT] at ht
      rw [← Finset.mul_sum, ht]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (j i)]
      · have hv' := hv (Fin.castSucc_le_succ i)
        simp only [a, clamp_cell_eq ((hj i).1.trans hv') (hj i).2,
          clamp_cell_eq (hj i).1 (hv'.trans (hj i).2)]
      · intro l _ hl
        have hv' := hv (Fin.castSucc_le_succ i)
        rcases lt_or_gt_of_ne hl with h | h
        · have hb : u l.succ ≤ v i.castSucc :=
            (hu (by simpa using Nat.succ_le_of_lt h)).trans (hj i).1
          simp only [a, min_eq_left (hb.trans hv'), min_eq_left hb, sub_self, mul_zero]
        · have hb : v i.succ ≤ u l.castSucc :=
            (hj i).2.trans (hu (by simpa using Nat.succ_le_of_lt h))
          simp only [a, max_eq_left ((min_le_right _ _).trans hb),
            max_eq_left ((min_le_right _ _).trans (hv'.trans hb)), sub_self, mul_zero]
      · simp

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}

private theorem clipped_cell_martingale (hX : Martingale X ℱ P)
    {a b : ℝ≥0} (hab : a ≤ b) (hb : ∀ s ≤ b, MemLp (X s) 4 P)
    {c : Ω → ℝ} (hc : StronglyMeasurable[ℱ a] c) (hc4 : MemLp c 4 P) :
    Martingale (fun t w => c w * (X (min t b) w - X (min t a) w)) ℱ P := by
  let f (t : ℝ≥0) : Ω → ℝ := c * (X (min t b) - X (min t a))
  have hzero {t : ℝ≥0} (ht : t ≤ a) : f t = 0 := by
    simp only [f, min_eq_left ht, min_eq_left (ht.trans hab), sub_self, mul_zero]
  have hafter {t : ℝ≥0} (ht : a ≤ t) : f t = c * (X (min t b) - X a) := by
    simp only [f, min_eq_right ht]
  have hint (t : ℝ≥0) : Integrable (f t) P :=
    (rank_square_memLp_mul hc4 ((hb _ (min_le_right _ _)).sub
      (hb _ ((min_le_right _ _).trans hab)))).integrable (by norm_num)
  change Martingale f ℱ P
  refine ⟨?_, ?_⟩
  · intro t
    rcases le_total t a with ht | ht
    · rw [hzero ht]
      exact stronglyMeasurable_zero
    · rw [hafter ht]
      exact (hc.mono (ℱ.mono ht)).mul
        (((hX.stronglyMeasurable _).mono (ℱ.mono (min_le_left _ _))).sub
          ((hX.stronglyMeasurable _).mono (ℱ.mono ht)))
  · intro s t hst
    rcases le_total t a with ht | ht
    · rw [hzero ht, hzero (hst.trans ht), condExp_zero]
    · have hcond (r : ℝ≥0) (hr : a ≤ r) (hrt : r ≤ min t b) :
          P[f t | ℱ r] =ᵐ[P] c * (X r - X a) := by
        have hprod := hint t
        rw [hafter ht] at hprod ⊢
        have hinc := (hX.integrable (min t b)).sub (hX.integrable a)
        have hsub := condExp_sub (hX.integrable (min t b)) (hX.integrable a) (ℱ r)
        rw [condExp_of_stronglyMeasurable (ℱ.le r)
          ((hX.stronglyMeasurable a).mono (ℱ.mono hr)) (hX.integrable a)] at hsub
        filter_upwards [condExp_mul_of_stronglyMeasurable_left
          (hc.mono (ℱ.mono hr)) hprod hinc, hsub, hX.condExp_ae_eq hrt] with w h₁ h₂ h₃
        simp only [h₁, h₂, h₃, Pi.mul_apply, Pi.sub_apply]
      rcases le_total s a with hs | hs
      · rw [hzero hs]
        refine (condExp_condExp_of_le (ℱ.mono hs) (ℱ.le a)).symm.trans ?_
        have h := hcond a le_rfl (le_min ht hab)
        simp only [sub_self, mul_zero] at h
        exact (condExp_congr_ae h).trans (EventuallyEq.of_eq condExp_zero)
      · rcases le_total s b with hsb | hsb
        · rw [hafter hs, min_eq_left hsb]
          exact hcond s hs (le_min hst hsb)
        · rw [hafter hs, hafter ht, min_eq_right hsb, min_eq_right (hsb.trans hst)]
          rw [condExp_of_stronglyMeasurable (ℱ.le s)
            ((hc.mono (ℱ.mono hs)).mul
              (((hX.stronglyMeasurable _).mono (ℱ.mono hsb)).sub
                ((hX.stronglyMeasurable _).mono (ℱ.mono hs))))]
          simpa only [hafter ht, min_eq_right (hsb.trans hst)] using hint t

/-- The clipped left-point sum is a martingale on the original filtration. -/
theorem rank_clipped_transform_martingale {n : ℕ} {u : Fin (n + 1) → ℝ≥0}
    (hu : Monotone u) (hX : Martingale X ℱ P)
    (hval : ∀ s ≤ u (Fin.last n), MemLp (X s) 4 P) :
    Martingale (fun t w => rankClippedTransform u (fun s => X s w) t) ℱ P := by
  classical
  let f (i : Fin n) (t : ℝ≥0) (w : Ω) :=
    X (u i.castSucc) w * (X (min t (u i.succ)) w - X (min t (u i.castSucc)) w)
  have hi (i : Fin n) : Martingale (f i) ℱ P :=
    clipped_cell_martingale hX (hu (Fin.castSucc_le_succ i))
      (fun s hs => hval s (hs.trans (hu (Fin.le_last _))))
      (hX.stronglyMeasurable _) (hval _ (hu (Fin.le_last _)))
  have hsum (A : Finset (Fin n)) : Martingale (∑ i ∈ A, f i) ℱ P := by
    induction A using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact martingale_zero (E := ℝ) ℱ P
    | insert i A hiA ih => rw [Finset.sum_insert hiA]; exact (hi i).add ih
  convert hsum Finset.univ using 1
  funext t w
  simp only [rankClippedTransform, Finset.sum_apply, f]

end FPPFluctuations.Landscape.Rank
