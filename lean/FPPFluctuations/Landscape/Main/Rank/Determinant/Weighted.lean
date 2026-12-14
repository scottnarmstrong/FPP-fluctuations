module

public import FPPFluctuations.Landscape.Main.Rank.Determinant.Grids
public import FPPFluctuations.Landscape.Main.Rank.Determinant.Energy
import FPPFluctuations.Landscape.Main.Rank.Determinant.Quadratic
import FPPFluctuations.Landscape.Main.Rank.Determinant.Oscillation

/-! Freezing the quadratic determinant coefficients on a coarse grid (ls:618). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω]

/-- Difference of the two products on one cell, with the columns interchanged. -/
noncomputable def rankDetSwap (X : ι → ℝ≥0 → Ω → ℝ) (i j k l : ι)
    (a b : ℝ≥0) (w : Ω) : ℝ :=
  (X i b w - X i a w) * (X j b w - X j a w) -
    (X k b w - X k a w) * (X l b w - X l a w)

private theorem start_le {a b : ℝ≥0} {n i : ℕ} :
    a ≤ rankDetGrid a b n i :=
  (rank_det_grid_zero a b n).ge.trans (rank_det_grid_mono a b n (Nat.zero_le i))

private theorem grid_le_end {a b : ℝ≥0} (hab : a ≤ b) {n i : ℕ}
    (hn : 0 < n) (hi : i ≤ n) : rankDetGrid a b n i ≤ b :=
  (rank_det_grid_mono a b n hi).trans_eq (rank_det_grid_end hab hn)

private theorem sum_bound {κ : Type*} [Fintype κ] {P : Measure Ω} (f : κ → Ω → ℝ) :
    eLpNorm (fun w => ∑ i, f i w) 1 P ≤ ∑ i, eLpNorm (f i) 1 P := by
  convert eLpNorm_sum_le (μ := P) (s := Finset.univ) (f := f) (p := 1) le_rfl using 2
  funext w
  rw [Finset.sum_apply]

private theorem cell_sum_norm_bound [Fintype ι] {P : Measure Ω} {X : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ e t, AEMeasurable (X e t) P) (i j k l : ι)
    {n : ℕ} (u : Fin (n + 1) → ℝ≥0)
    (E : Ω → ℝ) (hE : E = fun w => ∑ x : Fin n,
      rankDetCellEnergy X (u x.castSucc) (u x.succ) w) (hmE : MemLp E 2 P) :
    MemLp (fun w => ∑ x : Fin n, rankDetSwap X i j k l (u x.castSucc) (u x.succ) w) 2 P ∧
    eLpNorm (fun w => ∑ x : Fin n, rankDetSwap X i j k l (u x.castSucc) (u x.succ) w)
      2 P ≤ 2 * eLpNorm E 2 P := by
  let D (w : Ω) := ∑ x : Fin n, rankDetSwap X i j k l (u x.castSucc) (u x.succ) w
  have hD (x : Fin n) : AEMeasurable (rankDetSwap X i j k l (u x.castSucc) (u x.succ)) P :=
    (((hX i _).sub (hX i _)).mul ((hX j _).sub (hX j _))).sub
      (((hX k _).sub (hX k _)).mul ((hX l _).sub (hX l _)))
  have hmD : AEStronglyMeasurable D P := by
    apply AEMeasurable.aestronglyMeasurable
    exact Finset.aemeasurable_fun_sum Finset.univ fun x _ => hD x
  have hb : ∀ᵐ w ∂P, ‖D w‖ ≤ 2 * E w := ae_of_all _ fun w => by
    rw [hE, Real.norm_eq_abs, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
      rank_det_cellEnergy_swap_bound X _ _ w i j k l)
  refine ⟨(hmE.const_mul 2).mono' hmD hb, (eLpNorm_mono_ae_real hmD hb).trans ?_⟩
  have h := eLpNorm_const_smul_le (c := (2 : ℝ)) (f := E) (p := 2) (μ := P)
  change eLpNorm (fun w => 2 * E w) 2 P ≤ _ at h
  simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] using h

private theorem frozen_cell_limit [Fintype ι] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ι → ℝ≥0 → Ω → ℝ} (hX : ∀ e t, AEMeasurable (X e t) P)
    (i j k l : ι) {s t : ℝ≥0}
    (hlim : TendstoInMeasure P (fun n w => ∑ v : Fin (n + 1),
      rankDetSwap X i j k l (rankDetGrid s t (n + 1) v)
        (rankDetGrid s t (n + 1) (v.val + 1)) w) atTop 0)
    {C : ℝ≥0∞} (hC : C < ∞)
    (hE : ∀ n : ℕ, MemLp (fun w => ∑ v : Fin (n + 1),
      rankDetCellEnergy X (rankDetGrid s t (n + 1) v)
        (rankDetGrid s t (n + 1) (v.val + 1)) w) 2 P ∧
      eLpNorm (fun w => ∑ v : Fin (n + 1),
        rankDetCellEnergy X (rankDetGrid s t (n + 1) v)
          (rankDetGrid s t (n + 1) (v.val + 1)) w) 2 P ≤ C)
    {d : Ω → ℝ} (hd : MemLp d 4 P) :
    Tendsto (fun n => eLpNorm (fun w => d w * ∑ v : Fin (n + 1),
      rankDetSwap X i j k l (rankDetGrid s t (n + 1) v)
        (rankDetGrid s t (n + 1) (v.val + 1)) w) 1 P) atTop (𝓝 0) := by
  have hnorm (n : ℕ) := cell_sum_norm_bound hX i j k l
    (fun (v : Fin (n + 2)) => rankDetGrid s t (n + 1) v) _ rfl (hE n).1
  exact rank_det_fixed_weight_tendsto_L1 (fun n => (hnorm n).1)
    (ENNReal.mul_lt_top (by norm_num : (2 : ℝ≥0∞) < ∞) hC)
    (fun n => (hnorm n).2.trans (mul_le_mul' le_rfl (hE n).2)) hlim hd

private noncomputable def coarseGrid (a b : ℝ≥0) (m u : ℕ) :=
  rankDetGrid a b (m + 1) u

private noncomputable def fineGrid (a b : ℝ≥0) (m : ℕ) (u : Fin (m + 1)) (n v : ℕ) :=
  rankDetGrid (coarseGrid a b m u) (coarseGrid a b m (u.val + 1)) (n + 1) v

private theorem freezing_error [Fintype ι] {P : Measure Ω}
    {X : ι → ℝ≥0 → Ω → ℝ} (hX : ∀ e t, AEMeasurable (X e t) P)
    (i j k l : ι) {a b : ℝ≥0} (hab : a ≤ b) (m n : ℕ)
    (c : ℝ≥0 → Ω → ℝ) (hcm : ∀ t ≤ b, AEMeasurable (c t) P)
    (Z : Ω → ℝ) (hZm : AEMeasurable Z P) (hZ0 : ∀ w, 0 ≤ Z w)
    (hZbound : ∀ (u : Fin (m + 1)) (v : Fin (n + 1)) w,
      |c (fineGrid a b m u n v) w - c (coarseGrid a b m u) w| ≤ Z w)
    {C : ℝ≥0∞}
    (hE : ∀ (n : ℕ) (u : Fin (n + 1) → ℝ≥0), Monotone u → (∀ i, u i ≤ b) →
      MemLp (fun w => ∑ i : Fin n, rankDetCellEnergy X (u i.castSucc) (u i.succ) w) 2 P ∧
      eLpNorm (fun w => ∑ i : Fin n, rankDetCellEnergy X (u i.castSucc) (u i.succ) w) 2 P ≤ C) :
    eLpNorm (fun w => ∑ u : Fin (m + 1), ∑ v : Fin (n + 1),
      (c (fineGrid a b m u n v) w - c (coarseGrid a b m u) w) *
        rankDetSwap X i j k l (fineGrid a b m u n v) (fineGrid a b m u n (v.val + 1)) w)
      1 P ≤ eLpNorm Z 2 P * (2 * C) := by
    let A := coarseGrid a b
    let G := fineGrid a b
    let D (u : Fin (m + 1)) (v : Fin (n + 1)) :=
      rankDetSwap X i j k l (G m u n v) (G m u n (v.val + 1))
    let err (w : Ω) := ∑ u : Fin (m + 1), ∑ v : Fin (n + 1),
      (c (G m u n v) w - c (A m u) w) * D u v w
    have hAB (u : Fin (m + 1)) : A m u ≤ A m (u.val + 1) :=
      rank_det_grid_mono a b _ (Nat.le_succ _)
    have hAc (u : Fin (m + 1)) : A m u ≤ b :=
      grid_le_end hab (Nat.succ_pos m) (Nat.le_of_lt u.isLt)
    have hG (u : Fin (m + 1)) (v : Fin (n + 1)) : G m u n v ≤ b :=
      (grid_le_end (hAB u) (Nat.succ_pos n) (Nat.le_of_lt v.isLt)).trans
        (grid_le_end hab (Nat.succ_pos m) u.isLt)
    have hDm (u : Fin (m + 1)) (v : Fin (n + 1)) : AEMeasurable (D u v) P :=
      (((hX i _).sub (hX i _)).mul ((hX j _).sub (hX j _))).sub
        (((hX k _).sub (hX k _)).mul ((hX l _).sub (hX l _)))
    let N := (m + 1) * (n + 1)
    let E (w : Ω) := ∑ x : Fin N, rankDetCellEnergy X
      (rankDetGrid a b N x) (rankDetGrid a b N (x.val + 1)) w
    have hN : 0 < N := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hEf := hE N (fun x => rankDetGrid a b N x) (fun _ _ hxy => rank_det_grid_mono _ _ _ hxy)
      (fun x => grid_le_end hab hN (Nat.le_of_lt_succ x.isLt))
    have hm : AEStronglyMeasurable err P := (Finset.aemeasurable_fun_sum Finset.univ
      fun (u : Fin (m + 1)) _ => Finset.aemeasurable_fun_sum Finset.univ
      fun (v : Fin (n + 1)) _ => ((hcm _ (hG u v)).sub (hcm _ (hAc u))).mul (hDm u v))
        |>.aestronglyMeasurable
    have hprod := rank_det_eLpNorm_one_le_mul hm hZm.aestronglyMeasurable
      ((hEf.1.const_mul 2).aestronglyMeasurable) (V := fun w => 2 * E w)
    have hpow : eLpNorm (fun w => 2 * E w) 2 P ≤ 2 * C := by
      have h := eLpNorm_const_smul_le (c := (2 : ℝ)) (f := E) (p := 2) (μ := P)
      change eLpNorm (fun w => 2 * E w) 2 P ≤ _ at h
      simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat] using h.trans (mul_le_mul' le_rfl hEf.2)
    refine (hprod fun w => ?_).trans (mul_le_mul' le_rfl hpow)
    have he : E w = ∑ u : Fin (m + 1), ∑ v : Fin (n + 1),
        rankDetCellEnergy X (G m u n v) (G m u n (v.val + 1)) w :=
      (rank_det_grid_sum_refine hab (Nat.succ_pos m) (Nat.succ_pos n)
        (fun s t => rankDetCellEnergy X s t w)).symm
    rw [he, ← mul_assoc, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    have hz := hZbound u v w
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hz (rank_det_cellEnergy_swap_bound X _ _ w i j k l)
      (abs_nonneg _) (hZ0 w)

/-- Uniformly fine refinements of a coarse uniform grid. Taking the coarse mesh to zero
makes the predictably weighted swapped sums small in first mean. -/
theorem rank_det_weighted_swap [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : ι → ℝ≥0 → Ω → ℝ}
    (hX : ∀ e, Martingale (X e) ℱ P)
    (hcont : ∀ e w, Continuous (fun t => X e t w))
    {a b : ℝ≥0} (hab : a ≤ b)
    (hmax : ∀ e, MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) b, |X e t w|) 4 P)
    (i j k l : ι)
    (hcancel : ∀ {s t : ℝ≥0} {p : ℕ → ℕ} {π : ∀ n : ℕ, Fin (p n + 2) → ℝ≥0},
      RankIntervalPartitions s t p π →
      TendstoInMeasure P (fun n w => ∑ v : Fin (p n + 1),
        rankDetSwap X i j k l (π n v.castSucc) (π n v.succ) w) atTop 0)
    {c : ℝ≥0 → Ω → ℝ} (hc : ∀ w, Continuous (fun t => c t w))
    (hcm : ∀ t ≤ b, MemLp (c t) 4 P)
    {B : Ω → ℝ} (hB : MemLp B 2 P) (hb : ∀ t ≤ b, ∀ w, |c t w| ≤ B w) :
    ∀ ε > (0 : ℝ≥0∞), ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun w => ∑ x : Fin ((m + 1) * (n + 1)),
        c (rankDetGrid a b ((m + 1) * (n + 1)) x) w *
        rankDetSwap X i j k l (rankDetGrid a b ((m + 1) * (n + 1)) x)
          (rankDetGrid a b ((m + 1) * (n + 1)) (x.val + 1)) w) 1 P ≤ ε := by
  have hPm (e : ι) (t : ℝ≥0) : AEMeasurable (X e t) P := (hX e).integrable t |>.aemeasurable
  obtain ⟨C, hC, hE⟩ := rank_det_cellEnergy_uniform (P := P) hX hcont b hmax
  let A (m : ℕ) (u : ℕ) := rankDetGrid a b (m + 1) u
  let G (m : ℕ) (u : Fin (m + 1)) (n : ℕ) (v : ℕ) :=
    rankDetGrid (A m u) (A m (u.val + 1)) (n + 1) v
  have hAB (m : ℕ) (u : Fin (m + 1)) : A m u ≤ A m (u.val + 1) :=
    rank_det_grid_mono a b _ (Nat.le_succ _)
  have hA (m : ℕ) (u : Fin (m + 1)) : A m (u.val + 1) ≤ b :=
    grid_le_end hab (Nat.succ_pos m) u.isLt
  have hG (m : ℕ) (u : Fin (m + 1)) (n v : ℕ) (hv : v ≤ n + 1) : G m u n v ≤ b :=
    (grid_le_end (hAB m u) (Nat.succ_pos n) hv).trans (hA m u)
  have hAc (m : ℕ) (u : Fin (m + 1)) : A m u ≤ b := (hAB m u).trans (hA m u)
  let pairs := ℕ × ℕ × ℕ
  let U (m : ℕ) (z : pairs) := if hu : z.1 < m + 1 then G m ⟨z.1, hu⟩ z.2.1
    (min z.2.2 (z.2.1 + 1)) else a
  let V (m : ℕ) (z : pairs) := if z.1 < m + 1 then A m z.1 else a
  have hgridMesh (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ z,
      dist (U m z) (V m z) < ε := by
    have hlim := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) ((b : ℝ) - a)
    have hlim' := hlim.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)
    filter_upwards [hlim'.eventually (gt_mem_nhds hε)] with m hm z
    by_cases hz : z.1 < m + 1
    · simp only [U, V, dite_eq_left hz, ite_eq_left hz]
      let u : Fin (m + 1) := ⟨z.1, hz⟩
      have hlow : A m u ≤ G m u z.2.1 (min z.2.2 (z.2.1 + 1)) :=
        start_le
      have hup := grid_le_end (hAB m u) (Nat.succ_pos z.2.1) (min_le_right z.2.2 _)
      change |(G m u z.2.1 (min z.2.2 (z.2.1 + 1)) : ℝ) - A m u| < ε
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hlow))]
      refine (sub_le_sub_right (NNReal.coe_le_coe.mpr hup) _).trans_lt ?_
      dsimp only [A]
      rw [rank_det_grid_span hab (Nat.succ_pos m)]
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one] using hm
    · simpa only [U, V, dite_eq_right hz, ite_eq_right hz, dist_self] using hε
  obtain ⟨Z, hZm, hZ0, hZB, hZbound, hZlim⟩ :=
    rank_det_exists_oscillation
      (P := P) (X := fun t => c (min t b)) (fun t => (hcm _ (min_le_right _ _)).aemeasurable)
      (fun w => (hc w).comp (continuous_id.min continuous_const))
      (fun t _ w => hb _ (min_le_right t b) w) U V
      (fun m z => by
        by_cases hz : z.1 < m + 1
        · simpa only [U, dite_eq_left hz] using
            hG m ⟨z.1, hz⟩ z.2.1 _ (min_le_right z.2.2 _)
        · simpa only [U, dite_eq_right hz] using hab)
      (fun m z => by
        by_cases hz : z.1 < m + 1
        · simpa only [V, ite_eq_left hz] using hAc m ⟨z.1, hz⟩
        · simpa only [V, ite_eq_right hz] using hab) hgridMesh
  have hZnorm := rank_det_dominated_L2 (hB.const_mul 2)
    (fun n => (hZm n).aestronglyMeasurable)
    (fun n w => by rw [abs_of_nonneg (hZ0 n w)]; exact hZB n w) hZlim
  let D (m : ℕ) (u : Fin (m + 1)) (n : ℕ) (v : Fin (n + 1)) :=
    rankDetSwap X i j k l (G m u n v) (G m u n (v.val + 1))
  let coarse (m : ℕ) (n : ℕ) (w : Ω) :=
    ∑ u : Fin (m + 1), c (A m u) w * ∑ v : Fin (n + 1), D m u n v w
  let err (m : ℕ) (n : ℕ) (w : Ω) := ∑ u : Fin (m + 1), ∑ v : Fin (n + 1),
    (c (G m u n v) w - c (A m u) w) * D m u n v w
  have hcoarse (m : ℕ) : Tendsto (fun n => eLpNorm (coarse m n) 1 P) atTop (𝓝 0) := by
    have h (u : Fin (m + 1)) :
        Tendsto (fun n => eLpNorm (fun w =>
          c (A m u) w * ∑ v : Fin (n + 1), D m u n v w) 1 P) atTop (𝓝 0) := by
      have hcancel' := hcancel (p := id)
        (π := fun n (v : Fin (n + 2)) => G m u n v) (rank_det_grid_interval (hAB m u))
      exact frozen_cell_limit hPm i j k l hcancel' hC
        (fun n => hE (n + 1) (fun v => G m u n v)
          (fun _ _ hv => rank_det_grid_mono _ _ _ hv)
          (fun v => hG m u n v (Nat.le_of_lt_succ v.isLt)))
        (hcm _ (hAc m u))
    have hsum : Tendsto (fun n => ∑ u : Fin (m + 1), eLpNorm (fun w =>
        c (A m u) w * ∑ v : Fin (n + 1), D m u n v w) 1 P) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun u _ => h u)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hsum (fun _ => bot_le) (fun _ => sum_bound _)
  have herr (m n : ℕ) : eLpNorm (err m n) 1 P ≤ eLpNorm (Z m) 2 P * (2 * C) := by
    apply freezing_error hPm i j k l hab m n c (fun t ht => (hcm t ht).aemeasurable)
      (Z m) (hZm m) (hZ0 m) _ hE
    intro u v w
    have hz := hZbound m (u.val, n, v.val) w
    have hmin : min v.val (n + 1) = v.val := min_eq_left (Nat.le_of_lt v.isLt)
    change |c (G m u n v) w - c (A m u) w| ≤ Z m w
    simpa only [U, V, dite_eq_left u.isLt, ite_eq_left u.isLt, hmin,
      min_eq_left (hG m u n v (Nat.le_of_lt v.isLt)), min_eq_left (hAc m u)] using hz
  intro ε hε
  have hhalf : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hlim := ENNReal.Tendsto.mul_const (b := 2 * C) hZnorm
    (Or.inr (ENNReal.mul_lt_top (by norm_num) hC).ne)
  rw [zero_mul] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hhalf)] with m hm
  filter_upwards [(hcoarse m).eventually (gt_mem_nhds hhalf)] with n hn
  have heq : (fun w => ∑ x : Fin ((m + 1) * (n + 1)),
      c (rankDetGrid a b ((m + 1) * (n + 1)) x) w *
        rankDetSwap X i j k l (rankDetGrid a b ((m + 1) * (n + 1)) x)
        (rankDetGrid a b ((m + 1) * (n + 1)) (x.val + 1)) w) = coarse m n + err m n := by
    funext w
    rw [← rank_det_grid_sum_refine hab (Nat.succ_pos m) (Nat.succ_pos n)
      (fun s t => c s w * rankDetSwap X i j k l s t w)]
    simp only [Pi.add_apply, coarse, err, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    dsimp only [D, G]
    ring
  rw [heq]
  exact (eLpNorm_add_le le_rfl).trans (((add_le_add hn.le ((herr m n).trans hm.le))).trans_eq
    (ENNReal.add_halves ε))

end FPPFluctuations.Landscape.Rank
