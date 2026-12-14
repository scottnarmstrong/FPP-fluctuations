module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Rank.Step.Filtration
public import FPPFluctuations.Landscape.Main.Rank.Determinant.DetMoments
public import FPPFluctuations.Landscape.Main.Rank.Partition.Interval
import FPPFluctuations.Landscape.Main.Rank.Determinant.Cell
import FPPFluctuations.Landscape.Main.Rank.Determinant.Coefficients
import FPPFluctuations.Landscape.Main.Rank.Determinant.Oscillation
import FPPFluctuations.Landscape.Main.Rank.Determinant.Remainder
import FPPFluctuations.Landscape.Main.Rank.Determinant.Weighted
import FPPFluctuations.Landscape.Main.Rank.Determinant.Quadratic
import FPPFluctuations.Landscape.Main.Rank.Detalg.Cofactor
import FPPFluctuations.Landscape.Main.Rank.Expand.Expansion
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Order.Filter.Curry

/-! The determinant martingale from discrete increments and equality of the swapped
covariations (ls:600–619). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

private theorem setIntegral_limit_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter ι} {D : ι → Ω → ℝ} (hD : ∀ n, AEStronglyMeasurable (D n) P)
    (hlim : Tendsto (fun n => eLpNorm (D n) 1 P) l (𝓝 0)) (F : Set Ω) :
    Tendsto (fun n => ∫ w in F, D n w ∂P) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound (n : ι) : ‖∫ w in F, D n w ∂P‖ₑ ≤ eLpNorm (D n) 1 P := by
    calc
      ‖∫ w in F, D n w ∂P‖ₑ ≤ ∫⁻ w, ‖D n w‖ₑ ∂P.restrict F :=
        enorm_integral_le_lintegral_enorm _
      _ = eLpNorm (D n) 1 (P.restrict F) :=
        (eLpNorm_one_eq_lintegral_enorm (hD n).restrict).symm
      _ ≤ eLpNorm (D n) 1 P := eLpNorm_restrict_le _ _ _ _
  have hzero := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ => bot_le) hbound
  simpa only [Function.comp_def, Real.enorm_eq_ofReal_abs, Real.norm_eq_abs,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero

private theorem determinant_setIntegral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {k : ℕ}
    {M : ℝ≥0 → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hm : ∀ i j, Martingale (fun t w => M t w i j) ℱ P)
    (hc : ∀ i j w, Continuous (fun t => M t w i j))
    (hcancel : ∀ (i k' j l : Fin k) {s t : ℝ≥0} {p : ℕ → ℕ}
      {π : ∀ n : ℕ, Fin (p n + 2) → ℝ≥0}, RankIntervalPartitions s t p π →
      TendstoInMeasure P (fun n w => ∑ v : Fin (p n + 1),
        rankDetSwap (fun (ij : Fin k × Fin k) t w => M t w ij.1 ij.2)
          (i, j) (k', l) (i, l) (k', j) (π n v.castSucc) (π n v.succ) w) atTop 0)
    {a b : ℝ≥0} (hab : a ≤ b) (F : Set Ω) (hF : MeasurableSet[ℱ a] F)
    (hmax : ∀ i j (r : ℝ≥0∞), r < ∞ →
      MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) b, |M t w i j|) r P) :
    ∫ w in F, (M b w).det ∂P = ∫ w in F, (M a w).det ∂P := by
  classical
  obtain ⟨R, hR, hRb, hRm⟩ := rank_det_exists_entry_envelope hc b hmax
  have hR0 (w : Ω) : 0 ≤ R w := zero_le_one.trans (hR w)
  have hEm (t : ℝ≥0) (i j : Fin k) := (hm i j).integrable t |>.aemeasurable
  have hMr (t : ℝ≥0) (ht : t ≤ b) (i j : Fin k) {r : ℝ≥0∞} (hr : r < ∞) :
      MemLp (fun w => M t w i j) r P :=
    (hRm r hr).mono' (hEm t i j).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hRb t ht w i j)
  have hdet (t : ℝ≥0) (ht : t ≤ b) : Integrable (fun w => (M t w).det) P :=
    memLp_one_iff_integrable.mp (rank_det_eval_memLp (hEm t) hR0 (fun w => hRb t ht w)
      hRm ENNReal.one_lt_top)
  let X (ij : Fin k × Fin k) (t : ℝ≥0) (w : Ω) := M t w ij.1 ij.2
  let c (i k' j l : Fin k) (t : ℝ≥0) (w : Ω) := rankDetPairCoeff (M t w) i k' j l
  let B (w : Ω) := (k.factorial : ℝ) * R w ^ k
  have hBr (r : ℝ≥0∞) (hr : r < ∞) : MemLp B r P :=
    (rank_det_envelope_pow hR0 hRm k hr).const_mul _
  have hcb (i k' j l : Fin k) (t : ℝ≥0) (ht : t ≤ b) (w : Ω) :
      |c i k' j l t w| ≤ B w := rank_det_pairCoeff_abs_le (hR w) (hRb t ht w) i k' j l
  have hcm (i k' j l : Fin k) (t : ℝ≥0) (ht : t ≤ b) {r : ℝ≥0∞} (hr : r < ∞) :
      MemLp (c i k' j l t) r P :=
    (hBr r hr).mono' ((rank_det_pairCoeff_continuous i k' j l).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i => AEMeasurable.of_eval (hEm t i))).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hcb i k' j l t ht w)
  let D (s t : ℝ≥0) (w : Ω) := M t w - M s w
  have hWi {s t : ℝ≥0} (hs : s ≤ b) (ht : t ≤ b) (i k' j l : Fin k) :
      Integrable (rankDetWeight M i k' j l s t) P := by
    have hΔ (i j : Fin k) : MemLp (fun w => D s t w i j) 4 P :=
      (hMr t ht i j (by norm_num)).sub (hMr s hs i j (by norm_num))
    have hq := (rank_square_memLp_mul (hΔ i j) (hΔ k' l)).sub
      (rank_square_memLp_mul (hΔ i l) (hΔ k' j))
    exact rank_square_integrable_mul (hcm _ _ _ _ s hs (by norm_num)) hq
  have hHi {s t : ℝ≥0} (hs : s ≤ b) (ht : t ≤ b) :
      Integrable (fun w => rankDetHigher (M s w) (D s t w)) P := by
    refine integrable_finsetSum _ fun S _ => memLp_one_iff_integrable.mp ?_
    have hRt (r : ℝ≥0∞) (hr : r < ∞) : MemLp (fun w => 2 * R w) r P :=
      (hRm r hr).const_mul 2
    refine rank_det_eval_memLp (R := fun w => 2 * R w) ?_
      (fun w => mul_nonneg (by norm_num) (hR0 w)) ?_ hRt ENNReal.one_lt_top
    · intro i j
      by_cases hj : j ∈ S
      · simpa only [rankDetMixed, Matrix.of_apply, hj, ite_true, D, Matrix.sub_apply] using
          (show AEMeasurable (fun w => M t w i j - M s w i j) P from (hEm t i j).sub (hEm s i j))
      · simpa only [rankDetMixed, Matrix.of_apply, hj, ite_false] using hEm s i j
    · intro w i j
      by_cases hj : j ∈ S
      · simpa only [rankDetMixed, Matrix.of_apply, hj, ite_true, D, Matrix.sub_apply, two_mul] using
          (abs_sub _ _).trans (add_le_add (hRb t ht w i j) (hRb s hs w i j))
      · simpa only [rankDetMixed, Matrix.of_apply, hj, ite_false] using
          (hRb s hs w i j).trans (by have := hR w; linarith)
  have hcell {s t : ℝ≥0} (has : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :=
    rank_det_cell_setIntegral hm hR hRm has hst (hRb s (hst.trans ht)) (hRb t ht)
      (hWi (hst.trans ht) ht) (hHi (hst.trans ht) ht) F hF
  let g (n v : ℕ) := rankDetGrid a b (n + 1) v
  let H (n : ℕ) (w : Ω) := ∑ v : Fin (n + 1), rankDetHigher (M (g n v) w)
    (D (g n v) (g n (v.val + 1)) w)
  let J (i k' j l : Fin k) (n : ℕ) (w : Ω) := ∑ v : Fin (n + 1),
    rankDetWeight M i k' j l (g n v) (g n (v.val + 1)) w
  have hg (n v : ℕ) (hv : v ≤ n + 1) : g n v ≤ b :=
    (rank_det_grid_mono _ _ _ hv).trans_eq (rank_det_grid_end hab (Nat.succ_pos n))
  have hHH (n : ℕ) : Integrable (H n) P := integrable_finsetSum _ fun v _ =>
    hHi (hg n v (Nat.le_of_lt v.isLt)) (hg n _ v.isLt)
  have hJJ (i k' j l : Fin k) (n : ℕ) : Integrable (J i k' j l n) P :=
    integrable_finsetSum _ fun v _ => hWi (hg n v (Nat.le_of_lt v.isLt)) (hg n _ v.isLt) i k' j l
  have htel (n : ℕ) :
      (∫ w in F, (M b w).det ∂P) - (∫ w in F, (M a w).det ∂P) =
        (∑ j : Fin k, ∑ l ∈ Finset.univ.filter (fun l => j < l),
          ∑ i : Fin k, ∑ k' ∈ Finset.univ.filter (fun k' => i < k'),
            ∫ w in F, J i k' j l n w ∂P) + ∫ w in F, H n w ∂P := by
    have hsum (w : Ω) : (∑ v : Fin (n + 1), ((M (g n (v.val + 1)) w).det -
        (M (g n v) w).det)) = (M b w).det - (M a w).det := by
      rw [rank_det_grid_sum_sub (fun v => (M (g n v) w).det)]
      simp only [g, rank_det_grid_end hab (Nat.succ_pos n), rank_det_grid_zero]
    rw [← integral_sub (hdet b le_rfl).integrableOn (hdet a hab).integrableOn]
    simp_rw [← hsum]
    have hIncr (v : Fin (n + 1)) :
        Integrable (fun w => (M (g n (v.val + 1)) w).det - (M (g n v) w).det)
          (P.restrict F) :=
      ((hdet _ (hg n _ v.isLt)).sub (hdet _ (hg n v (Nat.le_of_lt v.isLt)))).integrableOn
    rw [integral_finsetSum Finset.univ (fun v _ => hIncr v)]
    have hstep (v : Fin (n + 1)) :
        (∫ w in F, (M (g n (v.val + 1)) w).det - (M (g n v) w).det ∂P) =
          (∑ j : Fin k, ∑ l ∈ Finset.univ.filter (fun l => j < l),
            ∑ i : Fin k, ∑ k' ∈ Finset.univ.filter (fun k' => i < k'),
              ∫ w in F, rankDetWeight M i k' j l (g n v) (g n (v.val + 1)) w ∂P) +
            ∫ w in F, rankDetHigher (M (g n v) w) (D (g n v) (g n (v.val + 1)) w) ∂P :=
      hcell ((rank_det_grid_zero a b (n + 1)).ge.trans
        (rank_det_grid_mono a b _ (Nat.zero_le v.val)))
        (rank_det_grid_mono a b _ (Nat.le_succ v.val)) (hg n (v.val + 1) v.isLt)
    simp_rw [hstep]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k' _ =>
        (integral_finsetSum Finset.univ fun (v : Fin (n + 1)) _ => (hWi (hg n v (Nat.le_of_lt v.isLt)) (hg n _ v.isLt)
          i k' j l).integrableOn).symm
    · exact (integral_finsetSum Finset.univ fun (v : Fin (n + 1)) _ => (hHi (hg n v (Nat.le_of_lt v.isLt))
        (hg n _ v.isLt)).integrableOn).symm
  let lF := (atTop : Filter ℕ).curry (atTop : Filter ℕ)
  let : NeBot lF := ⟨fun h => by
    have hfalse := eventually_false_iff_eq_bot.mpr h
    change ∀ᶠ _ : ℕ in atTop, ∀ᶠ _ : ℕ in atTop, False at hfalse
    obtain ⟨_, hm⟩ := hfalse.exists
    exact hm.exists.choose_spec⟩
  let N (mn : ℕ × ℕ) := (mn.1 + 1) * (mn.2 + 1) - 1
  have hN (mn : ℕ × ℕ) : N mn + 1 = (mn.1 + 1) * (mn.2 + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have hNl : Tendsto N lF atTop := by
    apply tendsto_atTop.mpr
    intro b
    change ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, b ≤ N (m, n)
    exact Eventually.of_forall fun m => (eventually_ge_atTop b).mono fun n hn =>
      hn.trans (by
        have h := Nat.mul_le_mul_right (n + 1) (show 1 ≤ m + 1 by omega)
        simp only [one_mul] at h
        dsimp only [N]
        omega)
  have hHlim := setIntegral_limit_zero (fun mn => (hHH (N mn)).aestronglyMeasurable)
    ((rank_det_higher_tendsto_L1 hm hc hab (fun i j => hmax i j 4 (by norm_num))
      hR hRb hRm).comp hNl) F
  have hJlim (i k' j l : Fin k) :
      Tendsto (fun mn => ∫ w in F, J i k' j l (N mn) w ∂P) lF (𝓝 0) := by
    apply setIntegral_limit_zero (fun mn => (hJJ i k' j l (N mn)).aestronglyMeasurable) _ F
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    change ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, eLpNorm (J i k' j l (N (m, n))) 1 P ≤ ε
    have h := rank_det_weighted_swap (X := X) (c := c i k' j l) (B := B) (fun ij => hm ij.1 ij.2)
      (fun ij => hc ij.1 ij.2) hab (fun ij => hmax ij.1 ij.2 4 (by norm_num))
      (i, j) (k', l) (i, l) (k', j) (fun hπ => hcancel i k' j l hπ)
      (fun w => (rank_det_pairCoeff_continuous i k' j l).comp
        (continuous_pi fun i => continuous_pi fun j => hc i j w))
      (fun t ht => hcm i k' j l t ht (by norm_num)) (hBr 2 (by norm_num)) (hcb i k' j l)
      ε hε
    filter_upwards [h] with m hm
    filter_upwards [hm] with n hn
    change eLpNorm (fun w => ∑ v : Fin (N (m, n) + 1),
      rankDetWeight M i k' j l (g (N (m, n)) v) (g (N (m, n)) (v.val + 1)) w) 1 P ≤ ε
    dsimp only [g]
    rw [hN (m, n)]
    exact hn
  have hsumlim : Tendsto (fun mn => ∑ j : Fin k, ∑ l ∈ Finset.univ.filter (fun l => j < l),
      ∑ i : Fin k, ∑ k' ∈ Finset.univ.filter (fun k' => i < k'),
        ∫ w in F, J i k' j l (N mn) w ∂P) lF (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ =>
      tendsto_finsetSum (Finset.univ.filter (fun l => j < l)) (fun l _ =>
        tendsto_finsetSum Finset.univ (fun i _ =>
          tendsto_finsetSum (Finset.univ.filter (fun k' => i < k')) (fun k' _ => hJlim i k' j l))))
  have hlim := hsumlim.add hHlim
  have hzero : (∫ w in F, (M b w).det ∂P) - (∫ w in F, (M a w).det ∂P) = 0 := by
    apply tendsto_nhds_unique (l := lF) (f := fun _ => _)
    · exact tendsto_const_nhds
    · simpa only [zero_add, ← htel] using hlim
  exact sub_eq_zero.mp hzero

private theorem stronglyMeasurable_det {Ω : Type*} {m : MeasurableSpace Ω}
    {k : ℕ} {A : Ω → Matrix (Fin k) (Fin k) ℝ}
    (hA : ∀ i j, StronglyMeasurable[m] (fun w => A w i j)) :
    StronglyMeasurable[m] (fun w => (A w).det) := by
  have hm : Measurable[m] A := @Measurable.of_eval_matrix _ _ _ _ Ω m _
    (fun i j => (hA i j).measurable)
  have hc : Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) :=
    continuous_id.matrix_det
  exact (hc.measurable.comp hm).stronglyMeasurable

/-- The determinant martingale and its all-times discount identity, conditional on the
simultaneous entry versions and their swapped covariation equality. -/
theorem rank_wedgeTest_det_martingale_of_inputs
    (h_rank_exists_wedgeTest_versions :
      ∀ {p q : ℕ} (μ : FieldLaw) (_hμ : continuum_criterion μ)
        (f : FiniteWedge) (lam : Fin p → PositiveParameter) (nu : Fin q → PositiveParameter),
        ∃ M : ℝ≥0 → Field → Matrix (Fin p) (Fin q) ℝ,
          IsRankWedgeTestVersion μ f lam nu M ∧
          ∀ (i : Fin p) (j : Fin q),
            Martingale (fun t K => M t K i j) (rankFieldFiltration μ) (μ : Measure Field).completion ∧
            (∀ K, Continuous (fun t => M t K i j)) ∧
            ∀ (T : ℝ≥0) (r : ℝ≥0∞), r < ∞ →
              MemLp (fun K => ⨆ t : Icc (0 : ℝ≥0) T, |M t K i j|) r
                (μ : Measure Field).completion)
    (h_rank_wedgeTest_brackets_eq :
      ∀ {p q : ℕ} (μ : FieldLaw) (_hμ : continuum_criterion μ)
        (f : FiniteWedge) (lam : Fin p → PositiveParameter) (nu : Fin q → PositiveParameter)
        (M : ℝ≥0 → Field → Matrix (Fin p) (Fin q) ℝ) (_hM : IsRankWedgeTestVersion μ f lam nu M)
        (i k : Fin p) (j l : Fin q),
        ∃ Q : ℝ≥0 → Field → ℝ,
          IsRankCovariation (μ : Measure Field) (fun t K => M t K i j) (fun t K => M t K k l) Q ∧
          IsRankCovariation (μ : Measure Field) (fun t K => M t K i l) (fun t K => M t K k j) Q)
    {k : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (lam nu : Fin k → PositiveParameter) :
    ∃ M : ℝ≥0 → Field → Matrix (Fin k) (Fin k) ℝ,
      IsRankWedgeTestVersion μ f lam nu M ∧
      Martingale (fun t K => (M t K).det) (rankFieldFiltration μ) (μ : Measure Field).completion ∧
      (∀ K, Continuous (fun t => (M t K).det)) ∧
      (∀ (T : ℝ≥0) (p : ℝ), 0 < p →
        Integrable (fun K => (⨆ t : Icc (0 : ℝ≥0) T, |(M t K).det|) ^ p)
          (μ : Measure Field).completion) ∧
      ∀ᵐ K ∂(μ : Measure Field), ∀ t : ℝ≥0,
        (M t K).det =
          Real.exp (-(t : ℝ) / 3 * ∑ i, ((lam i).1 ^ 3 + (nu i).1 ^ 3)) *
          (Matrix.of fun i j =>
            if ht : 0 < (t : ℝ) then
              (rankProfileTest (lam i) (nu j) (evolveWedgeProfile f 0 t ht K)).toReal
            else (rankGridTest (lam i) (nu j) f.sites f.height).toReal).det := by
  obtain ⟨M, hM, hEntry⟩ := h_rank_exists_wedgeTest_versions μ hμ f lam nu
  let m₀ : MeasurableSpace Field := inferInstance
  let P₀ : @Measure Field m₀ := μ
  have hP₀ : P₀ Set.univ = 1 := measure_univ
  let P := P₀.completion
  let : MeasurableSpace Field := inferInstanceAs (MeasurableSpace (NullMeasurableSpace Field P₀))
  let : IsProbabilityMeasure P := ⟨hP₀⟩
  have hm i j := (hEntry i j).1
  have hc i j := (hEntry i j).2.1
  have hmom i j := (hEntry i j).2.2
  refine ⟨M, hM, ⟨?_, ?_⟩, rank_det_continuous hc, ?_, rank_det_discount_ae hM⟩
  · intro t
    exact stronglyMeasurable_det (fun i j => (hm i j).stronglyMeasurable t)
  · intro a b hab
    obtain ⟨R, hR, hRb, hRm⟩ := rank_det_exists_entry_envelope (P := P) hc b
      (fun i j => hmom i j b)
    have hint (t : ℝ≥0) (ht : t ≤ b) : Integrable (fun w => (M t w).det) P :=
      memLp_one_iff_integrable.mp (rank_det_eval_memLp (P := P)
        (fun i j => (hm i j).integrable t |>.aemeasurable) (fun w => zero_le_one.trans (hR w))
        (fun w => hRb t ht w) hRm ENNReal.one_lt_top)
    refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := P) ((rankFieldFiltration μ).le a)
      (hint b le_rfl) (fun _ _ _ => (hint a hab).integrableOn)
      (fun F hF _ => ?_) ?_).symm
    · symm
      apply determinant_setIntegral_eq (P := P) hm hc _ hab F hF (fun i j => hmom i j b)
      intro i k' j l s t m π hπ
      obtain ⟨Q, hQ, hQ'⟩ := h_rank_wedgeTest_brackets_eq μ hμ f lam nu M hM i k' j l
      exact @rank_det_swapped_tendstoInMeasure Field m₀ P₀ _ _ _ _ _ hQ hQ' _ _ _ _ hπ
    · exact (stronglyMeasurable_det (fun i j =>
        (hm i j).stronglyMeasurable a)).aestronglyMeasurable
  · intro T p hp
    exact rank_det_integrable_maximum (P := P) hc
      (fun t i j => (hm i j).integrable t |>.aemeasurable) T (fun i j => hmom i j T) p hp

end FPPFluctuations.Landscape.Rank
