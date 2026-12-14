module

public import FPPFluctuations.Landscape.Main.Rank.Bracket.Versions
public import FPPFluctuations.Landscape.Main.Rank.Partition.Interval
public import Mathlib.Probability.Moments.Covariance
import FPPFluctuations.Landscape.Main.Rank.Bracket.Energy
import FPPFluctuations.Landscape.Main.Rank.Covariation.Polarization
import FPPFluctuations.Landscape.Main.Rank.Partition.InMeasure
import FPPFluctuations.Landscape.Main.Rank.Short.Short
import Mathlib.Probability.Moments.Variance

/-! Equality of the swapped quadratic covariations (ls:505–509, 610–616). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

private noncomputable def bracketGrid (a b : ℝ≥0) (n : ℕ) (i : Fin (n + 2)) : ℝ≥0 :=
  a + (b - a) * (i.val : ℝ≥0) / ((n : ℝ≥0) + 1)

private theorem bracket_grid_endpoints {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) :
    Monotone (bracketGrid a b n) ∧ bracketGrid a b n 0 = a ∧
      bracketGrid a b n (Fin.last (n + 1)) = b := by
  refine ⟨fun i j hij => ?_, by simp [bracketGrid], ?_⟩
  · exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) bot_le) bot_le) a
  · simp [bracketGrid, Nat.cast_add, mul_div_cancel_right₀, add_tsub_cancel_of_le hab,
      ne_of_gt (show (0 : ℝ≥0) < n + 1 by positivity)]

private theorem bracket_grid_step {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) (i : Fin (n + 1)) :
    (bracketGrid a b n i.succ : ℝ) - bracketGrid a b n i.castSucc =
      ((b : ℝ) - a) / (n + 1) := by
  simp only [bracketGrid, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_sub hab, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_add, Nat.cast_one, add_sub_add_left_eq_sub, ← sub_div, mul_add, mul_one,
    add_sub_cancel_left]

private theorem bracket_step_tendsto (c k : ℝ) :
    Tendsto (fun n : ℕ => c / ((n : ℝ) + k)) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
    (tendsto_atTop_add_const_right atTop k tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, ← div_eq_mul_inv, mul_zero] using h.const_mul c

private theorem bracket_grid_partitions {a b : ℝ≥0} (hab : a ≤ b) :
    RankIntervalPartitions a b id (bracketGrid a b) := by
  refine ⟨bracket_grid_endpoints hab, ?_⟩
  intro ε hε
  filter_upwards [(bracket_step_tendsto ((b : ℝ) - a) 1).eventually (gt_mem_nhds hε)]
    with n hn i
  exact (bracket_grid_step hab n i).trans_le hn.le

private noncomputable def bracketDiscount (t : ℝ≥0) (a b : PositiveParameter) : ℝ :=
  Real.exp (-(t : ℝ) * (a.1 ^ 3 + b.1 ^ 3) / 3)

private theorem bracket_discount_swap (t : ℝ≥0) (a b c d : PositiveParameter) :
    bracketDiscount t a b * bracketDiscount t c d =
      bracketDiscount t a d * bracketDiscount t c b := by
  simp only [bracketDiscount, ← Real.exp_add]
  congr 1
  ring

private theorem bracket_discount_le (t : ℝ≥0) {α a b : PositiveParameter}
    (ha : α.1 ≤ a.1) (hb : α.1 ≤ b.1) :
    bracketDiscount t a b ≤ bracketDiscount t α α := by
  apply Real.exp_le_exp.mpr
  have hα : 0 ≤ α.1 := α.property.le
  have hsum : α.1 ^ 3 + α.1 ^ 3 ≤ a.1 ^ 3 + b.1 ^ 3 := by gcongr
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hsum (neg_nonpos.mpr t.coe_nonneg))
    (by norm_num)

private theorem bracket_discount_le_one (t : ℝ≥0) (a b : PositiveParameter) :
    bracketDiscount t a b ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have ha : 0 ≤ a.1 := a.property.le
  have hb : 0 ≤ b.1 := b.property.le
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr t.coe_nonneg) (by positivity)) (by norm_num)

private theorem bracket_discount_bound (t : ℝ≥0) {α a b c d : PositiveParameter}
    (ha : α.1 ≤ a.1) (hb : α.1 ≤ b.1) (hc : α.1 ≤ c.1) (hd : α.1 ≤ d.1)
    {x y v e R : ℝ} (hv : 0 ≤ v) (he : 0 ≤ e) (hR : 0 ≤ R) (h : |x - y| ≤ e * v + R) :
    |(bracketDiscount t a b * bracketDiscount t c d) * x -
        (bracketDiscount t a d * bracketDiscount t c b) * y| ≤
      e * ((bracketDiscount t α α * bracketDiscount t α α) * v) + R := by
  have hpos (a b : PositiveParameter) : 0 ≤ bracketDiscount t a b := (Real.exp_pos _).le
  let D := bracketDiscount t a b * bracketDiscount t c d
  have hD : 0 ≤ D := mul_nonneg (hpos _ _) (hpos _ _)
  have hle : D ≤ bracketDiscount t α α * bracketDiscount t α α :=
    mul_le_mul (bracket_discount_le t ha hb) (bracket_discount_le t hc hd) (hpos _ _) (hpos _ _)
  have hle₁ : D ≤ 1 := by
    simpa only [one_mul] using mul_le_mul (bracket_discount_le_one t a b)
      (bracket_discount_le_one t c d) (hpos _ _) zero_le_one
  rw [← bracket_discount_swap t a b c d, ← mul_sub, abs_mul, abs_of_nonneg hD]
  change D * |x - y| ≤ _
  calc
    _ ≤ D * (e * v + R) := mul_le_mul_of_nonneg_left h hD
    _ = e * (D * v) + D * R := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hv) he)
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hle₁ hR)

private theorem bracket_exists_lower_parameter {p q : ℕ} (lam : Fin p → PositiveParameter)
    (nu : Fin q → PositiveParameter) :
    ∃ α : PositiveParameter, (∀ i, α.1 < (lam i).1) ∧ (∀ j, α.1 < (nu j).1) := by
  classical
  let S : Finset ℝ := insert 1 ((Finset.univ.image fun i => (lam i).1) ∪
    (Finset.univ.image fun j => (nu j).1))
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  let a := S.min' hS
  have ha : 0 < a := by
    have hm := Finset.min'_mem S hS
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hm
    rcases hm with he | ⟨i, he⟩ | ⟨j, he⟩
    · change a = 1 at he
      simp only [he, zero_lt_one]
    · change (lam i).1 = a at he
      exact he ▸ (lam i).property
    · change (nu j).1 = a at he
      exact he ▸ (nu j).property
  refine ⟨⟨a / 2, half_pos ha⟩, ?_, ?_⟩
  · intro i
    exact (half_lt_self ha).trans_le (Finset.min'_le _ _ (by simp [S]))
  · intro j
    exact (half_lt_self ha).trans_le (Finset.min'_le _ _ (by simp [S]))

private noncomputable def bracketConditionalSum {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) (X Y : ℝ≥0 → Ω → ℝ)
    (u : ∀ n : ℕ, Fin (n + 2) → ℝ≥0) (n : ℕ) (w : Ω) : ℝ :=
  ∑ r : Fin (n + 1), P[(fun v =>
    (X (u n r.succ) v - X (u n r.castSucc) v) *
    (Y (u n r.succ) v - Y (u n r.castSucc) v)) | ℱ (u n r.castSucc)] w

section

variable (h_rank_condExp_stepCovariance :
    ∀ {p q : ℕ} (μ : FieldLaw) (_hμ : continuum_criterion μ)
      (f : FiniteWedge) (lam : Fin p → PositiveParameter) (nu : Fin q → PositiveParameter)
      (M : ℝ≥0 → Field → Matrix (Fin p) (Fin q) ℝ) (_hM : IsRankWedgeTestVersion μ f lam nu M)
      (s t : ℝ≥0) (hs : 0 < s) (hst : s < t)
      (i k : Fin p) (j l : Fin q),
      let τ : ℝ := (t : ℝ) - s
      let hτ : 0 < τ := sub_pos.mpr (show (s : ℝ) < (t : ℝ) from hst)
      let H := fun K => evolveWedgeProfile f 0 s hs K
      let Z := fun a b K K' => (rankStepTest a b (H K) τ hτ K').toReal
      let d := fun a b : PositiveParameter => Real.exp (-(t : ℝ) * (a.1 ^ 3 + b.1 ^ 3) / 3)
      let Δ := fun K i j => M t K i j - M s K i j
      (μ : Measure Field).completion[(fun K => Δ K i j * Δ K k l) | rankFieldFiltration μ s]
        =ᵐ[(μ : Measure Field).completion] fun K =>
          (d (lam i) (nu j) * d (lam k) (nu l)) *
            cov[Z (lam i) (nu j) K, Z (lam k) (nu l) K; (μ : Measure Field)])

include h_rank_condExp_stepCovariance in
private theorem bracket_conditional_difference {p q : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (lam : Fin p → PositiveParameter) (nu : Fin q → PositiveParameter)
    (α : PositiveParameter) (hal : ∀ i, α.1 < (lam i).1) (han : ∀ j, α.1 < (nu j).1)
    (M : ℝ≥0 → Field → Matrix (Fin (p + 1)) (Fin (q + 1)) ℝ)
    (hM : IsRankWedgeTestVersion μ f (Fin.lastCases α lam) (Fin.lastCases α nu) M)
    (i k : Fin p) (j l : Fin q)
    (hRef : Martingale (fun t w => M t w (Fin.last p) (Fin.last q))
      (rankFieldFiltration μ) (μ : Measure Field).completion)
    (hRefC : ∀ w, Continuous (fun t => M t w (Fin.last p) (Fin.last q)))
    (hRef4 : ∀ T : ℝ≥0, MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T,
      |M t w (Fin.last p) (Fin.last q)|) 4 (μ : Measure Field).completion)
    {δ T : ℝ≥0} (hδ : 0 < δ) (hδT : δ < T) :
    TendstoInMeasure (μ : Measure Field).completion (fun n w =>
      bracketConditionalSum (μ : Measure Field).completion (rankFieldFiltration μ)
        (fun t w => M t w i.castSucc j.castSucc) (fun t w => M t w k.castSucc l.castSucc)
        (bracketGrid δ T) n w -
      bracketConditionalSum (μ : Measure Field).completion (rankFieldFiltration μ)
        (fun t w => M t w i.castSucc l.castSucc) (fun t w => M t w k.castSucc j.castSucc)
        (bracketGrid δ T) n w) atTop (fun _ => 0) := by
  classical
  let P₀ : Measure Field := μ
  have hP₀ : P₀ univ = 1 := measure_univ
  let P := P₀.completion
  let : MeasurableSpace Field := inferInstanceAs
    (MeasurableSpace (NullMeasurableSpace Field P₀))
  let : IsProbabilityMeasure P := ⟨hP₀⟩
  let ℱ := rankFieldFiltration μ
  let u := bracketGrid δ T
  have hu := bracket_grid_partitions hδT.le
  let s (n : ℕ) (r : Fin (n + 1)) := u n r.castSucc
  let t (n : ℕ) (r : Fin (n + 1)) := u n r.succ
  let τ (n : ℕ) : ℝ := ((T : ℝ) - δ) / (n + 1)
  have hτ (n : ℕ) : 0 < τ n := div_pos (sub_pos.mpr (show (δ : ℝ) < T from hδT)) (by positivity)
  have hstep (n : ℕ) (r : Fin (n + 1)) : (t n r : ℝ) - s n r = τ n :=
    bracket_grid_step hδT.le n r
  have hst (n : ℕ) (r : Fin (n + 1)) : s n r < t n r :=
    show (s n r : ℝ) < t n r from sub_pos.mp (hstep n r ▸ hτ n)
  have hs (n : ℕ) (r : Fin (n + 1)) : δ ≤ s n r ∧ s n r ≤ T :=
    ⟨(hu.1 n).2.1 ▸ (hu.1 n).1 (Fin.zero_le _),
     (hu.1 n).2.2 ▸ (hu.1 n).1 (Fin.le_last _)⟩
  let Δ n r a b w := M (t n r) w a b - M (s n r) w a b
  let V n r a b c d (w : Field) := P[(fun v => Δ n r a b v * Δ n r c d v) | ℱ (s n r)] w
  let X (t : ℝ≥0) (w : Field) := M t w (Fin.last p) (Fin.last q)
  let E (n : ℕ) (w : Field) := rankBracketEnergy P ℱ X (u n) w
  let D (n : ℕ) (w : Field) :=
    (∑ r, V n r i.castSucc j.castSucc k.castSucc l.castSucc w) -
      ∑ r, V n r i.castSucc l.castSucc k.castSucc j.castSucc w
  change TendstoInMeasure P D atTop (fun _ => 0)
  have hbudget (n : ℕ) := rank_bracket_energy_budget (P := P) (ℱ := ℱ) (X := X)
    (u := u n) hRef (Eventually.of_forall hRefC) (hRef4 T)
    (hu.1 n).1 (hu.1 n).2.1 (hu.1 n).2.2 le_rfl
  refine rank_bracket_tendsto_of_energy (P := P) (D := D) (E := E)
    (fun n => (hbudget n).1) (fun n => (hbudget n).2.1) (fun n => (hbudget n).2.2.le) ?_
  obtain ⟨γ, m, hγ, hγ₁, hgood⟩ := rank_bracket_good_event μ hμ.2.2.2.1 f hδ hδT s hs
  intro η hη
  obtain ⟨A, G, hA, hG, hprofile⟩ := hgood η hη
  obtain ⟨e, C, t₀, ht₀, hC, he, helim, hshort⟩ :=
    rank_shortTime_covariance lam nu α hal han μ hμ.2.2.2.1 hμ.2.2.2.2.1 A γ m hA hγ hγ₁
  have hlim : Tendsto τ atTop (𝓝 0) := bracket_step_tendsto _ _
  have hlim' : Tendsto τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hτ⟩
  refine ⟨G, e ∘ τ, fun n => C * ((T : ℝ) - δ) * τ n, hG, helim.comp hlim',
    ?_, ?_⟩
  · simpa only [mul_zero] using hlim.const_mul (C * ((T : ℝ) - δ))
  · filter_upwards [hlim.eventually (gt_mem_nhds ht₀)] with n hn
    have hcell : ∀ᵐ w ∂P, ∀ r : Fin (n + 1), w ∈ G →
        |V n r i.castSucc j.castSucc k.castSucc l.castSucc w -
          V n r i.castSucc l.castSucc k.castSucc j.castSucc w| ≤
        e (τ n) * V n r (Fin.last p) (Fin.last q) (Fin.last p) (Fin.last q) w + C * (τ n)^2 := by
      apply ae_all_iff.mpr
      intro r
      let H (w : Field) := evolveWedgeProfile f 0 (s n r) (hδ.trans_le (hs n r).1) w
      let Z (a b : PositiveParameter) (w v : Field) :=
        (rankStepTest a b (H w) ((t n r : ℝ) - s n r) (sub_pos.mpr (hst n r)) v).toReal
      let la : Fin (p + 1) → PositiveParameter := fun a => Fin.lastCases α lam a
      let nb : Fin (q + 1) → PositiveParameter := fun b => Fin.lastCases α nu b
      have hcov (a c : Fin (p + 1)) (b d : Fin (q + 1)) :
          V n r a b c d =ᵐ[P] fun w =>
            (bracketDiscount (t n r) (la a) (nb b) * bracketDiscount (t n r) (la c) (nb d)) *
              cov[Z (la a) (nb b) w, Z (la c) (nb d) w; P₀] :=
        h_rank_condExp_stepCovariance μ hμ f la nb M hM (s n r) (t n r)
          (hδ.trans_le (hs n r).1) (hst n r) a c b d
      filter_upwards [hcov i.castSucc k.castSucc j.castSucc l.castSucc,
        hcov i.castSucc k.castSucc l.castSucc j.castSucc,
        hcov (Fin.last p) (Fin.last p) (Fin.last q) (Fin.last q)] with w hw₁ hw₂ hw₃ hwG
      have hc := hshort ((t n r : ℝ) - s n r) (sub_pos.mpr (hst n r))
        (by rw [hstep]; exact hn) (H w) (hprofile w hwG n r)
      have hvar : 0 ≤ cov[Z α α w, Z α α w; P₀] := by
        rw [covariance_self (hc.1 α α).2.aemeasurable]
        exact variance_nonneg _ _
      rw [hw₁, hw₂, hw₃]
      simp only [la, nb, Fin.lastCases_castSucc, Fin.lastCases_last]
      have hb := bracket_discount_bound (t n r) (hal i).le (han j).le (hal k).le (han l).le
        hvar (he _ (sub_pos.mpr (hst n r))) (mul_nonneg hC (sq_nonneg _)) (hc.2 i j k l)
      rw [← hstep n r]
      exact hb
    filter_upwards [hcell] with w hw hwG
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hw r hwG
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hsum
    have htime : ((n : ℝ) + 1) * (C * (τ n)^2) = C * ((T : ℝ) - δ) * τ n := by
      have hτeq : ((n : ℝ) + 1) * τ n = (T : ℝ) - δ := by dsimp [τ]; field_simp
      rw [show ((n : ℝ) + 1) * (C * (τ n)^2) = C * (((n : ℝ) + 1) * τ n) * τ n by ring,
        hτeq]
    rw [htime] at hsum
    have henergy : (∑ r, V n r (Fin.last p) (Fin.last q) (Fin.last p) (Fin.last q) w) =
        E n w := by
      simp only [V, Δ, E, rankBracketEnergy, X, s, t, pow_two]
      rfl
    rw [henergy] at hsum
    exact (by
      dsimp only [D]
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _ : |D n w| ≤ _).trans hsum

private theorem bracket_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Q : ℝ≥0 → Ω → ℝ} (hQ : IsRankCovariation P X Y Q) :
    Q 0 =ᵐ[P] 0 := by
  have hgrid : RankTimePartitions 0 (fun _ _ => 0) :=
    ⟨fun _ => ⟨monotone_const, rfl, rfl⟩, fun ε hε =>
      Eventually.of_forall fun _ _ => by simpa using hε.le⟩
  have h := hQ.2.2 0 _ hgrid
  simp only [sub_self, mul_zero, Finset.sum_const_zero] at h
  refine tendstoInMeasure_ae_unique h ?_
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  change Tendsto (fun _ : ℕ => P {w : Ω | ε ≤ ‖(0 : ℝ) - 0‖}) atTop (𝓝 0)
  simpa only [sub_zero, norm_zero, not_le.mpr hε, Set.ofPred_false, measure_empty]
    using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

private theorem bracket_transport {μ : FieldLaw} {X Y X' Y' Q : ℝ≥0 → Field → ℝ}
    (hQ : IsRankCovariation (μ : Measure Field).completion X Y Q)
    (hXY : ∀ᵐ w ∂(μ : Measure Field), ∀ t, X t w = X' t w ∧ Y t w = Y' t w) :
    IsRankCovariation (μ : Measure Field) X' Y' Q := by
  refine ⟨fun t => ?_, hQ.2.1, ?_⟩
  · have hn : NullMeasurable (Q t) (μ : Measure Field) := by
      exact aemeasurable_iff_measurable.mp (hQ.1 t)
    exact hn.aemeasurable
  · intro T π hπ
    have hlim : TendstoInMeasure (μ : Measure Field) (fun n w => ∑ r : Fin (n + 1),
        (X (π n r.succ) w - X (π n r.castSucc) w) *
        (Y (π n r.succ) w - Y (π n r.castSucc) w)) atTop (Q T) := hQ.2.2 T π hπ
    refine hlim.congr_left ?_
    · intro n
      filter_upwards [hXY] with w hw
      apply Finset.sum_congr rfl
      intro r _
      rw [(hw (π n r.succ)).1, (hw (π n r.castSucc)).1,
        (hw (π n r.succ)).2, (hw (π n r.castSucc)).2]

include h_rank_condExp_stepCovariance in
/-- The two swapped products have the same continuous covariation (ls:505–509),
conditional on the scalar martingale and the single-step conditional covariance identities. -/
theorem rank_wedgeTest_brackets_eq_of_inputs
    (h_exists_continuous_singleTest_martingale :
      ∀ (μ : FieldLaw) (_hμ : continuum_criterion μ)
        (W : ProbabilityMeasure C(ℝ, ℝ)) (_hW : isTwoSidedWienerVar2 W)
        (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)),
        ∃ M : ℝ≥0 → Field → ℝ,
          Martingale M (Single.singleUsualFiltration μ) (μ : Measure Field).completion ∧
          (∀ K, Continuous (fun t => M t K)) ∧ (∀ t K, 0 ≤ M t K) ∧
          (∀ᵐ K ∂(μ : Measure Field).completion, ∀ t,
            ENNReal.ofReal (M t K) = Single.singleTestProcess W f lam mu t K) ∧
          ∀ (T : ℝ≥0) (p : ℝ), 0 < p →
            Integrable (fun K => (⨆ t : Icc (0 : ℝ≥0) T, M t K) ^ p)
              (μ : Measure Field).completion)
    {p q : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (lam : Fin p → PositiveParameter) (nu : Fin q → PositiveParameter)
    (M : ℝ≥0 → Field → Matrix (Fin p) (Fin q) ℝ) (hM : IsRankWedgeTestVersion μ f lam nu M)
    (i k : Fin p) (j l : Fin q) :
    ∃ Q : ℝ≥0 → Field → ℝ,
      IsRankCovariation (μ : Measure Field) (fun t K => M t K i j) (fun t K => M t K k l) Q ∧
      IsRankCovariation (μ : Measure Field) (fun t K => M t K i l) (fun t K => M t K k j) Q := by
  obtain ⟨α, hal, han⟩ := bracket_exists_lower_parameter lam nu
  obtain ⟨N, hN, hentries⟩ := rank_exists_wedgeTest_versions_of_inputs
    h_exists_continuous_singleTest_martingale μ hμ f (Fin.lastCases α lam) (Fin.lastCases α nu)
  have heq : ∀ᵐ w ∂(μ : Measure Field), ∀ t i j, N t w i.castSucc j.castSucc = M t w i j := by
    filter_upwards [hN, hM] with w hwN hwM
    intro t i j
    obtain ⟨hp, hN'⟩ := hwN t i.castSucc j.castSucc
    obtain ⟨hq, hM'⟩ := hwM t i j
    apply (ENNReal.ofReal_eq_ofReal_iff hp hq).mp
    simpa only [Fin.lastCases_castSucc, hM'] using hN'
  let P := (μ : Measure Field).completion
  let : IsProbabilityMeasure P := ⟨show (μ : Measure Field) univ = 1 from measure_univ⟩
  have hcov (a c : Fin (p + 1)) (b d : Fin (q + 1)) :=
    rank_exists_continuous_covariation P (rankFieldFiltration μ)
      (fun t w => N t w a b) (fun t w => N t w c d)
      (hentries a b).1 (hentries c d).1
      (Eventually.of_forall fun w => ⟨(hentries a b).2.1 w, (hentries c d).2.1 w⟩)
      (fun T => ⟨(hentries a b).2.2 T 4 (by simp), (hentries c d).2.2 T 4 (by simp)⟩)
  obtain ⟨Q, hQ, hQc⟩ := hcov i.castSucc k.castSucc j.castSucc l.castSucc
  obtain ⟨R, hR, hRc⟩ := hcov i.castSucc k.castSucc l.castSucc j.castSucc
  have hzeroQ := bracket_zero hQ
  have hzeroR := bracket_zero hR
  have hall (T : ℝ≥0) : Q T =ᵐ[P] R T := by
    by_cases hT : T = 0
    · subst T
      exact hzeroQ.trans hzeroR.symm
    let δ (n : ℕ) : ℝ≥0 := T / ((n : ℝ≥0) + 2)
    have hδ (n : ℕ) : 0 < δ n := div_pos (bot_lt_iff_ne_bot.mpr hT) (by positivity)
    have hδT (n : ℕ) : δ n < T := div_lt_self (bot_lt_iff_ne_bot.mpr hT)
      ((show (1 : ℝ≥0) < 2 by norm_num).trans_le
        (le_add_of_nonneg_left (show 0 ≤ (n : ℝ≥0) by positivity)))
    have hlim : Tendsto δ atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      simpa only [δ, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
        NNReal.coe_zero] using bracket_step_tendsto T 2
    have hRef := hentries (Fin.last p) (Fin.last q)
    have hinter (n : ℕ) : (fun w => Q T w - Q (δ n) w) =ᵐ[P] fun w => R T w - R (δ n) w := by
      have hgrid := bracket_grid_partitions (hδT n).le
      have hQ' := rank_conditional_covariation_interval (P := P) (ℱ := rankFieldFiltration μ)
        (X := fun t w => N t w i.castSucc j.castSucc) (Y := fun t w => N t w k.castSucc l.castSucc)
        (Q := Q) hQc hgrid
      have hR' := rank_conditional_covariation_interval (P := P) (ℱ := rankFieldFiltration μ)
        (X := fun t w => N t w i.castSucc l.castSucc) (Y := fun t w => N t w k.castSucc j.castSucc)
        (Q := R) hRc hgrid
      have hD := bracket_conditional_difference h_rank_condExp_stepCovariance μ hμ f lam nu
        α hal han N hN i k j l hRef.1 hRef.2.1 (fun t => hRef.2.2 t 4 (by simp)) (hδ n) (hδT n)
      exact (tendstoInMeasure_ae_unique (rank_tendstoInMeasure_sub hQ' hR') hD).mono
        fun w hw => sub_eq_zero.mp hw
    have h := ae_all_iff.mpr hinter
    filter_upwards [h, hQ.2.1, hR.2.1, hzeroQ, hzeroR] with w hw hwQ hwR hw₀Q hw₀R
    have hq : Tendsto (fun n => Q T w - Q (δ n) w) atTop (𝓝 (Q T w - Q 0 w)) :=
      tendsto_const_nhds.sub (hwQ.continuousAt.tendsto.comp hlim)
    have hr : Tendsto (fun n => R T w - R (δ n) w) atTop (𝓝 (R T w - R 0 w)) :=
      tendsto_const_nhds.sub (hwR.continuousAt.tendsto.comp hlim)
    have he := tendsto_nhds_unique (hq.congr hw) hr
    simpa only [hw₀Q, hw₀R, Pi.zero_apply, sub_zero] using he
  have hagree : ∀ᵐ w ∂P, ∀ t, Q t w = R t w := by
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
    have h := ae_all_iff.mpr fun n => hall (u n)
    filter_upwards [h, hQ.2.1, hR.2.1] with w hw hwQ hwR
    have he := hwQ.ext_on hu hwR (show Set.EqOn (fun t => Q t w) (fun t => R t w) (range u)
      from fun _ ⟨n, hn⟩ => hn ▸ hw n)
    exact congrFun he
  refine ⟨Q, bracket_transport hQ (heq.mono fun w hw t => ⟨hw t i j, hw t k l⟩), ?_⟩
  apply bracket_transport _ (heq.mono fun w hw t => ⟨hw t i l, hw t k j⟩)
  refine ⟨hQ.1, hQ.2.1, fun T π hπ => ?_⟩
  exact (hR.2.2 T π hπ).congr_right (hagree.mono fun w hw => (hw T).symm)

end

end FPPFluctuations.Landscape.Rank
