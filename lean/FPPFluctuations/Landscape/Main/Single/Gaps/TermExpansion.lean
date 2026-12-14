module

public import FPPFluctuations.Landscape.Main.Single.Gaps.Decay

/-! Expansion of a corrected mixed cumulant into separated terms. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- The Brownian left endpoint, right endpoint and central wedge readout. -/
noncomputable def singleGapReferenceEntry (f : FiniteWedge) (R : ℝ)
    (Y : C(ℝ, ℝ)) (i : Fin 3) : ℝ :=
  if i = 0 then Y (-R) else if i = 1 then Y R else centeredWedgeMaximum f Y

/-- The height corrections are attached only to the two endpoints. -/
def singleGapCorrection (R : ℝ) (D : ℝ → ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then D (-R) else if i = 1 then D R else 0

private theorem gap_cumulant_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X Y : Fin n → Ω → ℝ} (h : ∀ i, X i =ᵐ[P] Y i) :
    singleGapCumulant P X = singleGapCumulant P Y := by
  unfold singleGapCumulant
  congr 1
  funext J
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr h] with w hw
  exact Finset.prod_congr rfl fun i _ => hw i

private theorem gap_cumulant_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (i : Fin n) (h : ∀ w, X i w = 0) :
    singleGapCumulant P X = 0 := by
  classical
  unfold singleGapCumulant singleCumulantPolynomial
  apply Finset.sum_eq_zero
  intro π _
  obtain ⟨J, hJ, _⟩ := single_cumulant_exists_unique_block π i
  have he (w : Ω) : ∏ j ∈ J, X j w = 0 := Finset.prod_eq_zero hJ.2 (h w)
  have hI : (∫ w, ∏ j ∈ J, X j w ∂P) = 0 := by simp [he]
  rw [Finset.prod_eq_zero hJ.1 hI, mul_zero]

private theorem gap_memLp_eval (t : ℝ) (ht : 0 < t) (f : FiniteWedge) {n : ℕ}
    (Y : BrownianField → C(ℝ, ℝ)) (P : Measure BrownianField)
    (h : ∀ R ≥ (1 : ℝ),
      (∀ x, MemLp (fun w => singleGapHeight t ht w x) (n : ℝ≥0∞) P) ∧
      (∀ x, |x| ≤ R → MemLp (fun w => Y w x) (n : ℝ≥0∞) P) ∧
      MemLp (fun w => centeredWedgeMaximum f (Y w)) (n : ℝ≥0∞) P)
    (X : SingleGapReadout) :
    MemLp (fun w => X.eval f (Y w) (singleGapHeight t ht w)) (n : ℝ≥0∞) P := by
  cases X with
  | height x => exact (h 1 le_rfl).1 x
  | increment x y =>
    let R := max 1 (max |x| |y|)
    have hm := (h R (le_max_left _ _)).2.1
    exact (hm x ((le_max_left _ _).trans (le_max_right _ _))).sub
      (hm y ((le_max_right _ _).trans (le_max_right _ _)))
  | central => exact (h 1 le_rfl).2.2

private theorem gap_tendsto_terms (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) {n : ℕ} (hn : 0 < n) (a : Fin n → Fin 3)
    (Y : BrownianField → C(ℝ, ℝ)) (hY : Measurable Y)
    (hlaw : (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ)))
    (hback : ∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
      Y w x = w.2 x - w.2 0 - (singleGapHeight t ht w x - singleGapHeight t ht w 0))
    (hmixed : ∃ i j, a i ≠ a j) (e : Fin n → Bool) (he : e ≠ fun _ => false) :
    Tendsto (fun R : ℕ => singleGapCumulant (singleProductLaw μ W)
      (fun i w => if e i then singleGapCorrection R (singleGapHeight t ht w) (a i)
        else singleGapReferenceEntry f R (Y w) (a i))) atTop (𝓝 0) := by
  classical
  let P := singleProductLaw μ W
  let : IsProbabilityMeasure P := by dsimp [P, singleProductLaw]; infer_instance
  let Z (R : ℕ) (i : Fin n) (w : BrownianField) :=
    if e i then singleGapCorrection R (singleGapHeight t ht w) (a i)
    else singleGapReferenceEntry f R (Y w) (a i)
  change Tendsto (fun R => singleGapCumulant P (Z R)) atTop (𝓝 0)
  by_cases h0 : ∃ i, e i = true ∧ a i = 2
  · obtain ⟨i, hi, hai⟩ := h0
    have hz (R : ℕ) : singleGapCumulant P (Z R) = 0 :=
      gap_cumulant_zero i (by simp [Z, hi, hai, singleGapCorrection])
    simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  push Not at h0
  have hsome : ∃ i, e i = true := by
    by_contra! h
    exact he (funext fun i => Bool.eq_false_iff.mpr (h i))
  obtain ⟨i₀, hi₀⟩ := hsome
  have hai₀ : a i₀ ≠ 2 := h0 i₀ hi₀
  let s : ℝ := if a i₀ = 0 then -1 else 1
  let c : Fin 3 := if s = -1 then 0 else 1
  have hs : s = -1 ∨ s = 1 := by by_cases h : a i₀ = 0 <;> simp [s, h]
  have hc : a i₀ = c := by
    generalize ha : a i₀ = j at hai₀ ⊢
    fin_cases j <;> norm_num [c, s, ha] at *
  obtain ⟨i₁, hi₁⟩ : ∃ j, a j ≠ a i₀ := by
    by_contra! h
    obtain ⟨i, j, hij⟩ := hmixed
    exact hij ((h i).trans (h j).symm)
  obtain ⟨_, _, hM⟩ := single_gap_base_moments μ hμ W hW t ht f hn Y hY hlaw
  have hmem := gap_memLp_eval t ht f Y P (fun R hR =>
    ⟨fun x => ((hM R hR).1 x).1, fun x hx => ((hM R hR).2.1 x hx).1, (hM R hR).2.2.1⟩)
  let b := max 0 (wedgeRadius f)
  have hb : 0 ≤ b := le_max_left _ _
  have hf : wedgeRadius f ≤ b := le_max_right _ _
  have hY₀ : ∀ᵐ w ∂P, Y w 0 = 0 := by
    filter_upwards [hback] with w hw
    simp only [hw 0, sub_self]
  let sel (i : Fin n) : Prop := a i = c ∧ e i = false
  let A (R : ℕ) (k : Fin n → Option (Fin (n + 1))) (i : Fin n) : SingleGapReadout :=
    if a i = 2 then .central else if a i = c then
      if e i then .height (s * R) else singleGapPiece s n b R (k i)
    else if e i then .height (-s * R) else .increment (-s * R) 0
  let U (R : ℕ) (i : Fin n) (k : Option (Fin (n + 1))) (w : BrownianField) : ℝ :=
    if sel i then (singleGapPiece s n b R k).eval f (Y w) (singleGapHeight t ht w)
    else if k = none then Z R i w else 0
  have hZ (R : ℕ) (i : Fin n) (w : BrownianField) (hw : Y w 0 = 0) :
      Z R i w = ((if a i = 2 then .central else if e i then
        .height (if a i = 0 then -(R : ℝ) else R) else
        .increment (if a i = 0 then -(R : ℝ) else R) 0) : SingleGapReadout).eval
          f (Y w) (singleGapHeight t ht w) := by
    by_cases he' : e i = true
    · have hnot := h0 i he'
      generalize ha : a i = j at hnot ⊢
      fin_cases j
      · simp [Z, he', ha, singleGapCorrection, SingleGapReadout.eval]
      · simp [Z, he', ha, singleGapCorrection, SingleGapReadout.eval]
      · exact (hnot rfl).elim
    · have hf' : e i = false := Bool.eq_false_iff.mpr he'
      generalize ha : a i = j
      fin_cases j
      · simp [Z, hf', ha, singleGapReferenceEntry, SingleGapReadout.eval, hw]
      · simp [Z, hf', ha, singleGapReferenceEntry, SingleGapReadout.eval, hw]
      · simp [Z, hf', ha, singleGapReferenceEntry, SingleGapReadout.eval]
  have hU (R : ℕ) (i : Fin n) (k : Option (Fin (n + 1))) :
      MemLp (U R i k) (n : ℝ≥0∞) P := by
    by_cases hsel : sel i
    · simpa only [U, hsel, ite_true] using hmem (singleGapPiece s n b R k)
    · by_cases hk : k = none
      · simp only [U, hsel, hk, ite_false, ite_true]
        refine (memLp_congr_ae (hY₀.mono fun w hw => hZ R i w hw)).mpr ?_
        apply hmem
      · simp [U, hsel, hk]
  have hsum (R : ℕ) (i : Fin n) : Z R i =ᵐ[P] fun w => ∑ k, U R i k w := by
    filter_upwards [hY₀] with w hw
    by_cases hsel : sel i
    · simp only [U, hsel, ite_true, single_gap_sum_piece, hw, sub_zero]
      have hcoord : s * (R : ℝ) = if a i = 0 then -(R : ℝ) else R := by
        have hci : a i = a i₀ := hsel.1.trans hc.symm
        by_cases h : a i₀ = 0 <;> simp [s, hci, h]
      simp only [Z, hsel.2, Bool.false_eq_true, ite_false, singleGapReferenceEntry, hcoord]
      by_cases h : a i = 0
      · rw [ite_eq_left h, ite_eq_left h]
      · have h' : a i = 1 := by
          have hr : a i ≠ 2 := fun hh => hai₀ (hc.trans (hsel.1.symm.trans hh))
          generalize ha : a i = j at h hr ⊢
          fin_cases j <;> simp_all
        rw [ite_eq_right h, ite_eq_right h, ite_eq_left h']
    · simp [U, hsel]
  have hexpand (R : ℕ) : singleGapCumulant P (Z R) =
      ∑ k : (Fin n → Option (Fin (n + 1))), singleGapCumulant P (fun i => U R i (k i)) :=
    (gap_cumulant_congr (hsum R)).trans (single_gap_cumulant_sum P hn (U R) (hU R))
  simp_rw [hexpand]
  have hlim (k : Fin n → Option (Fin (n + 1))) :
      Tendsto (fun R : ℕ => singleGapCumulant P (fun i => U R i (k i))) atTop (𝓝 0) := by
    by_cases hk : ∃ i, ¬ sel i ∧ k i ≠ none
    · obtain ⟨i, hi, hki⟩ := hk
      have hz (R : ℕ) : singleGapCumulant P (fun j => U R j (k j)) = 0 :=
        gap_cumulant_zero i (by simp [U, hi, hki])
      simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    push Not at hk
    have hae (R : ℕ) (i : Fin n) : U R i (k i) =ᵐ[P]
        fun w => (A R k i).eval f (Y w) (singleGapHeight t ht w) := by
      filter_upwards [hY₀] with w hw
      have hc' : c ≠ 2 := fun h => hai₀ (hc.trans h)
      by_cases hsel : sel i
      · simp [U, A, hsel, hsel.1, hsel.2, hc']
      · have hki := hk i hsel
        simp only [U, hsel, ite_false, hki, ite_true]
        rw [hZ R i w hw]
        have hcoord : ∀ j : Fin 3, j ≠ 2 →
            (if j = 0 then -(R : ℝ) else R) = if j = c then s * R else -s * R := by
          intro j hj
          rcases hs with hs' | hs' <;> fin_cases j <;> norm_num [c, hs'] at *
        by_cases ha : a i = 2
        · simp [A, ha]
        · by_cases hc'' : a i = c
          · have he' : e i = true := by
              by_contra he'
              exact hsel ⟨hc'', Bool.eq_false_iff.mpr he'⟩
            rw [ite_eq_right ha, hcoord _ ha]
            simp [A, hc'', he', hc']
          · simp [A, ha, hc'', hcoord _ ha]
    let η := 1 / (2 * ((n : ℝ) + 1))
    have hη : 0 < η := by dsimp only [η]; positivity
    obtain ⟨C, R₀, _hC, _hR₀, hsep⟩ :=
      single_gap_cumulant_separated μ hμ W hW t ht f hn Y hY hlaw hback η hη
    obtain ⟨j, hj⟩ := single_gap_exists_unused k
    have hbound : ∀ᶠ R : ℕ in atTop,
        ‖singleGapCumulant P (fun i => U R i (k i))‖ ≤ C / (R : ℝ) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max R₀ (2 * b)))]
        with R hR
      change max R₀ (2 * b) ≤ (R : ℝ) at hR
      obtain ⟨l, r, hgap, I, hIl, hIr, hsplit⟩ :=
        single_gap_separate f hb hf ((le_max_right _ _).trans hR) s hs a e k j hj (A R k) (fun _ => rfl)
      have hh := hsplit i₀ i₁ hc hi₀ hi₁
      have ⟨hI, hIc⟩ : I.Nonempty ∧ Iᶜ.Nonempty := by
        by_cases h : i₀ ∈ I
        · exact ⟨⟨i₀, h⟩, ⟨i₁, Finset.mem_compl.mpr (hh.mp h)⟩⟩
        · exact ⟨⟨i₁, by simpa using mt hh.mpr h⟩, ⟨i₀, Finset.mem_compl.mpr h⟩⟩
      rw [Real.norm_eq_abs, gap_cumulant_congr (hae R)]
      exact hsep _ ((le_max_left _ _).trans hR) l r hgap I (A R k) hI hIc hIl hIr
    exact squeeze_zero_norm' hbound (tendsto_const_div_atTop_nhds_zero_nat C)
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => hlim k)

/-- All corrected mixed cumulants decay after summing the finite multilinear expansion. -/
theorem single_gap_tendsto_cumulant_sub (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) {n : ℕ} (hn : 0 < n) (a : Fin n → Fin 3)
    (Y : BrownianField → C(ℝ, ℝ)) (hY : Measurable Y)
    (hlaw : (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ)))
    (hback : ∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
      Y w x = w.2 x - w.2 0 - (singleGapHeight t ht w x - singleGapHeight t ht w 0))
    (hmixed : ∃ i j, a i ≠ a j) :
    Tendsto (fun R : ℕ => singleGapCumulant (singleProductLaw μ W)
      (fun i w => singleGapReferenceEntry f R (Y w) (a i) +
        singleGapCorrection R (singleGapHeight t ht w) (a i)) -
      singleGapCumulant (singleProductLaw μ W) (fun i w => singleGapReferenceEntry f R (Y w) (a i)))
      atTop (𝓝 0) := by
  classical
  let P := singleProductLaw μ W
  let : IsProbabilityMeasure P := by dsimp [P, singleProductLaw]; infer_instance
  obtain ⟨_, _, hM⟩ := single_gap_base_moments μ hμ W hW t ht f hn Y hY hlaw
  let X (R : ℕ) (i : Fin n) (w : BrownianField) := singleGapReferenceEntry f R (Y w) (a i)
  let D (R : ℕ) (i : Fin n) (w : BrownianField) := singleGapCorrection R (singleGapHeight t ht w) (a i)
  have hX (R : ℕ) (i : Fin n) : MemLp (X R i) (n : ℝ≥0∞) P := by
    let r : ℝ := max 1 (R : ℝ)
    obtain ⟨_, hB, hC⟩ := hM r (le_max_left _ _)
    have hr : (R : ℝ) ≤ r := le_max_right _ _
    have hR : |(R : ℝ)| ≤ r := (abs_of_nonneg (Nat.cast_nonneg R)).trans_le hr
    have hB₁ := (hB (-(R : ℝ)) (by rw [abs_neg]; exact hR)).1
    have hB₂ := (hB (R : ℝ) hR).1
    generalize ha : a i = j
    fin_cases j
    · simpa [X, ha, singleGapReferenceEntry] using hB₁
    · simpa [X, ha, singleGapReferenceEntry] using hB₂
    · simpa [X, ha, singleGapReferenceEntry] using hC.1
  have hD (R : ℕ) (i : Fin n) : MemLp (D R i) (n : ℝ≥0∞) P := by
    have hm := (hM 1 le_rfl).1
    generalize ha : a i = j
    fin_cases j
    · simpa [D, ha, singleGapCorrection] using (hm (-(R : ℝ))).1
    · simpa [D, ha, singleGapCorrection] using (hm R).1
    · simp [D, ha, singleGapCorrection]
  change Tendsto (fun R => singleGapCumulant P (X R + D R) - singleGapCumulant P (X R)) atTop (𝓝 0)
  simp_rw [single_gap_cumulant_sub P hn (X _) (D _) (hX _) (hD _)]
  have he (e : Fin n → Bool) (he : e ∈ Finset.univ.erase (fun _ : Fin n => false)) :
      Tendsto (fun R : ℕ => singleGapCumulant P (fun i => if e i then D R i else X R i)) atTop (𝓝 0) :=
    by
      refine (gap_tendsto_terms μ hμ W hW t ht f hn a Y hY hlaw hback hmixed e
        (Finset.ne_of_mem_erase he)).congr ?_
      intro R
      congr 1
      funext i w
      exact (ite_apply (e i = true) (D R i) (X R i) w).symm
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ he

end FPPFluctuations.Landscape.Single

end
