module

public import FPPFluctuations.Landscape.Main.Single.Gaps.CoupledReadout
public import FPPFluctuations.Landscape.Main.Single.Gaps.Expansion
import FPPFluctuations.Landscape.Main.Single.Cumulant.Independence
import FPPFluctuations.Landscape.Main.Single.Moment.Perturbation
import FPPFluctuations.Landscape.Main.Single.Moment.Holder

/-! Uniform smallness of cumulants separated by an unused interval. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

-- The perturbation estimates are uniform in the coupling measure. The landed
-- perturbation theorem chooses its bound after fixing the measure.
private theorem gap_block_abs_integral_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (I : Finset (Fin n)) (X Y : Fin n → Ω → ℝ) (K δ : ℝ≥0)
    (hX : ∀ i, MemLp (X i) (n : ℝ≥0∞) P ∧ eLpNorm (X i) (n : ℝ≥0∞) P ≤ K)
    (hY : ∀ i, MemLp (Y i) (n : ℝ≥0∞) P ∧ eLpNorm (Y i) (n : ℝ≥0∞) P ≤ K)
    (hδ : ∀ i, eLpNorm (fun w => X i w - Y i w) (n : ℝ≥0∞) P ≤ δ) :
    |(∫ w, ∏ i ∈ I, X i w ∂P) - (∫ w, ∏ i ∈ I, Y i w ∂P)| ≤
      (I.card : ℝ) * ((δ : ℝ) * (K : ℝ) ^ (I.card - 1)) := by
  calc
    _ ≤ ∑ _i ∈ I, (δ : ℝ) * (K : ℝ) ^ (I.card - 1) := by
      apply single_abs_sub_le_sum_coordinate_bounds I
        (fun Z : Fin n → Ω → ℝ => ∫ w, ∏ i ∈ I, Z i w ∂P) X Y
      · intro i hi Z hZ
        apply single_block_abs_integral_update_sub_le P hn I Z hi (X i) (Y i) K δ
          _ (hX i).1 (hY i).1 (hδ i)
        intro j _
        rcases hZ j with hj | hj
        · rw [hj]
          exact hX j
        · rw [hj]
          exact hY j
      · intro Z W hZW
        exact integral_congr_ae (Filter.Eventually.of_forall fun w =>
          Finset.prod_congr rfl fun i hi => congrFun (hZW i hi) w)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem gap_abs_partition_product_sub_le {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (x y : Finset (Fin n) → ℝ)
    (K δ : ℝ≥0)
    (hx : ∀ I ∈ π.parts, |x I| ≤ (K : ℝ) ^ I.card)
    (hy : ∀ I ∈ π.parts, |y I| ≤ (K : ℝ) ^ I.card)
    (hδ : ∀ I ∈ π.parts, |x I - y I| ≤ (I.card : ℝ) * ((δ : ℝ) * (K : ℝ) ^ (I.card - 1))) :
    |(∏ I ∈ π.parts, x I) - ∏ I ∈ π.parts, y I| ≤
      (n : ℝ) * ((δ : ℝ) * (K : ℝ) ^ (n - 1)) := by
  classical
  calc
    _ ≤ ∑ I ∈ π.parts, (I.card : ℝ) * ((δ : ℝ) * (K : ℝ) ^ (n - 1)) := by
      apply single_abs_sub_le_sum_coordinate_bounds π.parts (fun z => ∏ I ∈ π.parts, z I) x y
      · intro I hI z hz
        have hcard := single_cumulant_sum_block_cards π
        rw [← Finset.sum_erase_add _ _ hI] at hcard
        have hIpos : 0 < I.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hI)
        have hexp : I.card - 1 + (∑ J ∈ π.parts.erase I, J.card) = n - 1 := by omega
        have hzprod : |∏ J ∈ π.parts.erase I, z J| ≤
            (K : ℝ) ^ (∑ J ∈ π.parts.erase I, J.card) := by
          rw [← Real.norm_eq_abs, norm_prod, ← Finset.prod_pow_eq_pow_sum]
          simp only [Real.norm_eq_abs]
          apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          intro J hJ
          rcases hz J with h | h
          · rw [h]
            exact hx J (Finset.mem_of_mem_erase hJ)
          · rw [h]
            exact hy J (Finset.mem_of_mem_erase hJ)
        simp only [single_prod_update_eq_mul_prod_erase π.parts z hI, ← sub_mul, abs_mul]
        calc
          _ ≤ ((I.card : ℝ) * ((δ : ℝ) * (K : ℝ) ^ (I.card - 1))) *
              (K : ℝ) ^ (∑ J ∈ π.parts.erase I, J.card) :=
            mul_le_mul (hδ I hI) hzprod (abs_nonneg _) (by positivity)
          _ = _ := by rw [← hexp, pow_add]; ring
      · intro z w hzw
        exact Finset.prod_congr rfl hzw
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, single_cumulant_sum_block_cards π]

private noncomputable def gapPartitionWeight {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) : ℝ :=
  (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ)

private theorem gap_uniform_perturbation {n : ℕ} (hn : 0 < n) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Fin n → Ω → ℝ) (M δ : ℝ≥0),
      (∀ i, MemLp (X i) (n : ℝ≥0∞) P ∧ MemLp (Y i) (n : ℝ≥0∞) P ∧
        eLpNorm (X i) (n : ℝ≥0∞) P ≤ M ∧ eLpNorm (Y i) (n : ℝ≥0∞) P ≤ M ∧
        eLpNorm (fun w => X i w - Y i w) (n : ℝ≥0∞) P ≤ δ) →
      |singleCumulantPolynomial (fun I => ∫ w, ∏ i ∈ I, X i w ∂P) -
        singleCumulantPolynomial (fun I => ∫ w, ∏ i ∈ I, Y i w ∂P)| ≤
        C * max 1 (M : ℝ) ^ (n - 1) * δ := by
  classical
  let S := ∑ π : Finpartition (Finset.univ : Finset (Fin n)), |gapPartitionWeight π|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + S * n, by positivity, ?_⟩
  intro Ω _ P _ X Y M δ hXY
  let K : ℝ≥0 := max 1 M
  have hK : (K : ℝ) = max 1 (M : ℝ) := by simp [K]
  have hMK : (M : ℝ≥0∞) ≤ K := ENNReal.coe_le_coe.mpr (le_max_right 1 M)
  have hX (i) := And.intro (hXY i).1 ((hXY i).2.2.1.trans hMK)
  have hY (i) := And.intro (hXY i).2.1 ((hXY i).2.2.2.1.trans hMK)
  let x (I : Finset (Fin n)) := ∫ w, ∏ i ∈ I, X i w ∂P
  let y (I : Finset (Fin n)) := ∫ w, ∏ i ∈ I, Y i w ∂P
  have hx (I) : |x I| ≤ (K : ℝ) ^ I.card := by
    simpa only [Finset.prod_const] using
      (single_block_integrable_and_abs_integral_le P hn I X (fun _ => K)
        (fun i _ => (hX i).1) (fun i _ => (hX i).2)).2
  have hy (I) : |y I| ≤ (K : ℝ) ^ I.card := by
    simpa only [Finset.prod_const] using
      (single_block_integrable_and_abs_integral_le P hn I Y (fun _ => K)
        (fun i _ => (hY i).1) (fun i _ => (hY i).2)).2
  change |(∑ π : Finpartition (Finset.univ : Finset (Fin n)),
    gapPartitionWeight π * ∏ I ∈ π.parts, x I) -
    (∑ π : Finpartition (Finset.univ : Finset (Fin n)),
    gapPartitionWeight π * ∏ I ∈ π.parts, y I)| ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
        |gapPartitionWeight π * ((∏ I ∈ π.parts, x I) - ∏ I ∈ π.parts, y I)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
        |gapPartitionWeight π| * ((n : ℝ) * ((δ : ℝ) * (K : ℝ) ^ (n - 1))) := by
      apply Finset.sum_le_sum
      intro π _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (gap_abs_partition_product_sub_le π x y K δ
          (fun I _ => hx I) (fun I _ => hy I) (fun I _ =>
            gap_block_abs_integral_sub_le P hn I X Y K δ hX hY
              (fun i => (hXY i).2.2.2.2)))
        (abs_nonneg _)
    _ = S * n * (K : ℝ) ^ (n - 1) * δ := by
      rw [← Finset.sum_mul]
      change S * ((n : ℝ) * ((δ : ℝ) * (K : ℝ) ^ (n - 1))) = _
      ring
    _ ≤ (1 + S * n) * max 1 (M : ℝ) ^ (n - 1) * δ := by
      rw [← hK]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
        δ.coe_nonneg

private theorem gap_readout_moments (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) {n : ℕ} (hn : 0 < n)
    (Y : BrownianField → C(ℝ, ℝ)) (hY : Measurable Y)
    (hlaw : (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ R ≥ 1, ∀ X : SingleGapReadout, X.inWindow f (-R) R →
      MemLp (fun w => X.eval f (Y w) (singleGapHeight t ht w)) (n : ℝ≥0∞) (singleProductLaw μ W) ∧
      eLpNorm (fun w => X.eval f (Y w) (singleGapHeight t ht w)) (n : ℝ≥0∞) (singleProductLaw μ W) ≤
        ENNReal.ofReal (K * R) := by
  obtain ⟨K, hK, h⟩ := single_gap_base_moments μ hμ W hW t ht f hn Y hY hlaw
  refine ⟨2 * K, by positivity, fun R hR X hX => ?_⟩
  have hn' : 1 ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hb : ENNReal.ofReal (K * R) + ENNReal.ofReal (K * R) = ENNReal.ofReal (2 * K * R) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  obtain ⟨hD, hY', hM⟩ := h R hR
  cases X with
  | height x =>
    exact ⟨(hD x).1, (hD x).2.trans (by rw [← hb]; exact le_self_add)⟩
  | increment x y =>
    have hx := hY' x (abs_le.mpr hX.1)
    have hy := hY' y (abs_le.mpr hX.2)
    exact ⟨hx.1.sub hy.1, ((eLpNorm_sub_le hn').trans (add_le_add hx.2 hy.2)).trans_eq hb⟩
  | central =>
    exact ⟨hM.1, hM.2.trans (by rw [← hb]; exact le_self_add)⟩

private theorem gap_inWindow_mono {f : FiniteWedge} {X : SingleGapReadout}
    {l r l' r' : ℝ} (hl : l' ≤ l) (hr : r ≤ r') (hX : X.inWindow f l r) :
    X.inWindow f l' r' := by
  have h {x : ℝ} : x ∈ Icc l r → x ∈ Icc l' r' := fun hx => Icc_subset_Icc hl hr hx
  cases X with
  | height => exact h hX
  | increment => exact ⟨h hX.1, h hX.2⟩
  | central => exact ⟨h hX.1, fun x => h (hX.2 x)⟩

/-- All readouts inside two windows separated by a fixed fraction of the radius have
a cumulant bounded by an inverse power, uniformly over the placement of the windows. -/
theorem single_gap_cumulant_separated (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) {n : ℕ} (hn : 0 < n)
    (Y : BrownianField → C(ℝ, ℝ)) (hY : Measurable Y)
    (hlaw : (singleProductLaw μ W).map Y = (W : Measure C(ℝ, ℝ)))
    (hback : ∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
      Y w x = w.2 x - w.2 0 - (singleGapHeight t ht w x - singleGapHeight t ht w 0))
    (η : ℝ) (hη : 0 < η) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ ∀ R ≥ R₀,
      ∀ (l r : ℝ), η * R ≤ l - r →
      ∀ (I : Finset (Fin n)) (X : Fin n → SingleGapReadout),
        I.Nonempty → Iᶜ.Nonempty →
        (∀ i ∈ I, (X i).inWindow f (-R) r) → (∀ i ∉ I, (X i).inWindow f l R) →
        |singleGapCumulant (singleProductLaw μ W)
          (fun i w => (X i).eval f (Y w) (singleGapHeight t ht w))| ≤ C / R := by
  classical
  let P₀ := singleProductLaw μ W
  have hn' : 1 ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
  obtain ⟨A, hA, hpert⟩ := gap_uniform_perturbation hn
  obtain ⟨K, hK, hKbound⟩ := gap_readout_moments μ hμ W hW t ht f hn Y hY hlaw
  obtain ⟨D, R₁, hD, hR₁, hcouple⟩ := single_gap_coupled_readouts μ hμ W hW t ht f hn Y hback
    η n hη (by exact_mod_cast hn)
  let H := 1 + K + D
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨A * H ^ (n - 1) * D, max 1 R₁, by positivity, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro R hR l r hgap I X hI hIc hL hU
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRp : 0 < R := zero_lt_one.trans_le hR1
  have hrl : r ≤ l := by linarith only [hgap, mul_pos hη hRp]
  have hw {B : SingleGapReadout} {u v : ℝ} (h : B.inWindow f u v) : u ≤ v := by
    cases B with
    | height => exact h.1.trans h.2
    | increment => exact h.1.1.trans h.1.2
    | central => exact h.1.1.trans h.1.2
  obtain ⟨i, hi⟩ := hI
  obtain ⟨j, hj⟩ := hIc
  have hl : -R ≤ r := hw (hL i hi)
  have hr : l ≤ R := hw (hU j (Finset.mem_compl.mp hj))
  obtain ⟨Q, Z, hmap, hZ, hind, he⟩ := hcouple R ((le_max_right _ _).trans hR)
    (-R) r l R hl hr hgap I X hL hU
  let Ω := BrownianField × ((SingleGapLabels f n → ℝ) × (SingleGapLabels f n → ℝ))
  let P := (Q : Measure Ω)
  let π : Ω → BrownianField := Prod.fst
  have hp : MeasurePreserving π P P₀ := ⟨measurable_fst, hmap⟩
  let X₀ (i : Fin n) (w : BrownianField) := (X i).eval f (Y w) (singleGapHeight t ht w)
  let U (i : Fin n) := X₀ i ∘ π
  have hX₀ (k) : Measurable (X₀ k) := measurable_single_gap_eval t ht f Y hY _
  have hU₀ (k) : MemLp (U k) (n : ℝ≥0∞) P ∧
      eLpNorm (U k) (n : ℝ≥0∞) P ≤ ENNReal.ofReal (K * R) := by
    have hw' : (X k).inWindow f (-R) R := by
      by_cases hk : k ∈ I
      · exact gap_inWindow_mono le_rfl (hrl.trans hr) (hL k hk)
      · exact gap_inWindow_mono (hl.trans hrl) le_rfl (hU k hk)
    obtain ⟨hm, hb⟩ := hKbound R hR1 (X k) hw'
    exact ⟨hm.comp_measurePreserving hp,
      (eLpNorm_comp_measurePreserving (hX₀ k).aestronglyMeasurable hp).trans_le hb⟩
  let δ : ℝ≥0 := ⟨D * R ^ (-(n : ℝ)), by positivity⟩
  let M : ℝ≥0 := ⟨H * R, by positivity⟩
  have hδ (k) : eLpNorm (Z k - U k) (n : ℝ≥0∞) P ≤ δ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    change eLpNorm (fun w : Ω => Z k w - (X k).eval f (Y w.1) (singleGapHeight t ht w.1))
      (n : ℝ≥0∞) P ≤ ENNReal.ofReal (D * R ^ (-(n : ℝ)))
    exact he k
  have hδD : (δ : ℝ) ≤ D := by
    dsimp [δ]
    exact mul_le_of_le_one_right hD.le (Real.rpow_le_one_of_one_le_of_nonpos hR1 (neg_nonpos.mpr (Nat.cast_nonneg n)))
  have hδM : K * R + (δ : ℝ) ≤ (M : ℝ) := by
    change K * R + (δ : ℝ) ≤ H * R
    have hd := le_mul_of_one_le_right hD.le hR1
    dsimp only [H]
    nlinarith only [hδD, hd, hRp]
  have hZM (k) : eLpNorm (Z k) (n : ℝ≥0∞) P ≤ M := by
    have heq : Z k = (Z k - U k) + U k := (sub_add_cancel _ _).symm
    rw [heq]
    calc
      _ ≤ (δ : ℝ≥0∞) + ENNReal.ofReal (K * R) :=
        (eLpNorm_add_le hn').trans (add_le_add (hδ k) (hU₀ k).2)
      _ ≤ M := by
        have hm : (δ : ℝ) + K * R ≤ (M : ℝ) := by linarith only [hδM]
        calc
          _ = ENNReal.ofReal ((δ : ℝ) + K * R) := by
            rw [ENNReal.ofReal_add δ.coe_nonneg (by positivity), ENNReal.ofReal_coe_nnreal]
          _ ≤ ENNReal.ofReal (M : ℝ) := ENNReal.ofReal_le_ofReal hm
          _ = _ := ENNReal.ofReal_coe_nnreal
  have hZLp (k) : MemLp (Z k) (n : ℝ≥0∞) P := by
    exact (hZM k).trans_lt ENNReal.coe_lt_top
  have hUm (k) : eLpNorm (U k) (n : ℝ≥0∞) P ≤ M := by
    have hm : K * R ≤ (M : ℝ) := by linarith only [hδM, δ.coe_nonneg]
    exact (hU₀ k).2.trans ((ENNReal.ofReal_le_ofReal hm).trans_eq ENNReal.ofReal_coe_nnreal)
  have hδ' (k) : eLpNorm (U k - Z k) (n : ℝ≥0∞) P ≤ δ := by
    rw [← neg_sub, eLpNorm_neg]
    exact hδ k
  have h0 : singleGapCumulant P Z = 0 := single_cumulant_eq_zero_of_indep P Z hZ hZLp I ⟨i, hi⟩ ⟨j, hj⟩ hind
  have hmapC : singleGapCumulant P U = singleGapCumulant P₀ X₀ := by
    unfold singleGapCumulant
    congr 1
    funext J
    have hprod : Measurable (fun w => ∏ i ∈ J, X₀ i w) := Finset.measurable_prod _ fun k _ => hX₀ k
    change (∫ w, (fun v => ∏ i ∈ J, X₀ i v) (π w) ∂P) = _
    rw [← integral_map hp.aemeasurable hprod.aestronglyMeasurable, hp.map_eq]
  have hb := hpert P U Z M δ (fun k => ⟨(hU₀ k).1, hZLp k, hUm k, hZM k, hδ' k⟩)
  change |singleGapCumulant P U - singleGapCumulant P Z| ≤ _ at hb
  rw [hmapC, h0, sub_zero] at hb
  refine hb.trans_eq ?_
  have hM : 1 ≤ (M : ℝ) := by
    have hs : 1 ≤ H := by dsimp only [H]; linarith only [hK, hD]
    exact hs.trans (le_mul_of_one_le_right hH.le hR1)
  rw [max_eq_right hM]
  change A * (H * R) ^ (n - 1) * (D * R ^ (-(n : ℝ))) = A * H ^ (n - 1) * D / R
  rw [Real.rpow_neg hRp.le, Real.rpow_natCast, mul_pow]
  have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hpow : R ^ n = R ^ (n - 1) * R := by
    conv_lhs => rw [← hsucc, pow_succ]
  rw [hpow]
  field_simp

end FPPFluctuations.Landscape.Single

end
