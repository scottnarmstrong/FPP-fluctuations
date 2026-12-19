module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.PNat.Order

/-! A weak limit of pairs of vectors which are approximated in probability by independent
vectors has independent components (landscape.tex, proof of Corollary 10.3: the limits in the
scale and then in the tube width). -/

public section

namespace FPPFluctuations.Landscape.Angles

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-- A property holding eventually at every tolerance holds eventually along some tolerances
tending to zero. -/
theorem angles_diagonal {Q : ℝ → ℕ+ → Prop} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Q ε n) :
    ∃ e : ℕ+ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Q (e n) n := by
  classical
  choose N hN using fun m : ℕ => eventually_atTop.mp (h (1 / ((m : ℝ) + 1)) (by positivity))
  let m (n : ℕ+) := Nat.findGreatest (fun m => N m ≤ n) n
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [eventually_ge_atTop (N M), tendsto_PNat_val_atTop_atTop.eventually_ge_atTop M]
      with n h₁ h₂
    exact Nat.le_findGreatest h₂ h₁
  refine ⟨fun n => 1 / ((m n : ℝ) + 1), tendsto_one_div_add_atTop_nhds_zero_nat.comp hm, ?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  exact hN (m n) n (Nat.findGreatest_spec (P := fun m => N m ≤ n) (Nat.zero_le _) hn)

theorem angles_indep_limit {Ω S ι ι' : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Fintype ι] [Fintype ι'] {P : Measure Ω} [IsProbabilityMeasure P] {η : Measure S}
    [IsProbabilityMeasure η] {X : ℕ+ → Ω → ι → ℝ} {Y : ℕ+ → Ω → ι' → ℝ}
    {X₀ : S → ι → ℝ} {Y₀ : S → ι' → ℝ} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hlim : Tendsto (fun n => ProbabilityMeasure.map (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)
      (fun w => (X n w, Y n w))) atTop
      (𝓝 (ProbabilityMeasure.map (⟨η, inferInstance⟩ : ProbabilityMeasure S)
        (fun a => (X₀ a, Y₀ a)))))
    (happ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ (A : Ω → ι → ℝ) (B : Ω → ι' → ℝ),
      Measurable A ∧ Measurable B ∧ IndepFun A B P ∧
      (∀ i, P {w | ε < |A w i - X n w i|} ≤ ENNReal.ofReal ε) ∧
      ∀ i, P {w | ε < |B w i - Y n w i|} ≤ ENNReal.ofReal ε) : IndepFun X₀ Y₀ η := by
  classical
  obtain ⟨e, he, hgood⟩ := angles_diagonal happ
  have hchoice (n : ℕ+) : ∃ (A : Ω → ι → ℝ) (B : Ω → ι' → ℝ),
      Measurable A ∧ Measurable B ∧ IndepFun A B P ∧
      ((∃ (A : Ω → ι → ℝ) (B : Ω → ι' → ℝ), Measurable A ∧ Measurable B ∧ IndepFun A B P ∧
        (∀ i, P {w | e n < |A w i - X n w i|} ≤ ENNReal.ofReal (e n)) ∧
        ∀ i, P {w | e n < |B w i - Y n w i|} ≤ ENNReal.ofReal (e n)) →
        (∀ i, P {w | e n < |A w i - X n w i|} ≤ ENNReal.ofReal (e n)) ∧
        ∀ i, P {w | e n < |B w i - Y n w i|} ≤ ENNReal.ofReal (e n)) := by
    by_cases h : ∃ (A : Ω → ι → ℝ) (B : Ω → ι' → ℝ), Measurable A ∧ Measurable B ∧
        IndepFun A B P ∧ (∀ i, P {w | e n < |A w i - X n w i|} ≤ ENNReal.ofReal (e n)) ∧
        ∀ i, P {w | e n < |B w i - Y n w i|} ≤ ENNReal.ofReal (e n)
    · obtain ⟨A, B, hA, hB, hAB, h'⟩ := h
      exact ⟨A, B, hA, hB, hAB, fun _ => h'⟩
    · exact ⟨fun _ => 0, fun _ => 0, measurable_const, measurable_const,
        indepFun_const_left _ _, fun h' => (h h').elim⟩
  choose A B hA hB hAB hclose using hchoice
  let V (n : ℕ+) (w : Ω) := (X n w, Y n w)
  let W (n : ℕ+) (w : Ω) := (A n w, B n w)
  have hW (n : ℕ+) : Measurable (W n) := (hA n).prodMk (hB n)
  have hdist : TendstoInMeasure P (W - V) atTop 0 := by
    rw [tendstoInMeasure_iff_dist]
    intro δ hδ
    have hsum : Tendsto (fun n => (∑ _i : ι, ENNReal.ofReal (e n)) +
        ∑ _i : ι', ENNReal.ofReal (e n)) atTop (𝓝 0) := by
      have h₀ : Tendsto (fun n => ENNReal.ofReal (e n)) atTop (𝓝 0) := by
        have h := (ENNReal.continuous_ofReal.tendsto 0).comp he
        rwa [ENNReal.ofReal_zero] at h
      simpa only [Finset.sum_const_zero, add_zero] using
        (tendsto_finsetSum (Finset.univ : Finset ι) fun _ _ => h₀).add
          (tendsto_finsetSum (Finset.univ : Finset ι') fun _ _ => h₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hgood, he.eventually_lt_const hδ] with n hn hen
    obtain ⟨h₁, h₂⟩ := hclose n hn
    calc
      _ ≤ P ((⋃ i, {w | e n < |A n w i - X n w i|}) ∪ ⋃ i, {w | e n < |B n w i - Y n w i|}) := by
        apply measure_mono
        intro w hw
        by_contra hcon
        simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt] at hcon
        have hw' : δ ≤ dist (A n w - X n w, B n w - Y n w) 0 := hw
        refine hw'.not_gt ?_
        rw [dist_zero_right, Prod.norm_def, max_lt_iff, pi_norm_lt_iff hδ, pi_norm_lt_iff hδ]
        exact ⟨fun i => (hcon.1 i).trans_lt hen, fun i => (hcon.2 i).trans_lt hen⟩
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add
        (((measure_iUnion_le _).trans_eq (tsum_fintype _)).trans
          (Finset.sum_le_sum fun i _ => h₁ i))
        (((measure_iUnion_le _).trans_eq (tsum_fintype _)).trans
          (Finset.sum_le_sum fun i _ => h₂ i)))
  have hV : TendstoInDistribution V atTop (fun a => (X₀ a, Y₀ a)) (fun _ => P) η :=
    ⟨fun n => ((hX n).prodMk (hY n)).aemeasurable, (hX₀.prodMk hY₀).aemeasurable, hlim⟩
  have hWlim := (tendstoInDistribution_of_tendstoInMeasure_sub W _ hV hdist
    fun n => (hW n).aemeasurable).tendsto
  let P₀ : ProbabilityMeasure Ω := ⟨P, inferInstance⟩
  let η₀ : ProbabilityMeasure S := ⟨η, inferInstance⟩
  have hfst : Tendsto (fun n => P₀.map (A n)) atTop (𝓝 (η₀.map X₀)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWlim continuous_fst
    refine (h.congr fun n => ?_).trans_eq (congrArg 𝓝 ?_)
    · exact ProbabilityMeasure.toMeasure_injective (Measure.map_map measurable_fst (hW n))
    · exact ProbabilityMeasure.toMeasure_injective
        (Measure.map_map measurable_fst (hX₀.prodMk hY₀))
  have hsnd : Tendsto (fun n => P₀.map (B n)) atTop (𝓝 (η₀.map Y₀)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWlim continuous_snd
    refine (h.congr fun n => ?_).trans_eq (congrArg 𝓝 ?_)
    · exact ProbabilityMeasure.toMeasure_injective (Measure.map_map measurable_snd (hW n))
    · exact ProbabilityMeasure.toMeasure_injective
        (Measure.map_map measurable_snd (hX₀.prodMk hY₀))
  have hprod := (ProbabilityMeasure.continuous_prod.tendsto (η₀.map X₀, η₀.map Y₀)).comp
    (hfst.prodMk_nhds hsnd)
  have hsplit (n : ℕ+) : (P₀.map (A n)).prod (P₀.map (B n)) = P₀.map (W n) :=
    ProbabilityMeasure.toMeasure_injective
      ((indepFun_iff_map_prod_eq_prod_map_map (hA n).aemeasurable (hB n).aemeasurable).mp
        (hAB n)).symm
  have heq := tendsto_nhds_unique (hprod.congr hsplit) hWlim
  rw [indepFun_iff_map_prod_eq_prod_map_map hX₀.aemeasurable hY₀.aemeasurable]
  exact (congrArg ProbabilityMeasure.toMeasure heq).symm

end FPPFluctuations.Landscape.Angles

end
