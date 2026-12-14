module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Probability.Martingale.Upcrossing
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Right limits of positive-time continuous martingales from finite-grid upcrossings. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

private def clampTime (x : ℝ) : Icc (0 : ℝ≥0) 1 :=
  ⟨min x.toNNReal 1, zero_le, min_le_right _ _⟩

private noncomputable def rationalTime (j : ℕ) : Icc (0 : ℝ≥0) 1 :=
  clampTime (((Encodable.decode j).getD (0 : ℚ) : ℚ) : ℝ)

private theorem denseRange_rationalTime : DenseRange rationalTime := by
  have hc : Continuous clampTime :=
    (continuous_real_toNNReal.min continuous_const).subtype_mk _
  have hs : Function.Surjective clampTime := by
    intro t
    refine ⟨(t.1 : ℝ), Subtype.ext ?_⟩
    change min (Real.toNNReal (t.1 : ℝ)) 1 = t.1
    rw [Real.toNNReal_coe, min_eq_left t.2.2]
  have hr : DenseRange (fun j => (((Encodable.decode j).getD (0 : ℚ) : ℚ) : ℝ)) := by
    have he := Encodable.surjective_decode_getD ℚ 0
    change DenseRange ((fun q : ℚ => (q : ℝ)) ∘
      (fun j => (Encodable.decode j).getD (0 : ℚ)))
    rw [DenseRange, he.range_comp]
    exact Rat.denseRange_cast
  exact hs.denseRange.comp hr hc

private noncomputable def crossingGrid (n : ℕ) : Finset ℝ≥0 :=
  (Finset.range n).image (fun j => (rationalTime j).1)

private noncomputable def crossingSample (n j : ℕ) : ℝ≥0 :=
  if h : j < (crossingGrid n).card then (crossingGrid n).orderEmbOfFin rfl ⟨j, h⟩ else 1

private theorem crossingGrid_le_one {n : ℕ} {x : ℝ≥0} (hx : x ∈ crossingGrid n) : x ≤ 1 := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  exact (rationalTime j).2.2

private theorem crossingSample_mono (n : ℕ) : Monotone (crossingSample n) := by
  intro i j hij
  unfold crossingSample
  split_ifs with hi hj hj
  · exact (Finset.orderEmbOfFin _ rfl).monotone hij
  · exact crossingGrid_le_one (Finset.orderEmbOfFin_mem _ _ _)
  · exact (hi (hij.trans_lt hj)).elim
  · exact le_rfl

private theorem crossingSample_le_one (n j : ℕ) : crossingSample n j ≤ 1 := by
  unfold crossingSample
  split_ifs
  · exact crossingGrid_le_one (Finset.orderEmbOfFin_mem _ _ _)
  · exact le_rfl

private theorem exists_crossingSample_eq {x : ℝ≥0} {n : ℕ} (hx : x ∈ crossingGrid n) :
    ∃ j, crossingSample n j = x := by
  let j := ((crossingGrid n).orderIsoOfFin rfl).symm ⟨x, hx⟩
  refine ⟨j.val, ?_⟩
  rw [crossingSample, dite_eq_left j.isLt]
  exact congrArg Subtype.val (((crossingGrid n).orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)

private theorem frequently_crossingGrid_visit {g : ℝ≥0 → ℝ} (hg : ContinuousOn g (Ioi 0))
    {S : Set ℝ} (hS : IsOpen S) (hf : ∃ᶠ t in 𝓝[>] (0 : ℝ≥0), g t ∈ S)
    {u : ℝ≥0} (hu : 0 < u) (hu₁ : u ≤ 1) :
    ∃ j, (rationalTime j).1 ∈ Ioo (0 : ℝ≥0) u ∧ g (rationalTime j).1 ∈ S := by
  have hIoo : Ioo (0 : ℝ≥0) u ∈ 𝓝[>] (0 : ℝ≥0) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu))
  obtain ⟨t, hSt, ht⟩ := (hf.and_eventually hIoo).exists
  have hAt := (hg t ht.1).continuousAt (Ioi_mem_nhds ht.1)
  let t' : Icc (0 : ℝ≥0) 1 := ⟨t, zero_le, ht.2.le.trans hu₁⟩
  have hval : Tendsto (fun x : Icc (0 : ℝ≥0) 1 => x.1) (𝓝 t') (𝓝 t) :=
    continuous_subtype_val.continuousAt
  have hS' : ∀ᶠ x : Icc (0 : ℝ≥0) 1 in 𝓝 t', g x.1 ∈ S :=
    (hAt.tendsto.comp hval).eventually (hS.mem_nhds hSt)
  have hu' : ∀ᶠ x : Icc (0 : ℝ≥0) 1 in 𝓝 t', x.1 ∈ Ioo (0 : ℝ≥0) u :=
    hval.eventually (isOpen_Ioo.mem_nhds ht)
  exact denseRange_rationalTime.mem_nhds (hu'.and hS')

private theorem crossingGrid_eventually_many {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hg : ContinuousOn (fun t => X t ω) (Ioi 0)) {a b : ℝ} (hab : a < b)
    (ha : ∃ᶠ t in 𝓝[>] (0 : ℝ≥0), X t ω < a)
    (hb : ∃ᶠ t in 𝓝[>] (0 : ℝ≥0), b < X t ω) (k : ℕ) :
    ∀ᶠ n in atTop, k ≤ upcrossingsBefore a b (fun j => X (crossingSample n j))
      ((crossingGrid n).card + 1) ω := by
  have hmem (j : ℕ) : ∀ᶠ n in atTop, (rationalTime j).1 ∈ crossingGrid n :=
    (eventually_gt_atTop j).mono fun n hn =>
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hn, rfl⟩
  have step (k : ℕ) (u : ℝ≥0) (hu : 0 < u) (hu₁ : u ≤ 1) :
      ∀ᶠ n in atTop, ∃ j, crossingSample n j < u ∧
        k ≤ upcrossingsBefore a b (fun i => X (crossingSample n i)) (j + 1) ω := by
    induction k generalizing u with
    | zero =>
      obtain ⟨l, hl, _⟩ := frequently_crossingGrid_visit hg isOpen_Iio ha hu hu₁
      filter_upwards [hmem l] with n hn
      obtain ⟨j, hj⟩ := exists_crossingSample_eq hn
      exact ⟨j, hj ▸ hl.2, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨r, hr, hhigh⟩ := frequently_crossingGrid_visit hg isOpen_Ioi hb hu hu₁
      obtain ⟨l, hl, hlow⟩ := frequently_crossingGrid_visit hg isOpen_Iio ha
        hr.1 (hr.2.le.trans hu₁)
      filter_upwards [ih _ hl.1 (hl.2.le.trans (hr.2.le.trans hu₁)), hmem l, hmem r]
        with n hn hln hrn
      obtain ⟨j, hj, hjk⟩ := hn
      obtain ⟨i, hi⟩ := exists_crossingSample_eq hln
      obtain ⟨m, hm⟩ := exists_crossingSample_eq hrn
      have hji : j < i :=
        lt_of_not_ge fun h => (hj.trans_le (hi.symm ▸ crossingSample_mono n h)).false
      have him : i ≤ m := le_of_not_gt fun h =>
        (hl.2.trans_le (hm ▸ hi ▸ crossingSample_mono n h.le)).false
      refine ⟨m, hm ▸ hr.2, hjk.trans_lt ?_⟩
      exact upcrossingsBefore_lt_of_exists_upcrossing hab hji (hi ▸ hlow) him (hm ▸ hhigh)
  filter_upwards [step k 1 zero_lt_one le_rfl] with n hn
  obtain ⟨j, hj, hjk⟩ := hn
  have hcard : j < (crossingGrid n).card := by
    by_contra! h
    simp [crossingSample, not_lt.mpr h] at hj
  exact hjk.trans (upcrossingsBefore_mono hab (Nat.succ_le_succ hcard.le) ω)

private noncomputable def crossingFiltration {Ω : Type*} {m : MeasurableSpace Ω}
    (F : Filtration ℝ≥0 m) (n : ℕ) : Filtration ℕ m where
  seq j := F (crossingSample n j)
  mono' := fun _ _ hij => F.mono (crossingSample_mono n hij)
  le' _ := F.le _

/-- A nonnegative martingale with locally continuous positive-time paths and an
integrable common bound through time one has a finite right limit at zero. -/
theorem ae_single_martingale_rightLimit {Ω : Type*} {m : MeasurableSpace Ω}
    {ν : Measure Ω} [IsFiniteMeasure ν] {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X F ν) (hnonneg : ∀ t ω, 0 ≤ X t ω)
    (hcont : ∀ᵐ ω ∂ν, ContinuousOn (fun t => X t ω) (Ioi 0))
    {B : Ω → ℝ} (hB : Integrable B ν) (hbound : ∀ᵐ ω ∂ν, ∀ t ≤ 1, X t ω ≤ B ω) :
    ∀ᵐ ω ∂ν, ∃ v : ℝ, Tendsto (fun t => X t ω) (𝓝[>] 0) (𝓝 v) := by
  let process (n j : ℕ) := X (crossingSample n j)
  have hsample (n : ℕ) : Martingale (process n) (crossingFiltration F n) ν :=
    ⟨fun j => hX.stronglyAdapted _, fun i j hij => hX.2 _ _ (crossingSample_mono n hij)⟩
  have hfinite (a b : ℚ) : ∀ᵐ ω ∂ν, (a : ℝ) < b →
      liminf (fun n => (upcrossingsBefore (a : ℝ) (b : ℝ) (process n)
        ((crossingGrid n).card + 1) ω : ℝ≥0∞)) atTop < ⊤ := by
    by_cases hab : (a : ℝ) < b
    · let U (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
        upcrossingsBefore (a : ℝ) (b : ℝ) (process n) ((crossingGrid n).card + 1) ω
      have hU (n : ℕ) : Measurable (U n) :=
        measurable_from_top.comp ((hsample n).stronglyAdapted.measurable_upcrossingsBefore hab)
      let C := ∫⁻ ω, ENNReal.ofReal (B ω - a) ∂ν
      have hC : C < ⊤ :=
        (lintegral_ofReal_le_lintegral_enorm _).trans_lt (hB.sub (integrable_const _)).2
      let d := ENNReal.ofReal ((b : ℝ) - a)
      have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
      have hestimate (n : ℕ) : (∫⁻ ω, U n ω ∂ν) ≤ C / d := by
        apply (ENNReal.le_div_iff_mul_le (Or.inl hd) (Or.inl ENNReal.ofReal_ne_top)).mpr
        rw [mul_comm]
        refine (mul_le_mul_right (lintegral_mono fun ω => ?_) d).trans
          (((hsample n).submartingale.mul_lintegral_upcrossings_le_lintegral_pos_part
            (a : ℝ) (b : ℝ)).trans (iSup_le fun j => ?_))
        · exact le_iSup (fun N => (upcrossingsBefore (a : ℝ) (b : ℝ) (process n) N ω : ℝ≥0∞)) _
        · apply lintegral_mono_ae
          filter_upwards [hbound] with ω hω
          have hle := hω _ (crossingSample_le_one n j)
          by_cases h : 0 ≤ B ω - a
          · apply ENNReal.ofReal_le_ofReal
            exact max_le (sub_le_sub_right hle _) h
          · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h), ENNReal.ofReal_of_nonpos]
            exact max_le ((sub_le_sub_right hle _).trans (le_of_not_ge h)) le_rfl
      have hlim : (∫⁻ ω, liminf (fun n => U n ω) atTop ∂ν) < ⊤ :=
        ((lintegral_liminf_le hU).trans
          ((liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault)
            (Eventually.of_forall hestimate)))).trans_lt
          (ENNReal.div_lt_top hC.ne hd)
      have hm : Measurable (fun ω => liminf (fun n => U n ω) atTop) := by
        simp_rw [liminf_eq_iSup_iInf_of_nat]
        exact Measurable.iSup fun i => Measurable.iInf fun j => Measurable.iInf fun _ : i ≤ j => hU j
      exact (ae_lt_top hm hlim.ne).mono fun ω hω _ => hω
    · exact Eventually.of_forall fun _ h => (hab h).elim
  have hlevels : ∀ᵐ ω ∂ν, ∀ a b : ℚ, (a : ℝ) < b →
      liminf (fun n => (upcrossingsBefore (a : ℝ) (b : ℝ) (process n)
        ((crossingGrid n).card + 1) ω : ℝ≥0∞)) atTop < ⊤ :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr (hfinite a)
  filter_upwards [hcont, hbound, hlevels] with ω hω hωB hωAB
  refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_ ?_ ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨ha, hb⟩
    have hlim := hωAB a b hab
    obtain ⟨k, hk⟩ := exists_nat_gt (liminf (fun n => (upcrossingsBefore (a : ℝ) (b : ℝ)
      (process n) ((crossingGrid n).card + 1) ω : ℝ≥0∞)) atTop).toReal
    have hlow : (k : ℝ≥0∞) ≤ liminf (fun n => (upcrossingsBefore (a : ℝ) (b : ℝ)
        (process n) ((crossingGrid n).card + 1) ω : ℝ≥0∞)) atTop :=
      le_liminf_of_le (by isBoundedDefault)
        ((crossingGrid_eventually_many X ω hω hab ha hb k).mono fun n hn => Nat.cast_le.mpr hn)
    exact hk.not_ge (by simpa only [ENNReal.toReal_natCast] using
      ENNReal.toReal_mono hlim.ne hlow)
  · exact ⟨B ω, (mem_nhdsGT_iff_exists_Ioo_subset.mpr
      ⟨1, zero_lt_one, fun _ ht => hωB _ ht.2.le⟩)⟩
  · refine ⟨0, ?_⟩
    change ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, 0 ≤ X t ω
    exact Eventually.of_forall fun t => hnonneg t ω

end FPPFluctuations.Landscape.Single
