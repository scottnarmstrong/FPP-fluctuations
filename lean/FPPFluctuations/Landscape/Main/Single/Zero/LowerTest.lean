module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import FPPFluctuations.Landscape.Main.Single.Markov.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Basic

/-! The finite set of diagonal observations controls the loss at time zero (ls:391). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem singleTestProcess_zero_value (W : ProbabilityMeasure C(ℝ, ℝ)) (f : FiniteWedge)
    (lam mu : Set.Ioi (0 : ℝ)) (K : Field) :
    singleTestProcess W f lam mu 0 K = singleTest W lam mu (wedgeBarrier f) := by
  simp [singleTestProcess, singleWedgeEvolution]

private theorem wedge_test_height_attained (f : FiniteWedge) (v : ℝ → ℝ) :
    ∃ x : f.sites, (⨆ y, wedgeBarrier f y - (v y : EReal)) =
      ((f.height x - v x : ℝ) : EReal) := by
  classical
  let value (x : f.sites) := f.height x - v x
  let s := f.sites.attach
  have hn : s.Nonempty := Finset.attach_nonempty_iff.mpr f.nonempty
  have hmax : s.sup' hn value ≤ s.sup' hn value := le_rfl
  obtain ⟨x, _, hx⟩ := (Finset.le_sup'_iff hn).mp hmax
  refine ⟨x, le_antisymm (iSup_le fun y => ?_) ?_⟩
  · by_cases hy : y ∈ f.sites
    · rw [wedgeBarrier, dite_eq_left hy, ← EReal.coe_sub]
      exact EReal.coe_le_coe ((Finset.le_sup' value (Finset.mem_attach _ ⟨y, hy⟩)).trans hx)
    · rw [wedgeBarrier, dite_eq_right hy, EReal.bot_sub]
      exact bot_le
  · have hy := le_iSup (fun y => wedgeBarrier f y - (v y : EReal)) (x : ℝ)
    rwa [wedgeBarrier, dite_eq_left x.property, ← EReal.coe_sub] at hy

/-- A common lower bound for the diagonal values gives a multiplicative bound on the test. -/
theorem singleTestProcess_lower_of_diagonal (W : ProbabilityMeasure C(ℝ, ℝ))
    (f : FiniteWedge) (lam mu : Set.Ioi (0 : ℝ)) (t : ℝ≥0) (ht : 0 < (t : ℝ))
    (K : Field) (δ : ℝ) (hdiag : ∀ x ∈ f.sites, -δ ≤ fieldAt K 0 t ht x x) :
    ENNReal.ofReal (Real.exp (-(t : ℝ) * ((lam : ℝ) ^ 3 + (mu : ℝ) ^ 3) / 3)) *
      (ENNReal.ofReal (Real.exp (-((lam : ℝ) + mu) * δ)) *
        singleTest W lam mu (wedgeBarrier f)) ≤ singleTestProcess W f lam mu t K := by
  classical
  let a := (lam : ℝ) + mu
  have ha : 0 ≤ a := (add_pos lam.property mu.property).le
  let weight := ENNReal.ofReal (Real.exp (-a * δ))
  rw [singleTestProcess, singleWedgeEvolution, dite_eq_left ht]
  refine mul_le_mul_right ?_ _
  unfold singleTest
  rw [mul_left_comm weight, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  apply lintegral_mono
  intro B
  let v := outwardPath B lam mu
  obtain ⟨x, hx⟩ := wedge_test_height_attained f v
  change weight * EReal.exp ((a : EReal) * (⨆ y, wedgeBarrier f y - (v y : EReal))) ≤ _
  rw [hx, ← EReal.coe_mul, EReal.exp_coe]
  have hsite : f.height x + fieldAt K 0 t ht x x ≤ evolveWedge K f 0 t ht x := by
    unfold evolveWedge
    exact Finset.le_sup' (fun z : f.sites => f.height z + fieldAt K 0 t ht z x)
      (Finset.mem_attach _ x)
  have hlower : f.height x - v x - δ ≤ evolveWedge K f 0 t ht x - v x := by
    linarith only [hsite, hdiag x x.property]
  calc
    _ = EReal.exp ((a * (f.height x - v x - δ) : ℝ) : EReal) := by
      dsimp only [weight]
      rw [EReal.exp_coe, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := EReal.exp_monotone (by
      rw [EReal.coe_mul]
      apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr ha)
      exact (EReal.coe_le_coe hlower).trans (by
        rw [EReal.coe_sub]
        exact le_iSup (fun y => (evolveWedge K f 0 t ht y : EReal) - (v y : EReal)) x))

/-- The probability of a loss exceeding the given threshold at one of the initial sites tends to zero. -/
theorem tendsto_single_wedge_low_diagonal (μ : FieldLaw) (hμ : criterion_geometry μ)
    (f : FiniteWedge) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ≥0 => (μ : Measure Field)
      {K | ∃ ht : 0 < (t : ℝ), ∃ x ∈ f.sites, fieldAt K 0 t ht x x < -δ})
      (𝓝 0) (𝓝 0) := by
  obtain ⟨c, C, ω, κ, hc, _, hω, _, htail⟩ := hμ.1
  let F (t : ℝ≥0) := (μ : Measure Field)
    {K | ∃ ht : 0 < (t : ℝ), ∃ x ∈ f.sites, fieldAt K 0 t ht x x < -δ}
  change Tendsto F (𝓝 0) (𝓝 0)
  have hset : insert (0 : ℝ≥0) (Ioi 0) = univ := by
    ext t
    simp only [mem_insert_iff, mem_Ioi, mem_univ, iff_true]
    exact (show 0 ≤ t from zero_le).eq_or_lt.imp Eq.symm id
  rw [← nhdsWithin_univ, ← hset, nhdsWithin_insert, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have hzero : F 0 = 0 := by simp [F]
    rw [← hzero]
    exact tendsto_pure_nhds F 0
  let l := 𝓝[Ioi (0 : ℝ≥0)] 0
  have htpos : ∀ᶠ t : ℝ≥0 in l, 0 < (t : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact NNReal.coe_pos.mpr ht
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, htpos⟩
  let v (t : ℝ≥0) := δ / (t : ℝ) ^ ((1 : ℝ) / 3)
  have hv : Tendsto v l atTop := by
    have hp := (tendsto_rpow_neg_nhdsGT_zero (show -(1 / 3 : ℝ) < 0 by norm_num)).comp hcoe
    refine ((tendsto_const_mul_atTop_of_pos hδ).mpr hp).congr' ?_
    filter_upwards [htpos] with t ht
    simp [v, Real.rpow_neg ht.le, div_eq_mul_inv]
  let bound (t : ℝ≥0) := ENNReal.ofReal (C * Real.exp (-c * v t ^ ω))
  have hb : Tendsto bound l (𝓝 0) := by
    have hpow := (tendsto_rpow_atTop hω).comp hv
    have hexp := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg
      (neg_neg_of_pos hc)).mpr hpow)
    simpa [bound, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hexp : Tendsto (fun t => C * Real.exp (-c * v t ^ ω)) l (𝓝 (C * 0)))
  have hsum : Tendsto (fun t => (f.sites.card : ℝ≥0∞) * bound t) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hb (Or.inr (ENNReal.natCast_ne_top _))
  refine tendsto_const_nhds.squeeze' hsum (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [htpos, hv.eventually_ge_atTop 1] with t ht htv
  have hpower : 0 < (t : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos ht _
  have hid : -v t * (t : ℝ) ^ ((1 : ℝ) / 3) = -δ := by
    rw [neg_mul, show v t = δ / (t : ℝ) ^ ((1 : ℝ) / 3) from rfl, div_mul_cancel₀ _ hpower.ne']
  let low (x : ℝ) : Set Field := {K | fieldAt K 0 t ht x x < -δ}
  calc
    F t ≤ (μ : Measure Field) (⋃ x ∈ f.sites, low x) := by
      apply measure_mono
      rintro K ⟨_, x, hx, hK⟩
      exact mem_iUnion₂.mpr ⟨x, hx, hK⟩
    _ ≤ ∑ x ∈ f.sites, (μ : Measure Field) (low x) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ f.sites, bound t := by
      refine Finset.sum_le_sum fun x _ => ?_
      refine le_trans (measure_mono ?_) ((htail t ht x (v t) htv).2)
      intro K hK
      refine ⟨x, ⟨le_rfl, le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)⟩, ?_⟩
      rwa [hid]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end FPPFluctuations.Landscape.Single
