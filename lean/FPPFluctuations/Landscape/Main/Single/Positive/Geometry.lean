module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Uniform exponential moments for the field intercept in the upper bound of
the height change (ls:289). The integer strips use the summation argument of
`Output.RandomEnvelope`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem summable_positive_exp_strip {a c D κ : ℝ} (hc : 0 < c) (hκ : 1 < κ) :
    Summable (fun n : ℕ => D * Real.exp (a * ((n : ℝ) + 1) - c * (n : ℝ) ^ κ)) := by
  -- Beyond a fixed height, the tail absorbs the exponential weight and a geometric factor.
  have hp := (tendsto_rpow_atTop (sub_pos.mpr hκ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlarge : ∀ᶠ n : ℕ in atTop, a + 1 ≤ c * (n : ℝ) ^ (κ - 1) :=
    (hp.const_mul_atTop hc).eventually_ge_atTop (a + 1)
  have hevent : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ a + 1 ≤ c * (n : ℝ) ^ (κ - 1) :=
    (eventually_ge_atTop 1).and hlarge
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine Summable.mul_left D ?_
  apply (summable_nat_add_iff N).mp
  have hmajor := ((summable_nat_add_iff N).mpr Real.summable_exp_neg_nat).mul_left (Real.exp a)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hmajor
  have hn := hN (n + N) (Nat.le_add_left N n)
  have hnpos : 0 < ((n + N : ℕ) : ℝ) := by exact_mod_cast hn.1
  have hpow : ((n + N : ℕ) : ℝ) ^ κ =
      ((n + N : ℕ) : ℝ) ^ (κ - 1) * ((n + N : ℕ) : ℝ) := by
    simpa only [sub_add_cancel, Real.rpow_one] using
      Real.rpow_add hnpos (κ - 1) 1
  have hprod := mul_le_mul_of_nonneg_right hn.2 hnpos.le
  rw [mul_assoc, ← hpow] at hprod
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hprod]

private noncomputable def positiveStripBound (a c D κ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp a) + ∑' n : ℕ,
    ENNReal.ofReal (D * Real.exp (a * (((n + 1 : ℕ) : ℝ) + 1) -
      c * ((n + 1 : ℕ) : ℝ) ^ κ))

private theorem positiveStripBound_lt_top {a c D κ : ℝ} (hc : 0 < c) (hκ : 1 < κ) :
    positiveStripBound a c D κ < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ((summable_nat_add_iff 1).mpr
      (summable_positive_exp_strip (a := a) (D := D) hc hκ)).tsum_ofReal_lt_top⟩

private theorem lintegral_positive_exp_of_tail {μ : Measure Field} [IsProbabilityMeasure μ]
    {V : Field → ℝ} (hV : Measurable V) {c D κ : ℝ}
    (htail : ∀ v : ℝ, 1 ≤ v →
      μ {K | v < V K} ≤ ENNReal.ofReal (D * Real.exp (-c * v ^ κ)))
    (a : ℝ) (ha : 0 < a) :
    (∫⁻ K, ENNReal.ofReal (Real.exp (a * V K)) ∂μ) ≤ positiveStripBound a c D κ := by
  -- Heights up to 1 use the constant bound. The remaining heights lie in unit strips.
  let strip (n : ℕ) : Set Field := {K | (n : ℝ) < V K ∧ V K ≤ (n : ℝ) + 1}
  let cost (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (a * ((n : ℝ) + 1)))
  let term (n : ℕ) : Field → ℝ≥0∞ := (strip (n + 1)).indicator (fun _ => cost (n + 1))
  let base : ℝ≥0∞ := cost 0
  have hs (n : ℕ) : MeasurableSet (strip n) :=
    (measurableSet_lt measurable_const hV).inter (measurableSet_le hV measurable_const)
  have hm (n : ℕ) : Measurable (term n) := measurable_const.indicator (hs _)
  have hdom (K : Field) : ENNReal.ofReal (Real.exp (a * V K)) ≤ base + ∑' n, term n K := by
    have hexists : ∃ n : ℕ, V K ≤ (n : ℝ) + 1 := by
      obtain ⟨n, hn⟩ := exists_nat_gt (V K)
      exact ⟨n, by linarith only [hn]⟩
    have hcost {n : ℕ} (hn : V K ≤ (n : ℝ) + 1) :
        ENNReal.ofReal (Real.exp (a * V K)) ≤ cost n :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn ha.le))
    generalize he : Nat.find hexists = n
    have hupper : V K ≤ (n : ℝ) + 1 := he ▸ Nat.find_spec hexists
    cases n with
    | zero => exact (hcost hupper).trans (le_self_add)
    | succ m =>
      have hlower : (m : ℝ) + 1 < V K :=
        lt_of_not_ge (Nat.find_min hexists (he ▸ Nat.lt_succ_self m))
      have hK : K ∈ strip (m + 1) := by
        refine ⟨?_, hupper⟩
        rwa [Nat.cast_add, Nat.cast_one]
      have hterm : cost (m + 1) ≤ ∑' n, term n K := by
        simpa only [term, Set.indicator_of_mem hK] using
          (ENNReal.le_tsum (f := fun n => term n K) m)
      exact (hcost hupper).trans (hterm.trans le_add_self)
  have hbound (n : ℕ) : (∫⁻ K, term n K ∂μ) ≤
      ENNReal.ofReal (D * Real.exp (a * (((n + 1 : ℕ) : ℝ) + 1) -
        c * ((n + 1 : ℕ) : ℝ) ^ κ)) := by
    change (∫⁻ K, (strip (n + 1)).indicator (fun _ => cost (n + 1)) K ∂μ) ≤ _
    rw [lintegral_indicator_const (hs _)]
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
    have hmeasure : μ (strip (n + 1)) ≤
        ENNReal.ofReal (D * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ κ)) :=
      (measure_mono fun _ h => h.1).trans (htail _ hn)
    refine (mul_le_mul_right hmeasure _).trans_eq ?_
    dsimp only [cost]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg, neg_mul]
  refine (lintegral_mono hdom).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_tsum (fun n => (hm n).aemeasurable),
    lintegral_const, measure_univ, mul_one]
  exact add_le_add (by simp only [base, cost, Nat.cast_zero, zero_add, mul_one, le_refl])
    (ENNReal.tsum_le_tsum hbound)

private noncomputable def normalizedPositiveIntercept (c t : ℝ) (ht : 0 < t)
    (x : ℝ) (K : Field) : EReal :=
  ⨆ z : ℝ, (((fieldAt K 0 t ht x z + c * |x - z| ^ 2 / t) /
    t ^ ((1 : ℝ) / 3) : ℝ) : EReal)

private theorem measurable_normalizedPositiveIntercept (c t : ℝ) (ht : 0 < t) (x : ℝ) :
    Measurable (normalizedPositiveIntercept c t ht x) := by
  obtain ⟨zs, hzs⟩ := TopologicalSpace.exists_dense_seq ℝ
  let value (K : Field) (z : ℝ) : ℝ :=
    (fieldAt K 0 t ht x z + c * |x - z| ^ 2 / t) / t ^ ((1 : ℝ) / 3)
  have heq (K : Field) :
      normalizedPositiveIntercept c t ht x K = ⨆ n, (value K (zs n) : EReal) := by
    have htuple : Continuous (fun z : ℝ => (x, (0 : ℝ), z, t)) := by fun_prop
    have hfield : Continuous (fun z : ℝ => fieldAt K 0 t ht x z) :=
      K.continuous.comp (htuple.subtype_mk fun _ => ht)
    have hvalue : Continuous (value K) := by dsimp only [value]; fun_prop
    apply le_antisymm
    · apply iSup_le
      intro z
      exact hzs.induction_on z
        (isClosed_le (continuous_coe_real_ereal.comp hvalue) continuous_const)
        (fun n => le_iSup (fun n => (value K (zs n) : EReal)) n)
    · exact iSup_le fun n => le_iSup (fun z : ℝ => (value K z : EReal)) (zs n)
  change Measurable (fun K => normalizedPositiveIntercept c t ht x K)
  simp_rw [heq]
  apply Measurable.iSup
  intro n
  exact measurable_coe_real_ereal.comp <|
    (((ContinuousMap.measurable_eval _).add_const
      (c * |x - zs n| ^ 2 / t)).div_const (t ^ ((1 : ℝ) / 3)))

private theorem measure_positiveIntercept_tail (μ : FieldLaw) {c D κ t : ℝ} (ht : 0 < t)
    (x v : ℝ)
    (hupper : (μ : Measure Field) {K | ∃ (q : ℝ) (hq : 0 < q), q ≤ t ∧
        ∃ x' ∈ Icc x (x + t ^ ((2 : ℝ) / 3)), ∃ y : ℝ,
          v * t ^ ((1 : ℝ) / 3) < fieldAt K 0 q hq x' y + c * |x' - y| ^ 2 / t}
        ≤ ENNReal.ofReal (D * Real.exp (-c * v ^ κ))) :
    (μ : Measure Field) {K | (v : EReal) < normalizedPositiveIntercept c t ht x K}
      ≤ ENNReal.ofReal (D * Real.exp (-c * v ^ κ)) := by
  refine (measure_mono ?_).trans hupper
  intro K hK
  change (v : EReal) < ⨆ z : ℝ, (((fieldAt K 0 t ht x z + c * |x - z| ^ 2 / t) /
    t ^ ((1 : ℝ) / 3) : ℝ) : EReal) at hK
  obtain ⟨z, hz⟩ := lt_iSup_iff.mp hK
  refine ⟨t, ht, le_rfl, x, ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩, z, ?_⟩
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos ht _)).mp (EReal.coe_lt_coe_iff.mp hz)

/-- At each spatial point there is a measurable real upper intercept whose exponential
moment and parabola coefficient can be bounded uniformly in the spatial point. -/
theorem exists_single_positive_intercept (μ : FieldLaw) (hμ : criterion_geometry μ)
    (t : ℝ) (ht : 0 < t) (a : ℝ) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ x : ℝ,
      ∃ V : Field → ℝ, Measurable V ∧
        (∀ᵐ K ∂(μ : Measure Field), ∀ z : ℝ,
          fieldAt K 0 t ht x z ≤ V K - b * |z - x| ^ 2) ∧
        (∫⁻ K, ENNReal.ofReal (Real.exp (a * V K)) ∂(μ : Measure Field)) ≤ M := by
  obtain ⟨⟨c, D, ω, κ, hc, _, _, hκ, hgeometry⟩, _⟩ := hμ
  let s := t ^ ((1 : ℝ) / 3)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  refine ⟨c / t, div_pos hc ht, positiveStripBound (a * s) c D κ,
    positiveStripBound_lt_top hc hκ, fun x => ?_⟩
  let A := normalizedPositiveIntercept c t ht x
  have hA : Measurable A := measurable_normalizedPositiveIntercept c t ht x
  have htail (v : ℝ) (hv : 1 ≤ v) :
      (μ : Measure Field) {K | (v : EReal) < A K} ≤
        ENNReal.ofReal (D * Real.exp (-c * v ^ κ)) :=
    measure_positiveIntercept_tail μ ht x v (hgeometry t ht x v hv).1
  have hfinite : ∀ᵐ K ∂(μ : Measure Field), A K ≠ ⊤ := by
    rw [ae_iff]
    have hpow := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
      (tendsto_rpow_atTop (show 0 < κ by linarith only [hκ]))
    have hlim : Tendsto (fun v : ℝ => ENNReal.ofReal (D * Real.exp (-c * v ^ κ)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal ((Real.tendsto_exp_atBot.comp hpow).const_mul D)
    apply le_antisymm ?_ bot_le
    refine ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun v hv => ?_)
    refine (measure_mono ?_).trans (htail v hv)
    intro K hK
    change ¬ A K ≠ ⊤ at hK
    change (v : EReal) < A K
    rw [not_ne_iff.mp hK]
    exact EReal.coe_lt_top _
  have hrealTail (v : ℝ) (hv : 1 ≤ v) :
      (μ : Measure Field) {K | v < (A K).toReal} ≤
        ENNReal.ofReal (D * Real.exp (-c * v ^ κ)) := by
    refine (measure_mono ?_).trans (htail v hv)
    intro K hK
    change v < (A K).toReal at hK
    by_cases hbot : A K = ⊥
    · rw [hbot, EReal.toReal_bot] at hK
      linarith only [hv, hK]
    · exact (EReal.coe_lt_coe_iff.mpr hK).trans_le (EReal.coe_toReal_le hbot)
  refine ⟨fun K => s * (A K).toReal, measurable_const.mul (measurable_ereal_toReal.comp hA),
    hfinite.mono ?_, ?_⟩
  · intro K hK z
    have hle : (↑((fieldAt K 0 t ht x z + c * |x - z| ^ 2 / t) / s) : EReal) ≤
        ↑(A K).toReal := (le_iSup _ z).trans (EReal.le_coe_toReal hK)
    have h := (div_le_iff₀ hs).mp (EReal.coe_le_coe_iff.mp hle)
    change fieldAt K 0 t ht x z ≤ s * (A K).toReal - (c / t) * |z - x| ^ 2
    rw [abs_sub_comm z x, div_mul_eq_mul_div, mul_comm s]
    linarith only [h]
  · simp_rw [← mul_assoc]
    exact lintegral_positive_exp_of_tail (measurable_ereal_toReal.comp hA) hrealTail
      (a * s) (mul_pos ha hs)

end FPPFluctuations.Landscape.Single

end
