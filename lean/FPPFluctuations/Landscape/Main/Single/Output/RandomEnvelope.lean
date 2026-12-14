module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import FPPFluctuations.Landscape.Main.Single.Envelope.Tail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! A measurable envelope with all positive exponential moments (ls:233–242). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem summable_single_exp_strip {a c D κ : ℝ} (hc : 0 < c) (hκ : 1 < κ) :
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

private theorem integrable_single_exp_of_tail {μ : Measure Field} [IsFiniteMeasure μ]
    {V : Field → ℝ} (hV : Measurable V) {c D κ : ℝ} (hc : 0 < c) (hκ : 1 < κ)
    (htail : ∀ v : ℝ, 1 ≤ v →
      μ {K | v < V K} ≤ ENNReal.ofReal (D * Real.exp (-c * v ^ κ)))
    (a : ℝ) (ha : 0 < a) :
    Integrable (fun K => Real.exp (a * V K)) μ := by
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
  have hsum : (∑' n, ∫⁻ K, term n K ∂μ) < ⊤ := by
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
    exact (ENNReal.tsum_le_tsum hbound).trans_lt
      (((summable_nat_add_iff 1).mpr
        (summable_single_exp_strip (a := a) (D := D) hc hκ)).tsum_ofReal_lt_top)
  have hmeas : Measurable (fun K => Real.exp (a * V K)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hV)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  refine (lintegral_mono hdom).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_tsum (fun n => (hm n).aemeasurable)]
  exact ENNReal.add_lt_top.mpr ⟨by
    apply lintegral_const_lt_top
    exact ENNReal.ofReal_ne_top, hsum⟩

private abbrev OutputTest (T : ℝ) := Ioc (0 : ℝ) T × ℝ × ℝ

private noncomputable def normalizedOutputTest (T A c : ℝ) (K : Field)
    (z : OutputTest T) : ℝ :=
  (fieldAt K 0 z.1 z.1.property.1 z.2.1 z.2.2 + c * |z.2.1 - z.2.2| ^ 2 / T) / A -
    Real.log (2 + |z.2.1| / T ^ ((2 : ℝ) / 3))

private theorem measurable_normalizedOutputTest (T A c : ℝ) (z : OutputTest T) :
    Measurable (fun K => normalizedOutputTest T A c K z) := by
  have h : Measurable (fun K : Field => fieldAt K 0 z.1 z.1.property.1 z.2.1 z.2.2) :=
    (continuous_eval_const _).measurable
  exact ((h.add_const _).div_const _).sub_const _

private theorem continuous_normalizedOutputTest (T A c : ℝ) (hT : 0 < T) (K : Field) :
    Continuous (normalizedOutputTest T A c K) := by
  have htuple : Continuous (fun z : OutputTest T => (z.2.1, (0 : ℝ), z.2.2, (z.1 : ℝ))) := by
    fun_prop
  have heval : Continuous (fun z : OutputTest T =>
      fieldAt K 0 z.1 z.1.property.1 z.2.1 z.2.2) :=
    K.continuous.comp (htuple.subtype_mk fun z => z.1.property.1)
  have hlog : Continuous (fun z : OutputTest T =>
      Real.log (2 + |z.2.1| / T ^ ((2 : ℝ) / 3))) := by
    refine Continuous.log (by fun_prop) (fun z => ?_)
    exact ne_of_gt (by positivity)
  exact ((heval.add (by fun_prop)).div_const _).sub hlog

/-- The spatial logarithmic envelope with a single measurable height and all positive
exponential moments. The bound holds on one event for all tests, including time `T`. -/
theorem exists_single_random_output_envelope (μ : FieldLaw) (hμ : criterion_geometry μ)
    (T : ℝ) (hT : 0 < T) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ V : Field → ℝ,
      Measurable V ∧ (∀ K, 0 ≤ V K) ∧
      (∀ a > (0 : ℝ), Integrable (fun K => Real.exp (a * V K)) (μ : Measure Field)) ∧
      ∀ᵐ K ∂(μ : Measure Field), ∀ (q : ℝ) (hq : 0 < q), q ≤ T →
        ∀ x y : ℝ, fieldAt K 0 q hq x y ≤
          A * (V K + Real.log (2 + |x| / T ^ ((2 : ℝ) / 3))) - c * |x - y| ^ 2 / T := by
  obtain ⟨c, D, κ, hc, hD, hκ, htail⟩ := measure_single_envelope μ hμ
  let A := D * T ^ ((1 : ℝ) / 3)
  have hA : 0 < A := mul_pos hD (Real.rpow_pos_of_pos hT _)
  have : Nonempty (OutputTest T) := ⟨⟨⟨T, hT, le_rfl⟩, 0, 0⟩⟩
  obtain ⟨tests, hdense⟩ := TopologicalSpace.exists_dense_seq (OutputTest T)
  let W (K : Field) : ℝ≥0∞ := ⨆ n, ENNReal.ofReal (normalizedOutputTest T A c K (tests n))
  have hW : Measurable W :=
    Measurable.iSup fun n => (measurable_normalizedOutputTest T A c (tests n)).ennreal_ofReal
  have hWtail (v : ℝ) (hv : 1 ≤ v) :
      (μ : Measure Field) {K | ENNReal.ofReal v < W K} ≤
        ENNReal.ofReal (D * Real.exp (-c * v ^ κ)) := by
    refine (measure_mono ?_).trans (htail T hT v hv)
    intro K hK
    change ENNReal.ofReal v < ⨆ n, ENNReal.ofReal (normalizedOutputTest T A c K (tests n))
      at hK
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hK
    let z := tests n
    have hp : v < normalizedOutputTest T A c K z := by
      by_contra! h
      exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal h)) hn
    refine ⟨z.1, z.1.property.1, z.1.property.2, z.2.1, z.2.2, ?_⟩
    dsimp only [normalizedOutputTest] at hp
    have h := (lt_div_iff₀ hA).mp (lt_sub_iff_add_lt.mp hp)
    rw [mul_comm _ A] at h
    exact sub_lt_iff_lt_add.mpr h
  have hfinite : ∀ᵐ K ∂(μ : Measure Field), W K ≠ ⊤ := by
    rw [ae_iff]
    simp only [not_not]
    have hlim : Tendsto (fun v : ℝ => ENNReal.ofReal (D * Real.exp (-c * v ^ κ))) atTop (𝓝 0) := by
      have ht := (tendsto_rpow_atTop (show 0 < κ by linarith only [hκ])).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hc)
      simpa only [Function.comp_apply, mul_zero, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal ((Real.tendsto_exp_atBot.comp ht).const_mul D)
    apply le_antisymm ?_ bot_le
    refine ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun v hv => ?_)
    refine (measure_mono ?_).trans (hWtail v hv)
    intro K hK
    change W K = ⊤ at hK
    change ENNReal.ofReal v < W K
    rw [hK]
    exact ENNReal.ofReal_lt_top
  let V (K : Field) := (W K).toReal
  have hV : Measurable V := hW.ennreal_toReal
  have hVtail (v : ℝ) (hv : 1 ≤ v) :
      (μ : Measure Field) {K | v < V K} ≤ ENNReal.ofReal (D * Real.exp (-c * v ^ κ)) := by
    refine (measure_mono ?_).trans (hWtail v hv)
    intro K hK
    change v < (W K).toReal at hK
    change ENNReal.ofReal v < W K
    have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (show 0 ≤ v by linarith only [hv])).mpr hK
    exact h.trans_le ENNReal.ofReal_toReal_le
  refine ⟨c, A, hc, hA, V, hV, fun _ => ENNReal.toReal_nonneg,
    integrable_single_exp_of_tail hV hc hκ hVtail, ?_⟩
  filter_upwards [hfinite] with K hK
  intro q hq hqT x y
  let z : OutputTest T := ⟨⟨q, hq, hqT⟩, x, y⟩
  have hz : normalizedOutputTest T A c K z ≤ V K := by
    refine hdense.induction_on z (isClosed_le (continuous_normalizedOutputTest T A c hT K)
      continuous_const) ?_
    intro n
    have hle : ENNReal.ofReal (normalizedOutputTest T A c K (tests n)) ≤ W K :=
      le_iSup (fun n => ENNReal.ofReal (normalizedOutputTest T A c K (tests n))) n
    have hreal := ENNReal.toReal_mono hK hle
    rw [ENNReal.toReal_ofReal'] at hreal
    exact (le_max_left _ _).trans hreal
  change (fieldAt K 0 q hq x y + c * |x - y| ^ 2 / T) / A -
    Real.log (2 + |x| / T ^ ((2 : ℝ) / 3)) ≤ V K at hz
  have h := (div_le_iff₀ hA).mp (sub_le_iff_le_add.mp hz)
  rw [mul_comm _ A] at h
  exact le_sub_iff_add_le.mpr h

end FPPFluctuations.Landscape.Single

end
