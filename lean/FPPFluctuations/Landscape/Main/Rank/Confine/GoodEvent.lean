module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import Mathlib.Topology.Order.LeftRightNhds
import FPPFluctuations.Landscape.Main.Rank.Confine.SmallTime
import FPPFluctuations.Landscape.Main.Single.Envelope.Tail
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-! A simultaneous upper envelope and lower diagonal bound at short times (ls:548–553). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

/-- Continuity of the spatial slice at a fixed positive time. -/
theorem rank_confine_continuous_slice (K : Field) (t : ℝ) (ht : 0 < t) :
    Continuous (fun z : ℝ × ℝ => fieldAt K 0 t ht z.1 z.2) := by
  exact K.continuous.comp ((continuous_fst.prodMk
    (continuous_const.prodMk (continuous_snd.prodMk continuous_const))).subtype_mk
      (fun _ => ht))

private theorem confine_measurable_eval (t : ℝ) (ht : 0 < t) (x y : ℝ) :
    Measurable (fun K : Field => fieldAt K 0 t ht x y) :=
  (continuous_eval_const _).measurable

private theorem confine_measurable_uniform {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] {f : Field → α → ℝ} {g : α → ℝ}
    (hf : ∀ K, Continuous (f K)) (hg : Continuous g)
    (hm : ∀ x, Measurable (fun K => f K x)) :
    MeasurableSet {K | ∀ x, f K x ≤ g x} := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense α
  have heq : {K | ∀ x, f K x ≤ g x} = ⋂ x : s, {K | f K x ≤ g x} := by
    ext K
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h x => h x, fun h x => ?_⟩
    have hc : closure s ⊆ {y | f K y ≤ g y} :=
      closure_minimal (fun y hy => h ⟨y, hy⟩) (isClosed_le (hf K) hg)
    exact hc (hd x)
  rw [heq]
  let := hs.to_subtype
  exact MeasurableSet.iInter fun x => measurableSet_le (hm x) measurable_const

private theorem confine_cell_cover (B s : ℝ) (hB : 0 ≤ B) (hs : 0 < s) :
    ∃ (N : ℕ) (a : Fin N → ℝ), (N : ℝ) ≤ 2 * B / s + 1 ∧
      ∀ y, |y| ≤ B → ∃ j, y ∈ Icc (a j) (a j + s) := by
  let N := ⌊2 * B / s⌋₊ + 1
  let a (j : Fin N) := -B + (j.val : ℝ) * s
  refine ⟨N, a, ?_, ?_⟩
  · dsimp only [N]
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  intro y hy
  let z := (y + B) / s
  have hz : 0 ≤ z := div_nonneg (by linarith only [(abs_le.mp hy).1]) hs.le
  have hzB : z ≤ 2 * B / s := div_le_div_of_nonneg_right
    (by linarith only [(abs_le.mp hy).2]) hs.le
  let k := ⌊z⌋₊
  have hk : k < N := Nat.lt_succ_of_le (Nat.floor_mono hzB)
  have hlo := (le_div_iff₀ hs).mp (Nat.floor_le hz)
  have hhi := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one z)
  refine ⟨⟨k, hk⟩, ?_⟩
  change -B + (k : ℝ) * s ≤ y ∧ y ≤ -B + (k : ℝ) * s + s
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

private theorem confine_measure_diagonal (μ : FieldLaw) (t : ℝ) (ht : 0 < t)
    (B v D c ω : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hcell : ∀ a : ℝ, (μ : Measure Field) {K | ∃ x ∈ Icc a (a + t ^ ((2 : ℝ) / 3)),
        fieldAt K 0 t ht x x < -v * t ^ ((1 : ℝ) / 3)}
        ≤ ENNReal.ofReal (D * Real.exp (-c * v ^ ω))) :
    (μ : Measure Field) {K | ∃ y, |y| ≤ B ∧ fieldAt K 0 t ht y y < -v * t ^ ((1 : ℝ) / 3)}
      ≤ ENNReal.ofReal ((2 * B / t ^ ((2 : ℝ) / 3) + 1) * (D * Real.exp (-c * v ^ ω))) := by
  let s := t ^ ((2 : ℝ) / 3)
  obtain ⟨N, a, hN, hcover⟩ := confine_cell_cover B s hB (Real.rpow_pos_of_pos ht _)
  let bad (j : Fin N) : Set Field :=
    {K | ∃ x ∈ Icc (a j) (a j + s), fieldAt K 0 t ht x x < -v * t ^ ((1 : ℝ) / 3)}
  let M := D * Real.exp (-c * v ^ ω)
  have hM : 0 ≤ M := mul_nonneg hD (Real.exp_pos _).le
  calc
    _ ≤ (μ : Measure Field) (⋃ j, bad j) := by
      apply measure_mono
      rintro K ⟨y, hy, hbad⟩
      obtain ⟨j, hj⟩ := hcover y hy
      exact mem_iUnion.mpr ⟨j, y, hj, hbad⟩
    _ ≤ ∑' j, (μ : Measure Field) (bad j) := measure_iUnion_le bad
    _ ≤ ∑' _ : Fin N, ENNReal.ofReal M :=
      ENNReal.tsum_le_tsum fun j => hcell (a j)
    _ = ENNReal.ofReal ((N : ℝ) * M) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hN hM)

private theorem confine_diagonal_power (D c ω p : ℝ) (hD : 0 ≤ D) (hc : 0 < c) (hω : 0 < ω) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (2 * (Real.log (1 / t) ^ 2 + 1) / t ^ ((2 : ℝ) / 3) + 1) *
        (D * Real.exp (-c * (t ^ (-(1 : ℝ) / 12)) ^ ω)) ≤ (3 * D) * t ^ p := by
  have hw := rank_confine_log_growth 1 1 1 0 1 zero_le_one zero_le_one zero_lt_one one_pos
  filter_upwards [hw, rank_confine_diagonal_tail c ω (p + 2) hc hω,
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos))]
    with t hw he ht
  have htpos : 0 < t := ht.1
  have htone : t ≤ 1 := ht.2.le
  let L := Real.log (1 / t) ^ 2
  have hL : 0 ≤ L := sq_nonneg _
  have hw' : (5 + L) * t ≤ 1 := by
    simpa only [one_mul, Real.rpow_one, Real.rpow_zero] using hw
  have hs : t ≤ t ^ ((2 : ℝ) / 3) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge htpos htone
      (by norm_num : (2 : ℝ) / 3 ≤ 1)
  have hnum : 2 * (L + 1) / t ^ ((2 : ℝ) / 3) + 1 ≤ 3 * (5 + L) / t := by
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 2 * (L + 1) by positivity) htpos hs
    refine (add_le_add hdiv (le_refl (1 : ℝ))).trans ?_
    calc
      _ = (2 * (L + 1) + t) / t := by rw [add_div, div_self htpos.ne']
      _ ≤ _ := ?_
    exact div_le_div_of_nonneg_right (by linarith only [hL, htone]) htpos.le
  calc
    _ ≤ (3 * (5 + L) / t) * (D * t ^ (p + 2)) := by gcongr
    _ = (3 * D) * t ^ p * ((5 + L) * t) := by
      rw [Real.rpow_add htpos, Real.rpow_two]
      field_simp [htpos.ne']
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hw'

/-- The good event is measurable and works simultaneously at all starts and all central ends. -/
theorem rank_confine_good_event (μ : FieldLaw) (hgeom : criterion_geometry μ) (p : ℝ) :
    ∃ c C D : ℝ, 0 < c ∧ 0 < C ∧ 0 < D ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ ht : 0 < t,
        let L := Real.log (1 / t) ^ 2
        ∃ E : Set Field, MeasurableSet E ∧
          (μ : Measure Field) Eᶜ ≤ ENNReal.ofReal (D * t ^ p) ∧
          ∀ K ∈ E,
            (∀ x y : ℝ, fieldAt K 0 t ht x y ≤
              C * t ^ ((1 : ℝ) / 3) * (L + Real.log (2 + |x| / t ^ ((2 : ℝ) / 3))) -
              c * |x - y| ^ 2 / t) ∧
            (∀ y : ℝ, |y| ≤ L + 1 → -t ^ ((1 : ℝ) / 4) ≤ fieldAt K 0 t ht y y) := by
  obtain ⟨c, C, κ, hc, hC, hκ, henv⟩ := Single.measure_single_envelope μ hgeom
  obtain ⟨⟨b, D, ω, _, hb, hD, hω, _, hcell⟩, _⟩ := hgeom
  refine ⟨c, C, C + 3 * D, hc, hC, by positivity, ?_⟩
  filter_upwards [rank_confine_envelope_tail c κ p hc hκ,
    confine_diagonal_power D b ω p hD.le hb hω,
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos))] with t htup htdown htr ht
  let L := Real.log (1 / t) ^ 2
  let v := t ^ (-(1 : ℝ) / 12)
  let r := t ^ ((1 : ℝ) / 4)
  have hv : 1 ≤ v := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge ht htr.2.le
      (by norm_num : -(1 : ℝ) / 12 ≤ 0)
  have hvr : -v * t ^ ((1 : ℝ) / 3) = -r := by
    rw [neg_mul, ← Real.rpow_add ht]
    norm_num [r]
  let U (z : ℝ × ℝ) :=
    C * t ^ ((1 : ℝ) / 3) * (L + Real.log (2 + |z.1| / t ^ ((2 : ℝ) / 3))) -
      c * |z.1 - z.2| ^ 2 / t
  let S := {y : ℝ | |y| ≤ L + 1}
  let E₁ : Set Field := {K | ∀ z : ℝ × ℝ, fieldAt K 0 t ht z.1 z.2 ≤ U z}
  let E₂ : Set Field := {K | ∀ y : S, -fieldAt K 0 t ht y y ≤ r}
  have hU : Continuous U := by
    have hlog : Continuous (fun z : ℝ × ℝ => Real.log (2 + |z.1| / t ^ ((2 : ℝ) / 3))) :=
      (continuous_const.add (continuous_fst.abs.div_const _)).log (fun z => ne_of_gt (show 0 < 2 + |z.1| / t ^ ((2 : ℝ) / 3) by positivity))
    exact (continuous_const.mul (continuous_const.add hlog)).sub
      ((continuous_const.mul ((continuous_fst.sub continuous_snd).abs.pow 2)).div_const _)
  have hm₁ : MeasurableSet E₁ := confine_measurable_uniform
    (fun K => rank_confine_continuous_slice K t ht) hU
    (fun z => confine_measurable_eval t ht z.1 z.2)
  have hm₂ : MeasurableSet E₂ := confine_measurable_uniform (fun K =>
    ((rank_confine_continuous_slice K t ht).comp
      (continuous_subtype_val.prodMk continuous_subtype_val)).neg) continuous_const
    (fun y => (confine_measurable_eval t ht y y).neg)
  refine ⟨E₁ ∩ E₂, hm₁.inter hm₂, ?_, ?_⟩
  · have hb₁ : (μ : Measure Field) E₁ᶜ ≤ ENNReal.ofReal (C * t ^ p) := by
      refine (measure_mono ?_).trans ((henv t ht L htup.1).trans ?_)
      · intro K hK
        change ¬ ∀ z : ℝ × ℝ, fieldAt K 0 t ht z.1 z.2 ≤ U z at hK
        push Not at hK
        obtain ⟨z, hz⟩ := hK
        exact ⟨t, ht, le_rfl, z.1, z.2, hz⟩
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htup.2 hC.le)
    have hb₂ : (μ : Measure Field) E₂ᶜ ≤ ENNReal.ofReal ((3 * D) * t ^ p) := by
      refine (measure_mono ?_).trans ((confine_measure_diagonal μ t ht (L + 1) v D b ω
        (by positivity) hD.le (fun a => (hcell t ht a v hv).2)).trans
        (ENNReal.ofReal_le_ofReal htdown))
      intro K hK
      change ¬ ∀ y : S, -fieldAt K 0 t ht y y ≤ r at hK
      push Not at hK
      obtain ⟨y, hy⟩ := hK
      rw [hvr]
      exact ⟨y, y.property, by linarith only [hy]⟩
    calc
      _ = (μ : Measure Field) (E₁ᶜ ∪ E₂ᶜ) := by rw [compl_inter]
      _ ≤ (μ : Measure Field) E₁ᶜ + (μ : Measure Field) E₂ᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (C * t ^ p) + ENNReal.ofReal ((3 * D) * t ^ p) := add_le_add hb₁ hb₂
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  · intro K hK
    refine ⟨fun x y => hK.1 (x, y), fun y hy => ?_⟩
    have hd := hK.2 ⟨y, hy⟩
    exact neg_le.mp hd

end FPPFluctuations.Landscape.Rank
