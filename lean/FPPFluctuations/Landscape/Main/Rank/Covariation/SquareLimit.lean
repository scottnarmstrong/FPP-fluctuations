module

public import FPPFluctuations.Landscape.Main.Rank.Partition.Interval
import FPPFluctuations.Landscape.Main.Rank.Covariation.ContinuousLimit
import FPPFluctuations.Landscape.Main.Rank.Partition.InMeasure
import Mathlib.Basic.NNReal.Basic

/-! Gluing the compact limits and identifying the realized square process (ls:616). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

private noncomputable def bracketUniformGrid (T : ℝ≥0) (k : ℕ → ℕ)
    (n : ℕ) (i : Fin (k n + 2)) : ℝ≥0 :=
  T * (i.val : ℝ≥0) / ((k n : ℝ≥0) + 1)

private theorem bracket_uniform_partitions (T : ℝ≥0) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) : RankIntervalPartitions 0 T k (bracketUniformGrid T k) := by
  constructor
  · intro n
    refine ⟨fun i j hij => ?_, by simp [bracketUniformGrid], ?_⟩
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) bot_le) bot_le
    · simp [bracketUniformGrid, Nat.cast_add, mul_div_cancel_right₀,
        ne_of_gt (show (0 : ℝ≥0) < (k n : ℝ≥0) + 1 by positivity)]
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / ε)
    filter_upwards [hk.eventually (eventually_ge_atTop N)] with n hn i
    have hden : 0 < (k n : ℝ) + 1 := by positivity
    have hT : (T : ℝ) ≤ ε * ((k n : ℝ) + 1) := by
      have hN' := (div_lt_iff₀ hε).mp hN
      have hn' : (N : ℝ) ≤ (k n : ℝ) + 1 :=
        (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)
      exact (hN'.trans_le (mul_le_mul_of_nonneg_right hn' hε.le)).le.trans_eq (mul_comm _ _)
    simp only [bracketUniformGrid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_add, NNReal.coe_one, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      ← sub_div, mul_add, mul_one, add_sub_cancel_left]
    exact (div_le_iff₀ hden).2 hT

private def bracketDyadicSize (k n : ℕ) : ℕ := (k + 1) * 2 ^ n - 1

private theorem bracket_dyadic_size_tendsto (k : ℕ) : Tendsto (bracketDyadicSize k) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  have hn := n.lt_two_pow_self
  have hmul : 2 ^ n ≤ (k + 1) * 2 ^ n := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  change n ≤ (k + 1) * 2 ^ n - 1
  omega

private theorem bracket_sum_adjacent {n : ℕ} (a : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (a i.succ - a i.castSucc)) = a (Fin.last n) - a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, (a i.succ.castSucc - a i.castSucc.castSucc)) +
      (a (Fin.last n).succ - a (Fin.last n).castSucc) = _
    rw [ih (fun i => a i.castSucc), Fin.succ_last, Fin.castSucc_zero]
    ring

private theorem bracket_square_sum {n : ℕ} {u : Fin (n + 1) → ℝ≥0}
    (hu : Monotone u) (x : ℝ≥0 → ℝ) :
    (∑ i : Fin n, (x (u i.succ) - x (u i.castSucc)) * (x (u i.succ) - x (u i.castSucc))) =
      x (u (Fin.last n)) ^ 2 - x (u 0) ^ 2 -
        2 * rankClippedTransform u x (u (Fin.last n)) := by
  have h (i : Fin n) : (x (u i.succ) - x (u i.castSucc)) *
      (x (u i.succ) - x (u i.castSucc)) =
      (x (u i.succ) ^ 2 - x (u i.castSucc) ^ 2) -
        2 * (x (u i.castSucc) * (x (u i.succ) - x (u i.castSucc))) := by ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hs := bracket_sum_adjacent (fun i => x (u i) ^ 2)
  rw [hs, rank_clipped_transform_eq_sum_cut hu]
  simp only [min_eq_right (hu (Fin.le_last _))]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}

/-- The realized squared increments of a continuous martingale converge to a
common continuous process for all deterministic grids of vanishing mesh. -/
theorem rank_exists_continuous_square_covariation
    (hX : Martingale X ℱ P) (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hmax : ∀ T : ℝ≥0, MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X t w|) 4 P) :
    ∃ Q : ℝ≥0 → Ω → ℝ, IsRankCovariation P X X Q := by
  classical
  let H (k : ℕ) : ℝ≥0 := (k : ℝ≥0) + 1
  have hH : Monotone H := fun _ _ h => add_le_add_left (Nat.cast_le.mpr h) _
  have hceil (t : ℝ≥0) : t < H ⌈t⌉₊ :=
    (Nat.le_ceil t).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have h (k : ℕ) := rank_exists_compact_transform_limit hX hcont hmax
    (bracket_uniform_partitions (H k) (bracket_dyadic_size_tendsto k))
  choose R hm hR using h
  let D (k : ℕ) : ℕ → Icc (0 : ℝ≥0) (H k) := fun n =>
    let _ : Nonempty (Icc (0 : ℝ≥0) (H k)) := ⟨⟨0, le_rfl, bot_le⟩⟩
    TopologicalSpace.denseSeq _ n
  have hD (k : ℕ) : DenseRange (D k) := by
    let _ : Nonempty (Icc (0 : ℝ≥0) (H k)) := ⟨⟨0, le_rfl, bot_le⟩⟩
    exact TopologicalSpace.denseRange_denseSeq _
  have hcompat (k j : ℕ) (hkj : k ≤ j) :
      ∀ᵐ w ∂P, ∀ t : Icc (0 : ℝ≥0) (H k),
        R k w t = R j w ⟨t, t.property.1, t.property.2.trans (hH hkj)⟩ := by
    let inc (t : Icc (0 : ℝ≥0) (H k)) : Icc (0 : ℝ≥0) (H j) :=
      ⟨t, t.property.1, t.property.2.trans (hH hkj)⟩
    have he (t : Icc (0 : ℝ≥0) (H k)) : (fun w => R k w t) =ᵐ[P] fun w => R j w (inc t) := by
      have hπ : RankTimePartitions t (bracketUniformGrid t id) :=
        bracket_uniform_partitions t tendsto_id
      exact tendstoInMeasure_ae_unique (hR k t _ hπ) (hR j (inc t) _ hπ)
    have hde := ae_all_iff.mpr (fun n => he (D k n))
    filter_upwards [hde] with w hw t
    have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
    exact congrFun ((hD k).equalizer (R k w).continuous ((R j w).continuous.comp hinc)
      (funext hw)) t
  let G (w : Ω) : Prop :=
    (∀ k j : ℕ, ∀ (hkj : k ≤ j), ∀ t : Icc (0 : ℝ≥0) (H k),
      R k w t = R j w ⟨t, t.property.1, t.property.2.trans (hH hkj)⟩) ∧
      Continuous (fun t => X t w)
  have hG : ∀ᵐ w ∂P, G w := by
    have hh := ae_all_iff.mpr (fun k : ℕ => ae_all_iff.mpr (fun j : ℕ =>
      ae_all_iff.mpr (fun hkj : k ≤ j => hcompat k j hkj)))
    exact hh.and hcont
  let I (t : ℝ≥0) (w : Ω) := R ⌈t⌉₊ w ⟨t, bot_le, (hceil t).le⟩
  have hI (w : Ω) (hw : G w) (k : ℕ) (t : Icc (0 : ℝ≥0) (H k)) : I t w = R k w t := by
    rcases le_total ⌈(t : ℝ≥0)⌉₊ k with h | h
    · exact hw.1 _ _ h ⟨t, bot_le, (hceil t).le⟩
    · exact (hw.1 _ _ h t).symm
  have hIc (w : Ω) (hw : G w) : Continuous (fun t => I t w) := by
    rw [continuous_iff_continuousAt]
    intro t
    let k := ⌈t⌉₊
    have ht : t < H k := hceil t
    have hOn : ContinuousOn (fun s => I s w) (Icc (0 : ℝ≥0) (H k)) :=
      continuousOn_iff_continuous_domRestrict.mpr (by
        convert (R k w).continuous using 1
        exact funext (fun s => hI w hw k s))
    have hnhds : Icc (0 : ℝ≥0) (H k) ∈ 𝓝 t :=
      mem_of_superset (Iio_mem_nhds ht) (fun _ hs => ⟨bot_le, hs.le⟩)
    exact (hOn t ⟨bot_le, ht.le⟩).continuousAt hnhds
  let Q (t : ℝ≥0) (w : Ω) :=
    if G w then X t w ^ 2 - X 0 w ^ 2 - 2 * I t w else 0
  have hQ (t : ℝ≥0) : Q t =ᵐ[P] fun w => X t w ^ 2 - X 0 w ^ 2 - 2 * I t w := by
    filter_upwards [hG] with w hw
    simp only [Q, ite_eq_left hw]
  have hXm (t : ℝ≥0) : AEMeasurable (X t) P := (hX.integrable t).aemeasurable
  have hB (t : ℝ≥0) : AEMeasurable (fun w => X t w ^ 2 - X 0 w ^ 2) P :=
    ((hXm t).pow_const _).sub ((hXm 0).pow_const _)
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro t
    exact ((hB t).sub (aemeasurable_const.mul (hm _ _))).congr (hQ t).symm
  · filter_upwards [hG] with w hw
    simp only [Q, ite_eq_left hw]
    exact ((hw.2.pow 2).sub continuous_const).sub (continuous_const.mul (hIc w hw))
  · intro t π hπ
    have hL := hR ⌈t⌉₊ ⟨t, bot_le, (hceil t).le⟩ π hπ
    have hBlim : TendstoInMeasure P (fun _ : ℕ => fun w => X t w ^ 2 - X 0 w ^ 2)
        atTop (fun w => X t w ^ 2 - X 0 w ^ 2) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      simpa only [sub_self, norm_zero, not_le_of_gt hε, Set.ofPred_false, measure_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    have hmul := rank_tendstoInMeasure_mul_left (c := fun _ => 2) aemeasurable_const hL
    refine (rank_tendstoInMeasure_sub hBlim hmul).congr (fun n => ?_) (hQ t).symm
    refine Eventually.of_forall fun w => ?_
    have hs := bracket_square_sum (hπ.1 n).1 (fun s => X s w)
    rw [(hπ.1 n).2.1, (hπ.1 n).2.2] at hs
    exact hs.symm

end FPPFluctuations.Landscape.Rank
