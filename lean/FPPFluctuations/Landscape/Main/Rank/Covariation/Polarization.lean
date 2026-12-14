module

public import FPPFluctuations.Landscape.Main.Rank.Partition.Interval
import FPPFluctuations.Landscape.Main.Rank.Covariation.Conditional
import FPPFluctuations.Landscape.Main.Rank.Covariation.SquareLimit
import FPPFluctuations.Landscape.Main.Rank.Partition.InMeasure
import FPPFluctuations.Landscape.Main.Rank.Square.Orthogonal
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.ProjIcc

/-! Polarization gives continuous covariation for realized and conditional partition sums
(ls:616). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}

private theorem compact_maximum_aemeasurable {Z : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, AEMeasurable (Z t) P) (hc : ∀ᵐ w ∂P, Continuous (fun t => Z t w))
    (T : ℝ≥0) : AEMeasurable (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |Z t w|) P := by
  let p := projIcc (0 : ℝ≥0) T bot_le
  let d (q : ℚ) : Icc (0 : ℝ≥0) T := p (Real.toNNReal (q : ℝ))
  have hd : DenseRange d := by
    have hp : Function.Surjective (p ∘ Real.toNNReal) :=
      (projIcc_surjective bot_le).comp (fun x => ⟨x, Real.toNNReal_coe⟩)
    exact hp.denseRange.comp Rat.denseRange_cast
      (continuous_projIcc.comp continuous_real_toNNReal)
  have he : AEMeasurable (fun w => ⨆ q : ℚ, |Z (d q) w|) P :=
    AEMeasurable.iSup fun q => by simpa only [Real.norm_eq_abs] using (hm (d q)).norm
  refine he.congr ?_
  filter_upwards [hc] with w hw
  let f (t : Icc (0 : ℝ≥0) T) := |Z t w|
  have hf : Continuous f := hw.abs.comp continuous_subtype_val
  have hb : BddAbove (range f) := by
    have hcompact : IsCompact ((fun t : ℝ≥0 => |Z t w|) '' Icc 0 T) :=
      isCompact_Icc.image hw.abs
    exact hcompact.bddAbove.mono (by rintro _ ⟨t, rfl⟩; exact ⟨t, t.property, rfl⟩)
  have hbd : BddAbove (range (f ∘ d)) := hb.mono (range_comp_subset_range _ _)
  let _ : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
  change (⨆ q : ℚ, (f ∘ d) q) = ⨆ t, f t
  refine le_antisymm (ciSup_le fun q => le_ciSup hb (d q)) (ciSup_le fun t => ?_)
  exact hd.induction_on t (isClosed_le hf continuous_const) (fun q => le_ciSup hbd q)

private theorem compact_maximum_memLp_of_bound
    {X Y Z : ℝ≥0 → Ω → ℝ} (hm : ∀ t, AEMeasurable (Z t) P)
    (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w) ∧ Continuous (fun t => Y t w))
    (hcZ : ∀ᵐ w ∂P, Continuous (fun t => Z t w))
    (hZ : ∀ t w, |Z t w| ≤ |X t w| + |Y t w|)
    {T : ℝ≥0} (hmaxX : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X t w|) 4 P)
    (hmaxY : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |Y t w|) 4 P) :
    MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |Z t w|) 4 P := by
  refine (hmaxX.add hmaxY).mono (compact_maximum_aemeasurable hm hcZ T).aestronglyMeasurable ?_
  filter_upwards [hcont, hcZ] with w hw hz
  let _ : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
  rw [Real.norm_of_nonneg ((abs_nonneg _).trans (rank_square_abs_le_max w hz bot_le)),
    Real.norm_eq_abs]
  refine (ciSup_le fun t => ?_).trans (le_abs_self _)
  exact (hZ t w).trans (add_le_add (rank_square_abs_le_max w hw.1 t.property.2)
    (rank_square_abs_le_max w hw.2 t.property.2))

/-- The continuous covariation is the limit in probability of both realized products
and their left conditional expectations. -/
theorem rank_exists_continuous_covariation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (X Y : ℝ≥0 → Ω → ℝ) (hX : Martingale X ℱ P) (hY : Martingale Y ℱ P)
    (hcont : ∀ᵐ w ∂P, Continuous (fun t => X t w) ∧ Continuous (fun t => Y t w))
    (hmax : ∀ T : ℝ≥0, MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |X t w|) 4 P ∧
      MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |Y t w|) 4 P) :
    ∃ Q : ℝ≥0 → Ω → ℝ, IsRankCovariation P X Y Q ∧
      ∀ (T : ℝ≥0) (π : ∀ n : ℕ, Fin (n + 2) → ℝ≥0), RankTimePartitions T π →
        TendstoInMeasure P (fun n w => ∑ i : Fin (n + 1),
          P[(fun v => (X (π n i.succ) v - X (π n i.castSucc) v) *
            (Y (π n i.succ) v - Y (π n i.castSucc) v)) | ℱ (π n i.castSucc)] w)
          atTop (Q T) := by
  let U := X + Y
  let V := X - Y
  have hU : Martingale U ℱ P := hX.add hY
  have hV : Martingale V ℱ P := hX.sub hY
  have hcU : ∀ᵐ w ∂P, Continuous (fun t => U t w) := hcont.mono fun _ hw => hw.1.add hw.2
  have hcV : ∀ᵐ w ∂P, Continuous (fun t => V t w) := hcont.mono fun _ hw => hw.1.sub hw.2
  have hmaxU (T : ℝ≥0) : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |U t w|) 4 P :=
    compact_maximum_memLp_of_bound (fun t => (hU.integrable t).aemeasurable) hcont hcU
      (fun t w => abs_add_le (X t w) (Y t w)) (hmax T).1 (hmax T).2
  have hmaxV (T : ℝ≥0) : MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |V t w|) 4 P :=
    compact_maximum_memLp_of_bound (fun t => (hV.integrable t).aemeasurable) hcont hcV
      (fun t w => abs_sub (X t w) (Y t w)) (hmax T).1 (hmax T).2
  obtain ⟨Q₁, hQ₁⟩ := rank_exists_continuous_square_covariation hU hcU hmaxU
  obtain ⟨Q₂, hQ₂⟩ := rank_exists_continuous_square_covariation hV hcV hmaxV
  let Q (t : ℝ≥0) (w : Ω) := (1 / 4 : ℝ) * (Q₁ t w - Q₂ t w)
  have hQ : IsRankCovariation P X Y Q := by
    refine ⟨fun t => aemeasurable_const.mul ((hQ₁.1 t).sub (hQ₂.1 t)), ?_, ?_⟩
    · filter_upwards [hQ₁.2.1, hQ₂.2.1] with w h₁ h₂
      exact continuous_const.mul (h₁.sub h₂)
    · intro t π hπ
      have h := rank_tendstoInMeasure_sub (hQ₁.2.2 t π hπ) (hQ₂.2.2 t π hπ)
      refine (rank_tendstoInMeasure_mul_left (c := fun _ => (1 / 4 : ℝ))
        aemeasurable_const h).congr (fun n => Eventually.of_forall fun w => ?_) EventuallyEq.rfl
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [U, V, Pi.add_apply, Pi.sub_apply]
      ring
  exact ⟨Q, hQ, rank_conditional_increment_products_tendsto hX hY hcont hmax hQ⟩

end FPPFluctuations.Landscape.Rank
