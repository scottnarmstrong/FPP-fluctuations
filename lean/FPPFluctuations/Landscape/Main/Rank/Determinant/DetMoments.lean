module

public import FPPFluctuations.Landscape.Main.Rank.Step.TestIdentities
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import FPPFluctuations.Landscape.Main.Rank.Detalg.Bounds
import FPPFluctuations.Landscape.Main.Rank.Square.Orthogonal
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.ProjIcc

/-! Compact-time determinant moments and the simultaneous identity in eq:minors
(ls:387–391, 600–607). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Compact-time absolute maxima of continuous paths are measurable through a countable
dense family of times, including in the degenerate interval at time zero. -/
theorem rank_det_maximum_aemeasurable {Z : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, AEMeasurable (Z t) P) (hc : ∀ w, Continuous (fun t => Z t w))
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
  refine he.congr (ae_of_all _ fun w => ?_)
  let f (t : Icc (0 : ℝ≥0) T) := |Z t w|
  have hf : Continuous f := (hc w).abs.comp continuous_subtype_val
  have hb : BddAbove (range f) := by
    have hcompact : IsCompact ((fun t : ℝ≥0 => |Z t w|) '' Icc 0 T) :=
      isCompact_Icc.image (hc w).abs
    exact hcompact.bddAbove.mono (by rintro _ ⟨t, rfl⟩; exact ⟨t, t.property, rfl⟩)
  have hbd : BddAbove (range (f ∘ d)) := hb.mono (range_comp_subset_range _ _)
  let _ : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
  change (⨆ q : ℚ, (f ∘ d) q) = ⨆ t, f t
  refine le_antisymm (ciSup_le fun q => le_ciSup hb (d q)) (ciSup_le fun t => ?_)
  exact hd.induction_on t (isClosed_le hf continuous_const) (fun q => le_ciSup hbd q)

omit [MeasurableSpace Ω] in
/-- Continuity of the determinant process follows from the continuity of the entries. -/
theorem rank_det_continuous {k : ℕ} {M : ℝ≥0 → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hc : ∀ i j w, Continuous (fun t => M t w i j)) (w : Ω) :
    Continuous (fun t => (M t w).det) :=
  Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => hc i j w)

/-- A finite sum of entry maxima gives a common envelope with every finite moment. -/
theorem rank_det_exists_entry_envelope [IsFiniteMeasure P] {k : ℕ}
    {M : ℝ≥0 → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hc : ∀ i j w, Continuous (fun t => M t w i j)) (T : ℝ≥0)
    (hmom : ∀ i j (r : ℝ≥0∞), r < ∞ →
      MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |M t w i j|) r P) :
    ∃ R : Ω → ℝ, (∀ w, 1 ≤ R w) ∧ (∀ t ≤ T, ∀ w i j, |M t w i j| ≤ R w) ∧
      ∀ r : ℝ≥0∞, r < ∞ → MemLp R r P := by
  let A (ij : Fin k × Fin k) (w : Ω) := ⨆ t : Icc (0 : ℝ≥0) T, |M t w ij.1 ij.2|
  have hA (ij : Fin k × Fin k) (w : Ω) : 0 ≤ A ij w :=
    Real.iSup_nonneg fun _ => abs_nonneg _
  refine ⟨fun w => 1 + ∑ ij, A ij w, fun w => ?_, ?_, fun r hr => ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun ij _ => hA ij w)
  · intro t ht w i j
    calc
      |M t w i j| ≤ A (i, j) w := rank_square_abs_le_max (X := fun t w => M t w i j) w (hc i j w) ht
      _ ≤ ∑ ij, A ij w :=
        Finset.single_le_sum (fun ij _ => hA ij w) (Finset.mem_univ (i, j))
      _ ≤ 1 + ∑ ij, A ij w := le_add_of_nonneg_left zero_le_one
  · have hs : MemLp (fun w => ∑ ij, A ij w) r P :=
      memLp_finsetSum Finset.univ (f := A) fun ij _ => hmom ij.1 ij.2 r hr
    exact (memLp_const (1 : ℝ)).add hs

/-- The determinant maximum inherits all positive real moments from the entries. -/
theorem rank_det_integrable_maximum [IsFiniteMeasure P] {k : ℕ}
    {M : ℝ≥0 → Ω → Matrix (Fin k) (Fin k) ℝ}
    (hc : ∀ i j w, Continuous (fun t => M t w i j))
    (hm : ∀ t i j, AEMeasurable (fun w => M t w i j) P) (T : ℝ≥0)
    (hmom : ∀ i j (r : ℝ≥0∞), r < ∞ →
      MemLp (fun w => ⨆ t : Icc (0 : ℝ≥0) T, |M t w i j|) r P)
    (p : ℝ) (hp : 0 < p) :
    Integrable (fun w => (⨆ t : Icc (0 : ℝ≥0) T, |(M t w).det|) ^ p) P := by
  have hmD (t : ℝ≥0) : AEMeasurable (fun w => (M t w).det) P :=
    (continuous_id.matrix_det : Continuous (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => hm t i j)
  have hmMax := rank_det_maximum_aemeasurable hmD (rank_det_continuous hc) T
  cases k with
  | zero => simp
  | succ k =>
    let _ : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
    obtain ⟨R, hR, hbound, hmomR⟩ := rank_det_exists_entry_envelope hc T hmom
    let B (w : Ω) := Real.sqrt ((k + 1 : ℕ) : ℝ) * R w
    have hB (w : Ω) : 0 ≤ B w := mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (hR w))
    have hr : 0 < (k + 1 : ℕ) * p := mul_pos (by positivity) hp
    have hLp : MemLp B (ENNReal.ofReal ((k + 1 : ℕ) * p)) P :=
      (hmomR _ ENNReal.ofReal_lt_top).const_mul _
    have hint := hLp.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr)
      ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal hr.le, Real.norm_of_nonneg (hB _)] at hint
    refine hint.mono' (hmMax.pow aemeasurable_const).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _) _),
      Real.rpow_mul (hB w), Real.rpow_natCast]
    exact Real.rpow_le_rpow (Real.iSup_nonneg fun _ => abs_nonneg _)
      (rank_det_iSup_abs_le _ _ (zero_le_one.trans (hR w))
        (fun s i j => hbound s s.property.2 w i j)) hp.le

/-- The version event yields the determinant discount identity at every time. -/
theorem rank_det_discount_ae {k : ℕ} {μ : FieldLaw} {f : FiniteWedge}
    {lam nu : Fin k → PositiveParameter} {M : ℝ≥0 → Field → Matrix (Fin k) (Fin k) ℝ}
    (hM : IsRankWedgeTestVersion μ f lam nu M) :
    ∀ᵐ K ∂(μ : Measure Field), ∀ t : ℝ≥0,
      (M t K).det =
        Real.exp (-(t : ℝ) / 3 * ∑ i, ((lam i).1 ^ 3 + (nu i).1 ^ 3)) *
        (Matrix.of fun i j =>
          if ht : 0 < (t : ℝ) then
            (rankProfileTest (lam i) (nu j) (evolveWedgeProfile f 0 t ht K)).toReal
          else (rankGridTest (lam i) (nu j) f.sites f.height).toReal).det := by
  filter_upwards [hM] with K hK
  intro t
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    if ht : 0 < (t : ℝ) then
      (rankProfileTest (lam i) (nu j) (evolveWedgeProfile f 0 t ht K)).toReal
    else (rankGridTest (lam i) (nu j) f.sites f.height).toReal
  have hentry : M t K =
      Matrix.of fun i j => Real.exp (-(t : ℝ) * ((lam i).1 ^ 3 + (nu j).1 ^ 3) / 3) *
        A i j := by
    ext i j
    rw [Matrix.of_apply]
    have h := congrArg ENNReal.toReal (hK t i j).2
    rw [ENNReal.toReal_ofReal (hK t i j).1] at h
    rw [h]
    by_cases ht : 0 < (t : ℝ)
    · rw [rankWedgeTest, dite_eq_left ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (Real.exp_pos _).le]
      simp only [A, Matrix.of_apply, dite_eq_left ht]
    · have ht₀ : t = 0 := NNReal.coe_eq_zero.mp (le_antisymm (le_of_not_gt ht) t.coe_nonneg)
      simp [rankWedgeTest, A, ht₀]
  change (M t K).det = _ * A.det
  rw [hentry]
  exact rank_det_discount_eq A (fun i => (lam i).1) (fun i => (nu i).1) t

end FPPFluctuations.Landscape.Rank
