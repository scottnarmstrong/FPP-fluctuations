module

public import Comparator.Landscape.SolutionBasic
public import PathLaws.LastPassage.RescaledBrownianMelon
import FPPFluctuations.Frozen.Landscape.Roots.LatticeTendstoDovFieldLaw
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid
import FPPFluctuations.Landscape.Main.Lattice.Interp.Temporal
import KPZIdentification.Transport.FieldEquiv
import Mathlib.Probability.Independence.InfinitePi
import PathLaws.Brownian.Existence.OneSided
import PathLaws.Frozen.DL.Headline.DirectedLandscapeExistsUnique

/-!
# Planar first-passage percolation converges to the directed landscape, solution

The lattice vocabulary agrees with the sealed theorem's by unfolding. The bridge lemmas identify the
last passage values, the melon, the Airy line ensemble, the Airy sheet, the directed landscape
and the interpolated field with the library's.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPFluctuationsChallenge

/-! ### Last passage values and the melon -/

open PathLaws.DL PathLaws.Simplex in
/-- A path is the tuple of its jump times with the two endpoints added. -/
private theorem isPath_iff {m : ℕ} {xy : TimeInterval} {t : Fin (m + 2) → ℝ} :
    IsPath (m + 1) xy.val.1 xy.val.2 t ↔
      ∃ v : jumpSimplex m xy, t = withEndpoints m xy.val.1 xy.val.2 v.val := by
  constructor
  · rintro ⟨hm, h0, h1⟩
    refine ⟨⟨fun j => t j.castSucc.succ, ⟨fun j => ?_, fun j => ?_⟩, fun i j h => ?_⟩, ?_⟩
    · exact h0.symm.trans_le (hm (Fin.zero_le _))
    · exact (hm (Fin.le_last _)).trans_eq h1
    · exact hm (by simpa using h)
    · funext j
      refine Fin.cases h0 (fun j => ?_) j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [withEndpoints] using h1
      · simp [withEndpoints]
  · rintro ⟨v, rfl⟩
    have hmem (j : Fin m) := (⟨v.property.1.1 j, v.property.1.2 j⟩ : v.val j ∈ Icc _ _)
    refine ⟨fun i j => ?_, by simp [withEndpoints], by simp [withEndpoints, ← Fin.succ_last]⟩
    refine Fin.cases (fun _ => ?_) (fun i => ?_) i
    · refine Fin.cases le_rfl (fun j => ?_) j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [withEndpoints] using xy.property
      · simpa [withEndpoints] using (hmem j).1
    · refine Fin.cases (fun h => absurd h (by simp)) (fun j => ?_) j
      refine Fin.lastCases (fun _ => ?_) (fun j => ?_) j
      · refine Fin.lastCases le_rfl (fun i => ?_) i
        simpa [withEndpoints] using (hmem i).2
      · refine Fin.lastCases (fun h => ?_) (fun i h => ?_) i
        · exact absurd h (by simp [Fin.le_def])
        · simpa [withEndpoints] using v.property.2 (by simpa using h)

open PathLaws.DL PathLaws.Simplex in
/-- Before the final time, the row of a path read off its jump times is the library's level. -/
private theorem rowAt_eq {m : ℕ} {ℓ : ℤ} {xy : TimeInterval} (π : Path m ℓ xy)
    (v : jumpSimplex m xy) (h : HasJumpTimes π v) {s : ℝ} (hs : s ∈ Ioo xy.val.1 xy.val.2) :
    (rowAt (withEndpoints m xy.val.1 xy.val.2 v.val) s : ℤ) =
      π.val ⟨s, hs.1.le, hs.2.le⟩ - ℓ + m + 1 := by
  have hb := path_value_bounds π ⟨s, hs.1.le, hs.2.le⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = ℓ - π.val ⟨s, hs.1.le, hs.2.le⟩ :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hset : (Finset.univ.filter fun j : Fin (m + 1) =>
      s < withEndpoints m xy.val.1 xy.val.2 v.val j.succ) = Finset.Ici ⟨p, by omega⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, withEndpoints,
      Fin.cons_succ]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.snoc_last, hs.2, true_iff, Fin.le_def, Fin.val_last]
      omega
    · simp only [Fin.snoc_castSucc, Fin.le_def, Fin.val_castSucc]
      have h' := h j ⟨s, hs.1.le, hs.2.le⟩
      simp only [rowLevel, Fin.val_castSucc, Fin.val_succ] at h'
      constructor
      · intro hj
        have := h'.1 hj
        omega
      · intro hj
        by_contra hn
        have := h'.2 (not_lt.mp hn)
        push_cast at this
        omega
  rw [rowAt, hset, Fin.card_Ici]
  dsimp only
  omega

open PathLaws.DL PathLaws.Simplex in
private theorem pathLength_eq {m : ℕ} {xy : TimeInterval} (f : ℕ → ℝ → ℝ) (F : RowProfiles m)
    (hF : ∀ j s, F j s = f (j.rev : ℕ) s) (v : jumpSimplex m xy) :
    pathLength f (withEndpoints m xy.val.1 xy.val.2 v.val) = PathLaws.DL.pathLength F xy v := by
  simp only [pathLength, PathLaws.DL.pathLength, hF]

open PathLaws.DL PathLaws.Simplex in
/-- The last passage value over `k` disjoint paths is the library's. -/
private theorem lastPassage_eq_family {m k : ℕ} (ℓ : ℤ) (xy : TimeInterval) (f : ℕ → ℝ → ℝ)
    (F : RowProfiles m) (hF : ∀ j s, F j s = f (j.rev : ℕ) s)
    (h : DisjointFamilyAdmissible m ℓ fun _ : Fin k => xy) :
    lastPassage f (m + 1) k xy.val.1 xy.val.2 = disjointFamilyLastPassage F (fun _ => xy) h := by
  refine congrArg sSup (Set.ext fun r => ⟨?_, ?_⟩)
  · rintro ⟨t, ht, hd, rfl⟩
    choose v hv using fun i => isPath_iff.mp (ht i)
    obtain rfl : t = fun i => withEndpoints m xy.val.1 xy.val.2 (v i).val := funext hv
    choose π hπ using fun i => jump_tuple_has_path ℓ (v i)
    refine ⟨⟨v, ⟨π, fun i s hs _ => ?_⟩, hπ⟩, ?_⟩
    · have := hd s hs (show (⟨i, by omega⟩ : Fin k) < ⟨i + 1, by omega⟩ by simp [Fin.lt_def])
      have h1 := rowAt_eq _ _ (hπ ⟨i, by omega⟩) hs
      have h2 := rowAt_eq _ _ (hπ ⟨i + 1, by omega⟩) hs
      dsimp only at this
      omega
    · exact Finset.sum_congr rfl fun i _ => (pathLength_eq f F hF _).symm
  · rintro ⟨⟨v, π, hπ⟩, rfl⟩
    refine ⟨fun i => withEndpoints m xy.val.1 xy.val.2 (v i).val,
      fun i => isPath_iff.mpr ⟨v i, rfl⟩, fun s hs => ?_,
      Finset.sum_congr rfl fun i _ => (pathLength_eq f F hF _).symm⟩
    rcases k with _ | k
    · exact fun i => i.elim0
    · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      have := π.property i s hs hs
      have h1 := rowAt_eq _ _ (hπ i.castSucc) hs
      have h2 := rowAt_eq _ _ (hπ i.succ) hs
      change (π.val i.castSucc).val _ < (π.val i.succ).val _ at this
      dsimp only at h1 h2 ⊢
      omega

open PathLaws.DL PathLaws.Simplex in
/-- The last passage value over one path is the library's. -/
theorem lastPassage_one {m : ℕ} (xy : TimeInterval) (f : ℕ → ℝ → ℝ) (F : RowProfiles m)
    (hF : ∀ j s, F j s = f (j.rev : ℕ) s) :
    lastPassage f (m + 1) 1 xy.val.1 xy.val.2 = PathLaws.DL.lastPassage F xy := by
  refine congrArg sSup (Set.ext fun r => ⟨?_, ?_⟩)
  · rintro ⟨t, ht, -, rfl⟩
    obtain ⟨v, hv⟩ := isPath_iff.mp (ht 0)
    exact ⟨v, by rw [Fin.sum_univ_one, hv, pathLength_eq f F hF]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨fun _ => withEndpoints m xy.val.1 xy.val.2 v.val, fun _ => isPath_iff.mpr ⟨v, rfl⟩,
      fun s _ => Subsingleton.strictMono _, by rw [Fin.sum_univ_one, pathLength_eq f F hF]⟩

open PathLaws.DL in
/-- The path `t ↦ f t - f 0`. -/
def center (f : NonnegativePath) : NonnegativePath :=
  ⟨fun t => f t - f 0, f.continuous.sub continuous_const⟩

open PathLaws.DL in
/-- The variational melon is the library's triangular word of Pitman transforms. -/
theorem melon_eq (m i : ℕ) (hi : i < m + 1) (B : ℕ → NonnegativePath) (T : ℝ≥0) :
    melon (fun j t => B j t.toNNReal) (m + 1) i T =
      pitmanCanonicalAction (fun j : Fin (m + 1) => center (B j)) ⟨i, hi⟩ T := by
  have key (k : ℕ) (hk : k ≤ m + 1) :
      lastPassage (fun j t => B j t.toNNReal) (m + 1) k 0 T =
        ∑ i : Fin k, pitmanCanonicalAction (fun j : Fin (m + 1) => center (B j)) ⟨i, by omega⟩ T :=
    (lastPassage_eq_family 0 ⟨(0, (T : ℝ)), T.coe_nonneg⟩ _ _ (fun _ _ => rfl) _).trans
      (pitman_greene_endpoint_sum_centered m k hk 0 T fun j => B j)
  rw [melon, key _ (by omega), key _ (by omega), Fin.sum_univ_castSucc]
  simp

/-! ### The landscape and the lattice field -/

open PathLaws.DL PathLaws.BrownianBridgeGibbs in
/-- A finite ensemble extended by zero rows, as in the library's definition. -/
private def extend (m : ℕ) (f : Fin (m + 1) → C(ℝ, ℝ)) : LineEnsemble :=
  fun i => if h : i < m + 1 then f ⟨i, h⟩ else 0

private theorem measurable_extend (m : ℕ) : Measurable (extend m) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i < m + 1
  · simpa only [extend, h, dite_true] using measurable_pi_apply _
  · simpa only [extend, h, dite_false] using measurable_const

open PathLaws.DL PathLaws.BrownianBridgeGibbs in
/-- The library's rescaled melon of the first `n` paths of a sequence. -/
private noncomputable def melonArray : ℕ → (ℕ → NonnegativePath) → LineEnsemble
  | 0, _ => 0
  | m + 1, B => extend m fun i => rescaledBrownianMelonRow ⟨m + 1, m.succ_pos⟩
      (pitmanCanonicalAction (fun j : Fin (m + 1) => center (B j)) i)

open PathLaws.DL in
private theorem continuous_center : Continuous center := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact ContinuousEval.continuous_eval.sub
    ((ContinuousEvalConst.continuous_eval_const 0).comp continuous_fst)

open PathLaws.DL in
private theorem measurable_melonArray (n : ℕ) : Measurable (melonArray n) := by
  rcases n with _ | m
  · exact measurable_const
  · refine (measurable_extend m).comp (Continuous.measurable ?_)
    refine continuous_pi fun i => (continuous_rescaledBrownianMelonRow _).comp ?_
    exact (continuous_apply i).comp (continuous_pitmanCanonicalAction.comp
      (continuous_pi fun j => continuous_center.comp (continuous_apply _)))

open PathLaws.DL in
private theorem melonArray_apply (n : ℕ) (B : ℕ → NonnegativePath) (i : ℕ) (y : ℝ) :
    melonArray n B i y = rescaledMelon (fun j t => B j t.toNNReal) n i y := by
  rcases n with _ | m
  · simp [melonArray, rescaledMelon]
  · by_cases h : i < m + 1
    · simp only [melonArray, extend, rescaledMelon, h, dite_true, ite_true]
      rw [max_comm, ← Real.coe_toNNReal', melon_eq m i h]
      simp [rescaledBrownianMelonRow, rescaledMelonScale, rescaledMelonTime]
    · simp [melonArray, extend, rescaledMelon, h]

open PathLaws.DL in
/-- The rescaled melon of independent Brownian motions has the library's law. -/
private theorem map_melonArray (μ : ProbabilityMeasure (ℕ → C(ℝ≥0, ℝ)))
    (hB : ∀ i, IsBrownianReal (fun t B => B i t) μ.toMeasure)
    (hi : iIndepFun (fun i B => B i) μ.toMeasure) (m : ℕ) :
    μ.toMeasure.map (melonArray (m + 1)) =
      (rescaledBrownianMelonLaw (⟨m + 1, m.succ_pos⟩ : ℕ+)).toMeasure.map (extend m) := by
  have hlaw (i : ℕ) : HasLaw (fun B : ℕ → C(ℝ≥0, ℝ) => B i)
      (standardWienerPathLaw : Measure NonnegativePath) μ.toMeasure := by
    have hm : Measurable fun B : ℕ → C(ℝ≥0, ℝ) => B i := measurable_pi_apply i
    refine ⟨hm.aemeasurable, ?_⟩
    have h1 : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) (μ.toMeasure.map fun B => B i) := by
      refine ⟨⟨fun I => ?_⟩, Eventually.of_forall fun w => w.continuous⟩
      have hr : Measurable fun w : C(ℝ≥0, ℝ) => I.restrict (w ·) :=
        measurable_pi_iff.mpr fun t => (ContinuousEvalConst.continuous_eval_const t.1).measurable
      refine ⟨hr.aemeasurable, ?_⟩
      rw [Measure.map_map hr hm]
      exact ((hB i).hasLaw I).map_eq
    exact congrArg ProbabilityMeasure.toMeasure
      (PathLaws.existsUnique_isBrownianReal_eval.unique (y₁ := μ.map fun B => B i) h1
        standardWienerPathLaw_isBrownian)
  have hr := hasLaw_rescaledBrownianMelon μ.toMeasure ⟨m + 1, m.succ_pos⟩
    (fun i B => B i.val) (fun i => hlaw i) (hi.precomp Fin.val_injective)
  refine Eq.trans ?_ ((AEMeasurable.map_map_of_aemeasurable (measurable_extend m).aemeasurable
    hr.aemeasurable).symm.trans (congrArg (Measure.map (extend m)) hr.map_eq))
  refine Measure.map_congr ?_
  have h0 : ∀ᵐ B ∂μ.toMeasure, ∀ i : ℕ, B i 0 = 0 :=
    ae_all_iff.mpr fun i => (hB i).eval_zero_ae_eq_zero
  filter_upwards [h0] with B hB0
  have : (fun j : Fin (m + 1) => center (B j)) = fun j => B j.val := by
    funext j
    ext t
    simp [center, hB0]
  simp only [melonArray, this]
  rfl

open PathLaws.DL.Draft in
private theorem isAiryLineEnsembleLaw_iff (P : ProbabilityMeasure (ℕ → C(ℝ, ℝ))) :
    IsAiryLineEnsembleLaw P ↔ IsParabolicAiryLineEnsembleLaw P := by
  constructor
  · rintro ⟨μ, A, hB, hi, hA, h⟩
    obtain rfl : A = melonArray := by
      funext n B i
      ext y
      rw [hA, melonArray_apply]
    refine ⟨fun m => μ.map (melonArray (m + 1)),
      fun m => map_melonArray μ hB hi m, ?_⟩
    have ht := h.tendsto.comp (tendsto_add_atTop_nat 1)
    simp only [Measure.map_id] at ht
    exact ht
  · rintro ⟨Q, hQ, h⟩
    let W : Measure C(ℝ≥0, ℝ) := (PathLaws.DL.standardWienerPathLaw).toMeasure
    let μ : ProbabilityMeasure (ℕ → C(ℝ≥0, ℝ)) := ⟨Measure.infinitePi fun _ => W, inferInstance⟩
    have hB (i : ℕ) : IsBrownianReal (fun t B => B i t) μ.toMeasure :=
      ⟨⟨fun I => (PathLaws.DL.standardWienerPathLaw_isBrownian.hasLaw I).comp
        (measurePreserving_eval_infinitePi (fun _ => W) i).hasLaw⟩,
        Eventually.of_forall fun B => (B i).continuous⟩
    have hi : iIndepFun (fun i B => B i) μ.toMeasure :=
      iIndepFun_infinitePi (P := fun _ => W) (X := fun _ w => w) fun _ => measurable_id
    refine ⟨μ, melonArray, hB, hi, melonArray_apply, fun n =>
      (measurable_melonArray n).aemeasurable, aemeasurable_id, ?_⟩
    simp only [Measure.map_id]
    refine (tendsto_add_atTop_iff_nat 1).mp (h.congr fun m => Subtype.ext ?_)
    exact (hQ m).trans (map_melonArray μ hB hi m).symm

open PathLaws.DL in
private theorem eventually_difference_iff (L : ℕ → C(ℝ, ℝ)) (x y z d : ℝ) (hx : 0 < x) :
    (∀ᶠ k : ℕ in atTop, lastPassage (fun i => L i) k 1 (-√(k / (2 * x))) z -
        lastPassage (fun i => L i) k 1 (-√(k / (2 * x))) y = d) ↔
      ∀ᶠ j : ℕ in atTop, airySheetOffsetDifference x y z hx j L = d := by
  conv_lhs => rw [← map_add_atTop_eq_nat (airySheetLevelOffset x y z hx + 1), eventually_map]
  refine eventually_congr (Eventually.of_forall fun j => ?_)
  have hv := airySheetLevelOffset_valid x y z hx j
  have hrow : ∀ (j' : Fin (airySheetLevelOffset x y z hx + j + 1)) (s : ℝ),
      airySheetDescendingRows (airySheetLevelOffset x y z hx + j) L j' s =
        (fun i => ⇑(L i)) (j'.rev : ℕ) s := by
    intro j' s
    simp [airySheetDescendingRows, Fin.val_rev]
  have e (u : ℝ) (hu : -√(((airySheetLevelOffset x y z hx + j + 1 : ℕ) : ℝ) / (2 * x)) ≤ u) :=
    lastPassage_one ⟨(_, u), hu⟩ (fun i => ⇑(L i)) _ hrow
  rw [show j + (airySheetLevelOffset x y z hx + 1) = airySheetLevelOffset x y z hx + j + 1 by omega]
  exact iff_of_eq (congrArg (· = d) (congrArg₂ (· - ·) (e z hv.2) (e y hv.1)))

open PathLaws.DL PathLaws.DL.Draft in
private theorem isAirySheetLaw_iff (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) :
    IsAirySheetLaw σ ↔ IsAirySheet σ := by
  have hshift (t : ℝ) : IdentDistrib
      (fun S : C(ℝ × ℝ, ℝ) => S.comp ⟨fun p => (p.1 + t, p.2 + t), by fun_prop⟩) id
      σ.toMeasure σ.toMeasure ↔ σ.toMeasure.map (airySheet_diagonalShift t) = σ.toMeasure := by
    constructor
    · exact fun h => h.map_eq.trans Measure.map_id
    · exact fun h => ⟨(measurable_airySheet_diagonalShift t).aemeasurable, aemeasurable_id,
        h.trans Measure.map_id.symm⟩
  have hcast (w : (ℕ → C(ℝ, ℝ)) × C(ℝ × ℝ, ℝ)) : (∀ x y z : ℚ, 0 < x → ∀ᶠ k : ℕ in atTop,
      lastPassage (fun i => w.1 i) k 1 (-√(k / (2 * x))) z -
        lastPassage (fun i => w.1 i) k 1 (-√(k / (2 * x))) y = w.2 (x, z) - w.2 (x, y)) ↔
      ∀ p : {x : ℚ // 0 < x} × ℚ × ℚ, ∀ᶠ j : ℕ in atTop,
        airySheetOffsetDifference p.1 p.2.1 p.2.2 (by exact_mod_cast p.1.property) j w.1 =
          w.2 (p.1, p.2.2) - w.2 (p.1, p.2.1) :=
    ⟨fun h p => (eventually_difference_iff _ _ _ _ _ _).mp (h p.1 p.2.1 p.2.2 p.1.property),
      fun h x y z hx => (eventually_difference_iff _ _ _ _ _ (by exact_mod_cast hx)).mpr
        (h (⟨x, hx⟩, y, z))⟩
  simp only [IsAirySheetLaw, IsAirySheet, PathLaws.DL.IsAirySheetLaw, hshift, hcast,
    isAiryLineEnsembleLaw_iff]
  constructor
  · rintro ⟨h1, π, h2, h3, h4⟩
    exact ⟨_, h2, h1, π, rfl, h3, h4⟩
  · rintro ⟨P, h2, h1, π, rfl, h3, h4⟩
    exact ⟨h1, π, h2, h3, h4⟩

open PathLaws.DL PathLaws.DL.Draft KPZIdentification KPZIdentification.Transport in
/-- The Challenge's landscape law is the library's, read on `ℝ⁴_↑`. -/
private theorem isDirectedLandscapeLaw_iff
    (Λ : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) :
    IsDirectedLandscapeLaw (dovFieldLaw Λ) ↔ PathLaws.DL.Draft.IsDirectedLandscapeLaw Λ := by
  have hd : Measurable dovToField := dovToField.continuous.measurable
  have hslab (s t : ℝ) (h : s < t) : Continuous (slab s t h) := ContinuousMap.continuous_precomp _
  have hsheet (r : ℝ) : Continuous (scaledSheet r) :=
    (ContinuousMap.continuous_precomp _).const_smul r
  have hcomp (s t : ℝ) (h : s < t) :
      slab s t h ∘ dovToField = continuumLandscapeSlab s t h := rfl
  have hscale (s r : ℝ) (hr : 0 < r) (h : 0 < s + r ^ 3 - s) :
      continuumLandscapeScaleSheet (s + r ^ 3 - s) h = scaledSheet r := by
    funext S
    ext p
    have e1 : (r ^ 3) ^ ((1 : ℝ) / 3) = r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
    have e2 : (r ^ 3) ^ (-(2 : ℝ) / 3) = (r ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
      norm_num
    change (s + r ^ 3 - s) ^ ((1 : ℝ) / 3) * S (p.1 * (s + r ^ 3 - s) ^ (-(2 : ℝ) / 3),
      p.2 * (s + r ^ 3 - s) ^ (-(2 : ℝ) / 3)) = r * S (p.1 / r ^ 2, p.2 / r ^ 2)
    rw [add_sub_cancel_left, e1, e2, div_eq_mul_inv, div_eq_mul_inv]
  have hmarg (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) : (∀ (s r : ℝ) (hr : 0 < r),
      IdentDistrib (slab s (s + r ^ 3) (lt_add_of_pos_right s (pow_pos hr 3))) (scaledSheet r)
        (dovFieldLaw Λ).toMeasure σ.toMeasure) ↔ ∀ (t s : ℝ) (hts : t < s),
      Λ.toMeasure.map (continuumLandscapeSlab t s hts) =
        σ.toMeasure.map (continuumLandscapeScaleSheet (s - t) (sub_pos.mpr hts)) := by
    have hmap (s t : ℝ) (h : s < t) : (dovFieldLaw Λ).toMeasure.map (slab s t h) =
        Λ.toMeasure.map (continuumLandscapeSlab s t h) :=
      Measure.map_map (hslab s t h).measurable hd
    constructor
    · intro h t s hts
      obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ s = t + r ^ 3 := by
        have h0 := sub_pos.mpr hts
        refine ⟨(s - t) ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos h0 _, ?_⟩
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
        norm_num
      rw [hscale t r hr, ← (h t r hr).map_eq, hmap]
    · intro h s r hr
      refine ⟨(hslab _ _ _).measurable.aemeasurable, (hsheet r).measurable.aemeasurable, ?_⟩
      rw [hmap, h, hscale s r hr]
  have hindep (m : ℕ) (s t : Fin m → ℝ) (h : ∀ i, s i < t i) :
      iIndepFun (fun i => slab (s i) (t i) (h i)) (dovFieldLaw Λ).toMeasure ↔
        iIndepFun (fun i G => continuumLandscapeSlab (s i) (t i) (h i) G) Λ.toMeasure := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hslab _ _ _).measurable.aemeasurable,
      iIndepFun_iff_map_fun_eq_pi_map (f := fun i G => continuumLandscapeSlab (s i) (t i) (h i) G)
        fun i => ((hslab _ _ (h i)).measurable.comp hd).aemeasurable]
    have e1 : (dovFieldLaw Λ).toMeasure.map (fun G i => slab (s i) (t i) (h i) G) =
        Λ.toMeasure.map fun G i => continuumLandscapeSlab (s i) (t i) (h i) G :=
      Measure.map_map (measurable_pi_iff.mpr fun i => (hslab _ _ (h i)).measurable) hd
    have e2 (i : Fin m) : (dovFieldLaw Λ).toMeasure.map (slab (s i) (t i) (h i)) =
        Λ.toMeasure.map (continuumLandscapeSlab (s i) (t i) (h i)) :=
      Measure.map_map (hslab _ _ _).measurable hd
    rw [e1]
    simp only [e2]
  have hdisj (m : ℕ) (s t : Fin m → ℝ) (h : ∀ i, s i < t i) :
      Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) ↔
        ∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i := by
    refine forall₃_congr fun i j _ => ?_
    beta_reduce
    rw [Ioo_disjoint_Ioo, min_le_iff, le_max_iff, le_max_iff]
    have := h i
    have := h j
    grind
  rw [IsDirectedLandscapeLaw, PathLaws.DL.Draft.IsDirectedLandscapeLaw]
  simp only [IsContinuumLandscapeLaw, isAirySheetLaw_iff, hmarg, hindep,
    ae_dovFieldLaw_iff, ← exists_and_right, and_assoc]
  refine exists_congr fun σ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr (forall₄_congr fun m s t h => imp_congr_left (hdisj m s t h)) ?_
  refine eventually_congr (Eventually.of_forall fun G => ?_)
  refine forall₅_congr fun x y s u t => forall₂_congr fun hsu hut => ?_
  constructor
  · rintro ⟨⟨z, hz⟩, hb⟩
    exact ⟨fun z => hb ⟨z, rfl⟩, z, hz⟩
  · rintro ⟨hb, z, hz⟩
    exact ⟨⟨z, hz⟩, by rintro _ ⟨z, rfl⟩; exact hb z⟩

open FPPFluctuations.Landscape FPPFluctuations.Landscape.Lattice in
/-- Linear interpolation is the sum with tent weights over the two neighbouring integers. -/
private theorem interp_eq_sum (φ : ℤ → ℝ) (r : ℝ) :
    interp φ r = ∑ j ∈ km4GridCell r, linearGridWeight j r * φ j := by
  have h0 := Int.fract_nonneg r
  have h1 := Int.fract_lt_one r
  have hr := Int.floor_add_fract r
  have e0 : linearGridWeight ⌊r⌋ r = 1 - Int.fract r := by
    rw [linearGridWeight, show r - ⌊r⌋ = Int.fract r from rfl, abs_of_nonneg h0]
    exact max_eq_right (by linarith)
  have e1 : linearGridWeight (⌊r⌋ + 1) r = Int.fract r := by
    rw [linearGridWeight, show r - ((⌊r⌋ + 1 : ℤ) : ℝ) = Int.fract r - 1 by
      push_cast; linarith, abs_of_nonpos (by linarith)]
    rw [max_eq_right (by linarith)]
    ring
  rw [km4GridCell, Finset.sum_insert (by simp), Finset.sum_singleton, e0, e1, interp]

open FPPFluctuations.Landscape FPPFluctuations.Landscape.Lattice in
private theorem gridMix_eq_interp {Ω : Type*} (f : ℤ → Ω → ℝ) (r : ℝ) (w : Ω) :
    km4GridMix f r w = interp (fun j => f j w) r := by
  simp [interp_eq_sum, km4GridMix]

/-- Interpolations in two independent variables commute. -/
private theorem interp_comm (φ : ℤ → ℤ → ℝ) (r r' : ℝ) :
    interp (fun i => interp (φ i) r') r = interp (fun j => interp (fun i => φ i j) r) r' := by
  simp only [interp]
  ring

open FPPFluctuations.Landscape FPPFluctuations.Landscape.Lattice in
/-- The nested interpolation is the library's interpolated field. -/
private theorem latticeField_eq (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (ω : CurvatureVariance.Config 1) (x s y t : ℝ) (h : s < t) :
    latticeField n g θ U ω ⟨(x, s, y, t), h⟩ =
      rescaledField g.1 θ U.transverse U.height n ω x s y t := by
  have e := congrFun (km4_interp_field_eq n g θ U ⟨(x, s, y, t), h⟩) ω
  simp only [km4EndpointMix, gridMix_eq_interp] at e
  refine e.trans (congrArg (interp · _) (funext fun i => ?_))
  rw [interp_comm]
  simp only [add_comm _ ((θ : ℝ) * _)]
  rfl

open PathLaws.DL.Draft KPZIdentification KPZIdentification.Transport in
/-- Every law on `C(ℝ⁴_↑, ℝ)` is a law on the library's path space read on `ℝ⁴_↑`. -/
private theorem exists_dovFieldLaw (𝓛 : ProbabilityMeasure C(Domain, ℝ)) :
    ∃ Λ : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ), dovFieldLaw Λ = 𝓛 := by
  refine ⟨𝓛.map fieldToDOV, Subtype.ext ?_⟩
  exact (Measure.map_map dovToField.continuous.measurable measurable_fieldToDOV).trans
    Measure.map_id

/-- **Theorem A** (`th:lattice`, landscape.tex l.104-131): KPZ universality for planar first-passage
percolation. The weights are independent with law `F` on `[0, ∞)`, which has a finite exponential
moment, and whose atom at its minimum is below `1/2` if the minimum is `0` and below the oriented
critical probability otherwise; `g` is the time constant, and `g(θ) = g(1, θ)`. Then:
the directed landscape exists and is unique in law; `g(θ)` is `C²` with `g'' > 0` on `[-1, 1]`;
and there are positive continuous units `a`, `b` on `[-1, 1]` with `b = g'' a² / 2` such that, for
every deterministic sequence of slopes `θ n` in `[-1, 1]`, the rescaled fields (the random
continuous functions `K n` with the values `rescaledField`) converge in law to the directed
landscape in `C(ℝ⁴_↑, ℝ)` with the topology of uniform convergence on compact sets.

The units depend on `F` only: `F` determines `P` and `g`, and `a`, `b` are chosen before the slopes.
The paper gives them by `eq:units`, through the diffusivity `σ` of `eq:sigma`. This statement does
not include that formula, but it determines the units on `[-1, 1]`. At `x = y = 0` the field does
not involve `a` and is proportional to `1 / b`, and the limit there is not almost surely `0`, so
convergence for a constant sequence of slopes determines `b`. Then `b = g'' a² / 2` determines
`a`. -/
theorem rescaledField_tendsto_directedLandscape_of_useful (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (huse₀ : minWeight F = 0 → F {0} < 1 / 2)
    (huse : 0 < minWeight F → F {minWeight F} < ENNReal.ofReal orientedCriticalProb)
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (g : PtNorm 1) (hg : IsTimeConstant P g) :
    (∃! 𝓛 : ProbabilityMeasure C(Domain, ℝ), IsDirectedLandscapeLaw 𝓛) ∧
    ContDiff ℝ 2 (slopeCost g) ∧
    (∀ θ ∈ Icc (-1 : ℝ) 1, 0 < iteratedDeriv 2 (slopeCost g) θ) ∧
    ∃ a b : ℝ → ℝ, ContinuousOn a (Icc (-1) 1) ∧ ContinuousOn b (Icc (-1) 1) ∧
      (∀ θ ∈ Icc (-1 : ℝ) 1, 0 < a θ ∧ 0 < b θ ∧
        b θ = iteratedDeriv 2 (slopeCost g) θ * a θ ^ 2 / 2) ∧
      ∀ θ : ℕ+ → ℝ, (∀ n, θ n ∈ Icc (-1 : ℝ) 1) →
        ∃ K : ℕ+ → Config 1 → C(Domain, ℝ),
          (∀ n ω x s y t (h : s < t), K n ω ⟨(x, s, y, t), h⟩ =
            rescaledField g (θ n) (a (θ n)) (b (θ n)) n ω x s y t) ∧
          ∀ 𝓛 : ProbabilityMeasure C(Domain, ℝ), IsDirectedLandscapeLaw 𝓛 →
            TendstoInDistribution K atTop id (fun _ => P) 𝓛.toMeasure := by
  obtain ⟨Λ, hΛ, hΛu⟩ := PathLaws.DL.Draft.directedLandscape_exists_unique
  have huniq (𝓛 : ProbabilityMeasure C(Domain, ℝ)) (h : IsDirectedLandscapeLaw 𝓛) :
      𝓛 = KPZIdentification.dovFieldLaw Λ := by
    obtain ⟨Λ', rfl⟩ := exists_dovFieldLaw 𝓛
    rw [hΛu Λ' ((isDirectedLandscapeLaw_iff Λ').mp h)]
  obtain ⟨hg₂, ζ, σ, hσ, hpos, ha, hb, hlim⟩ :=
    @FPPFluctuations.Landscape.lattice_tendsto_dovFieldLaw F inferInstance hexp huse₀ huse P
      ‹IsProbabilityMeasure P› hP g hg Λ hΛ
  let U := fun θ : Icc (-1 : ℝ) 1 =>
    FPPFluctuations.Landscape.latticeUnits ⟨g, hg₂⟩ σ θ (hσ.2.1 θ) (hpos θ)
  let p : ℝ → Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num)
  have hp (θ : ℝ) (h : θ ∈ Icc (-1 : ℝ) 1) : p θ = ⟨θ, h⟩ := projIcc_of_mem _ h
  refine ⟨⟨_, (isDirectedLandscapeLaw_iff Λ).mpr hΛ, huniq⟩, hg₂, fun θ h => hpos ⟨θ, h⟩,
    fun θ => (U (p θ)).transverse, fun θ => (U (p θ)).height,
    (ha.comp continuous_projIcc).continuousOn, (hb.comp continuous_projIcc).continuousOn,
    fun θ h => ⟨(U (p θ)).transverse_pos, (U (p θ)).height_pos, ?_⟩, fun θ hθ => ?_⟩
  · beta_reduce
    rw [hp θ h]
    rfl
  · let θ' : ℕ+ → Icc (-1 : ℝ) 1 := fun n => ⟨θ n, hθ n⟩
    refine ⟨fun n => FPPFluctuations.Landscape.latticeField n ⟨g, hg₂⟩ (θ' n) (U (θ' n)),
      fun n ω x s y t h => ?_, fun 𝓛 h𝓛 => ?_⟩
    · beta_reduce
      rw [hp (θ n) (hθ n)]
      exact latticeField_eq n ⟨g, hg₂⟩ (θ' n) (U (θ' n)) ω x s y t h
    · rw [huniq 𝓛 h𝓛]
      refine ⟨fun n => (FPPFluctuations.Landscape.Lattice.km4_compose_measurable_field
        n ⟨g, hg₂⟩ (θ' n) (U (θ' n))).aemeasurable, aemeasurable_id, ?_⟩
      simp only [Measure.map_id]
      exact hlim θ'

end FPPFluctuationsChallenge
