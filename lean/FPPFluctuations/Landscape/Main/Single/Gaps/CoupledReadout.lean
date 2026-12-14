module

public import FPPFluctuations.Landscape.Main.Single.Gaps.MomentBounds
import FPPFluctuations.Landscape.Main.Single.Groups.Approximation

/-! Reconstruction and perturbation of cumulant entries on the grouped coupling. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

abbrev SingleGapReadoutSite (f : FiniteWedge) := Bool ⊕ f.sites

private noncomputable def gapSite {f : FiniteWedge} (A : SingleGapReadout) (k : SingleGapReadoutSite f) : ℝ :=
  match A with
  | .height x => x
  | .increment x y => if k = Sum.inl true then y else x
  | .central => k.elim (fun _ => 0) Subtype.val

private theorem gapSite_mem {f : FiniteWedge} {l r : ℝ} {A : SingleGapReadout}
    (h : A.inWindow f l r) (k : SingleGapReadoutSite f) : gapSite A k ∈ Icc l r := by
  cases A with
  | height => exact h
  | increment =>
    simp only [gapSite]
    split
    · exact h.2
    · exact h.1
  | central => cases k with
    | inl => exact h.1
    | inr x => exact h.2 x

private noncomputable def gapRead {f : FiniteWedge} (A : SingleGapReadout) (d B : SingleGapReadoutSite f → ℝ) : ℝ :=
  match A with
  | .height _ => d (Sum.inl false)
  | .increment _ _ => B (Sum.inl false) - B (Sum.inl true) - (d (Sum.inl false) - d (Sum.inl true))
  | .central => f.sites.attach.sup' (Finset.attach_nonempty_iff.mpr f.nonempty) (fun x =>
      f.height x - (B (Sum.inr x) - B (Sum.inl false) - (d (Sum.inr x) - d (Sum.inl false))))

private theorem gapRead_measurable {Ω : Type*} [MeasurableSpace Ω] {f : FiniteWedge}
    (A : SingleGapReadout) {d B : Ω → SingleGapReadoutSite f → ℝ}
    (hd : ∀ k, Measurable (fun w => d w k)) (hB : ∀ k, Measurable (fun w => B w k)) :
    Measurable (fun w => gapRead A (d w) (B w)) := by
  cases A with
  | height => exact hd _
  | increment => exact ((hB _).sub (hB _)).sub ((hd _).sub (hd _))
  | central =>
    let F (x : f.sites) (w : Ω) := f.height x -
      (B w (Sum.inr x) - B w (Sum.inl false) - (d w (Sum.inr x) - d w (Sum.inl false)))
    have hf (x : f.sites) : Measurable (F x) :=
      measurable_const.sub (((hB _).sub (hB _)).sub ((hd _).sub (hd _)))
    have hs := Finset.measurable_sup' (Finset.attach_nonempty_iff.mpr f.nonempty) (fun x _ => hf x)
    convert hs using 1
    funext w
    exact (Finset.sup'_apply (C := fun _ : Ω => ℝ) _ F w).symm

private theorem gapRead_exact {f : FiniteWedge} {l r : ℝ} (hlr : l ≤ r)
    (A : SingleGapReadout) (hA : A.inWindow f l r) (Y B : C(ℝ, ℝ)) (D : ℝ → ℝ)
    (hY : ∀ x : ℝ, Y x = B x - B 0 - (D x - D 0)) :
    gapRead A (fun k : SingleGapReadoutSite f => D (gapSite A k))
      (fun k => singleWindowIncrements l r hlr B (gapSite A k)) = A.eval f Y D := by
  have hw (k : SingleGapReadoutSite f) :
      singleWindowIncrements l r hlr B (gapSite A k) = B (gapSite A k) - B l := by
    have hk := gapSite_mem hA k
    change B (max l (min (gapSite A k) r)) - B l = _
    rw [min_eq_left hk.2, max_eq_right hk.1]
  simp_rw [hw]
  cases A with
  | height => rfl
  | increment x y =>
    change B x - B l - (B y - B l) - (D x - D y) = Y x - Y y
    rw [hY x, hY y]
    ring
  | central =>
    simp only [gapRead, SingleGapReadout.eval, centeredWedgeMaximum]
    congr 1
    funext x
    change f.height x - (B x - B l - (B 0 - B l) - (D x - D 0)) = f.height x - Y x
    rw [hY]
    ring

private theorem gapRead_error {f : FiniteWedge} (A : SingleGapReadout)
    (d h B : SingleGapReadoutSite f → ℝ) :
    |gapRead A d B - gapRead A h B| ≤ 2 * ∑ k, |d k - h k| := by
  classical
  let S := ∑ k, |d k - h k|
  have hS (k : SingleGapReadoutSite f) : |d k - h k| ≤ S :=
    Finset.single_le_sum (f := fun k => |d k - h k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have hp (j k : SingleGapReadoutSite f) : |(d j - h j) - (d k - h k)| ≤ 2 * S :=
    (abs_sub _ _).trans (by linarith only [hS j, hS k])
  cases A with
  | height =>
    change |d (Sum.inl false) - h (Sum.inl false)| ≤ 2 * S
    linarith only [hS (Sum.inl false), abs_nonneg (d (Sum.inl false) - h (Sum.inl false))]
  | increment =>
    change |(B (Sum.inl false) - B (Sum.inl true) - (d (Sum.inl false) - d (Sum.inl true))) -
      (B (Sum.inl false) - B (Sum.inl true) - (h (Sum.inl false) - h (Sum.inl true)))| ≤ 2 * S
    convert hp (Sum.inl true) (Sum.inl false) using 2
    ring
  | central =>
    let T (u : SingleGapReadoutSite f → ℝ) (x : f.sites) := f.height x -
      (B (Sum.inr x) - B (Sum.inl false) - (u (Sum.inr x) - u (Sum.inl false)))
    have hT (x : f.sites) : |T d x - T h x| ≤ 2 * S := by
      convert hp (Sum.inr x) (Sum.inl false) using 2
      dsimp only [T]
      ring
    let hs : f.sites.attach.Nonempty := Finset.attach_nonempty_iff.mpr f.nonempty
    change |f.sites.attach.sup' hs (T d) - f.sites.attach.sup' hs (T h)| ≤ 2 * S
    apply abs_le.mpr
    obtain ⟨x, hx, hxd⟩ := Finset.exists_mem_eq_sup' hs (T d)
    obtain ⟨y, hy, hyh⟩ := Finset.exists_mem_eq_sup' hs (T h)
    exact ⟨by linarith only [hyh, Finset.le_sup' (T d) hy, (abs_le.mp (hT y)).1],
      by linarith only [hxd, Finset.le_sup' (T h) hx, (abs_le.mp (hT x)).2]⟩

abbrev SingleGapLabels (f : FiniteWedge) (n : ℕ) := Fin (Fintype.card (Fin n × SingleGapReadoutSite f) + 1)

private noncomputable def gapLabelEquiv (f : FiniteWedge) (n : ℕ) :
    Option (Fin n × SingleGapReadoutSite f) ≃ SingleGapLabels f n :=
  Fintype.equivOfCardEq (by simp)

private noncomputable def gapLabels {f : FiniteWedge} {n : ℕ} (I : Finset (Fin n)) (l : ℝ)
    (A : Fin n → SingleGapReadout) (j : SingleGapLabels f n) : ℝ :=
  match (gapLabelEquiv f n).symm j with
  | none => l
  | some (i, k) => if i ∈ I then gapSite (A i) k else l

private theorem gapLabels_mem {f : FiniteWedge} {n : ℕ} (I : Finset (Fin n)) {l r : ℝ}
    (hlr : l ≤ r) (A : Fin n → SingleGapReadout) (hA : ∀ i ∈ I, (A i).inWindow f l r)
    (j : SingleGapLabels f n) : gapLabels I l A j ∈ Icc l r := by
  unfold gapLabels
  split
  · exact ⟨le_rfl, hlr⟩
  · split
    · exact gapSite_mem (hA _ ‹_›) _
    · exact ⟨le_rfl, hlr⟩

private theorem gapLabels_site {f : FiniteWedge} {n : ℕ} (I : Finset (Fin n)) (l : ℝ)
    (A : Fin n → SingleGapReadout) (i : I) (k : SingleGapReadoutSite f) :
    gapLabels I l A (gapLabelEquiv f n (some (i.val, k))) = gapSite (A i) k := by
  simp [gapLabels, i.property]

private noncomputable def gapGroupRead {f : FiniteWedge} {n : ℕ} (I : Finset (Fin n))
    (A : Fin n → SingleGapReadout) (p : (SingleGapLabels f n → ℝ) × C(ℝ, ℝ)) (i : I) : ℝ :=
  gapRead (A i) (fun k => p.1 (gapLabelEquiv f n (some (i.val, k))))
    (fun k : SingleGapReadoutSite f => p.2 (gapSite (A i) k))

private theorem gapGroupRead_measurable {f : FiniteWedge} {n : ℕ} (I : Finset (Fin n))
    (A : Fin n → SingleGapReadout) : Measurable (gapGroupRead (f := f) I A) := by
  apply measurable_pi_iff.mpr
  intro i
  exact gapRead_measurable _ (fun k => (measurable_pi_apply (gapLabelEquiv f n (some (i.val, k)))).comp
    measurable_fst) (fun k => (ContinuousMap.measurable_eval (gapSite (A i) k)).comp measurable_snd)

private theorem gap_eLpNorm_read_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : FiniteWedge} {n : ℕ} (hn : 0 < n) (A : SingleGapReadout)
    (d h B : Ω → SingleGapReadoutSite f → ℝ)
    (hd : ∀ k, Measurable (fun w => d w k)) (hh : ∀ k, Measurable (fun w => h w k))
    (hB : ∀ k, Measurable (fun w => B w k)) (δ : ℝ≥0∞)
    (hδ : ∀ k, eLpNorm (fun w => d w k - h w k) (n : ℝ≥0∞) P ≤ δ) :
    eLpNorm (fun w => gapRead A (d w) (B w) - gapRead A (h w) (B w)) (n : ℝ≥0∞) P ≤
      2 * Fintype.card (SingleGapReadoutSite f) * δ := by
  let E (k : SingleGapReadoutSite f) (w : Ω) := |d w k - h w k|
  have hn' : 1 ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
  calc
    _ ≤ eLpNorm (fun w => 2 * ∑ k, E k w) (n : ℝ≥0∞) P := by
      apply eLpNorm_mono_real
        ((gapRead_measurable A hd hB).sub (gapRead_measurable A hh hB)).aestronglyMeasurable
      exact fun w => by rw [Real.norm_eq_abs]; exact gapRead_error A _ _ _
    _ = 2 * eLpNorm (∑ k, E k) (n : ℝ≥0∞) P := by
      simp only [← Finset.sum_apply]
      change eLpNorm ((2 : ℝ) • ∑ k, E k) _ P = _
      rw [eLpNorm_const_smul]
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      refine (eLpNorm_sum_le hn').trans ?_
      calc
        _ ≤ ∑ _k : SingleGapReadoutSite f, δ := Finset.sum_le_sum fun k _ => by
          have hnorm (w : Ω) : ‖E k w‖ = ‖d w k - h w k‖ := by
            simp only [E, Real.norm_eq_abs, abs_abs]
          have hem : AEStronglyMeasurable (E k) P :=
            (continuous_abs.measurable.comp ((hd k).sub (hh k))).aestronglyMeasurable
          rw [eLpNorm_congr_norm_ae hem ((hd k).sub (hh k)).aestronglyMeasurable
            (Eventually.of_forall hnorm)]
          exact hδ k
        _ = _ := by simp [nsmul_eq_mul]

/-- The two surviving windows retain the original Brownian increments on the coupling.
Only the height changes in the corresponding finite readouts are approximated. -/
theorem single_gap_coupled_readouts (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (f : FiniteWedge) {n : ℕ} (hn : 0 < n)
    (Y : BrownianField → C(ℝ, ℝ))
    (hback : ∀ᵐ w ∂singleProductLaw μ W, ∀ x : ℝ,
      Y w x = w.2 x - w.2 0 - (singleGapHeight t ht w x - singleGapHeight t ht w 0))
    (η A : ℝ) (hη : 0 < η) (hA : 0 < A) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ ∀ R ≥ R₀,
      ∀ (l₁ r₁ l₂ r₂ : ℝ), l₁ ≤ r₁ → l₂ ≤ r₂ → η * R ≤ l₂ - r₁ →
      ∀ (I : Finset (Fin n)) (X : Fin n → SingleGapReadout),
        (∀ i ∈ I, (X i).inWindow f l₁ r₁) → (∀ i ∉ I, (X i).inWindow f l₂ r₂) →
        ∃ (Q : ProbabilityMeasure (BrownianField × ((SingleGapLabels f n → ℝ) × (SingleGapLabels f n → ℝ))))
          (Z : Fin n → BrownianField × ((SingleGapLabels f n → ℝ) × (SingleGapLabels f n → ℝ)) → ℝ),
          let P := (Q : Measure _)
          P.map Prod.fst = singleProductLaw μ W ∧
          (∀ i, Measurable (Z i)) ∧
          IndepFun (fun w (i : I) => Z i w) (fun w (i : (Iᶜ : Finset (Fin n))) => Z i w) P ∧
          ∀ i, eLpNorm (fun w => Z i w - (X i).eval f (Y w.1) (singleGapHeight t ht w.1))
            (n : ℝ≥0∞) P ≤ ENNReal.ofReal (C * R ^ (-A)) := by
  classical
  let N := Fintype.card (Fin n × SingleGapReadoutSite f)
  obtain ⟨C, R₀, hC, hR₀, h⟩ := exists_independent_heightChange_approx μ hμ W hW t ht
    N N η n A hη (by exact_mod_cast hn) hA
  refine ⟨(2 * Fintype.card (SingleGapReadoutSite f)) * C, R₀, by positivity, hR₀, ?_⟩
  intro R hR l₁ r₁ l₂ r₂ hl hr hgap I X hx hy
  let x := gapLabels (f := f) I l₁ X
  let y := gapLabels (f := f) Iᶜ l₂ X
  have hxl := gapLabels_mem I hl X hx
  have hyr := gapLabels_mem Iᶜ hr X (fun i hi => hy i (Finset.mem_compl.mp hi))
  obtain ⟨Q, hmap, hind, he₁, he₂⟩ := h R hR l₁ r₁ l₂ r₂ x y hxl hyr hgap
  let Ω := BrownianField × ((SingleGapLabels f n → ℝ) × (SingleGapLabels f n → ℝ))
  let P := (Q : Measure Ω)
  let L (w : BrownianField × ((SingleGapLabels f n → ℝ) × (SingleGapLabels f n → ℝ))) := (w.2.1, singleWindowIncrements l₁ r₁ hl w.1.2)
  let U (w : BrownianField × ((SingleGapLabels f n → ℝ) × (SingleGapLabels f n → ℝ))) := (w.2.2, singleWindowIncrements l₂ r₂ hr w.1.2)
  let Z (i : Fin n) (w : Ω) :=
    if hi : i ∈ I then gapGroupRead I X (L w) ⟨i, hi⟩
    else gapGroupRead Iᶜ X (U w) ⟨i, Finset.mem_compl.mpr hi⟩
  have hZ₁ (i : I) (w : Ω) : Z i w = gapGroupRead I X (L w) i := by
    simp [Z, i.property]
  have hZ₂ (i : (Iᶜ : Finset (Fin n))) (w : Ω) :
      Z i w = gapGroupRead Iᶜ X (U w) i := by simp [Z, Finset.mem_compl.mp i.property]
  have hL : Measurable L := measurable_fst.comp measurable_snd |>.prodMk
    ((measurable_singleWindowIncrements _ _ _).comp (measurable_snd.comp measurable_fst))
  have hU : Measurable U := measurable_snd.comp measurable_snd |>.prodMk
    ((measurable_singleWindowIncrements _ _ _).comp (measurable_snd.comp measurable_fst))
  refine ⟨Q, Z, hmap, fun i => ?_, ?_, fun i => ?_⟩
  · by_cases hi : i ∈ I
    · rw [show Z i = (fun g : I → ℝ => g ⟨i, hi⟩) ∘ gapGroupRead I X ∘ L from
        funext (hZ₁ ⟨i, hi⟩)]
      exact (measurable_pi_apply _).comp ((gapGroupRead_measurable (f := f) I X).comp hL)
    · let j : (Iᶜ : Finset (Fin n)) := ⟨i, Finset.mem_compl.mpr hi⟩
      rw [show Z i = (fun g : (Iᶜ : Finset (Fin n)) → ℝ => g j) ∘ gapGroupRead Iᶜ X ∘ U from
        funext (hZ₂ j)]
      exact (measurable_pi_apply _).comp ((gapGroupRead_measurable (f := f) Iᶜ X).comp hU)
  · simpa only [hZ₁, hZ₂, Function.comp_def] using
      hind.comp (gapGroupRead_measurable (f := f) I X) (gapGroupRead_measurable (f := f) Iᶜ X)
  · have hP : MeasurePreserving (Prod.fst : Ω → BrownianField) P
        (singleProductLaw μ W) := ⟨measurable_fst, hmap⟩
    have hback' := hP.quasiMeasurePreserving.ae hback
    have he (J : Finset (Fin n)) (l r : ℝ) (hlr : l ≤ r) (i : J)
        (hXi : (X i).inWindow f l r) (D : Ω → SingleGapLabels f n → ℝ)
        (hD : Measurable D)
        (hE : ∀ j, eLpNorm
          (fun w => D w j - singleGapHeight t ht w.1 (gapLabels (f := f) J l X j))
            (ENNReal.ofReal n) P ≤ ENNReal.ofReal (C * R ^ (-A))) :
        eLpNorm (fun w => gapGroupRead J X (D w, singleWindowIncrements l r hlr w.1.2) i -
          (X i).eval f (Y w.1) (singleGapHeight t ht w.1)) (n : ℝ≥0∞) P ≤
            2 * Fintype.card (SingleGapReadoutSite f) * ENNReal.ofReal (C * R ^ (-A)) := by
      let d (w : Ω) (k : SingleGapReadoutSite f) := D w (gapLabelEquiv f n (some (i.val, k)))
      let G (w : Ω) (k : SingleGapReadoutSite f) := singleGapHeight t ht w.1 (gapSite (X i) k)
      let B (w : Ω) (k : SingleGapReadoutSite f) :=
        singleWindowIncrements l r hlr w.1.2 (gapSite (X i) k)
      have hd (k) : Measurable (fun w => d w k) := (measurable_pi_apply _).comp hD
      have hG (k) : Measurable (fun w => G w k) :=
        (measurable_singleGapHeight t ht _).comp measurable_fst
      have hB (k) : Measurable (fun w => B w k) := (ContinuousMap.measurable_eval _).comp
        ((measurable_singleWindowIncrements _ _ _).comp (measurable_snd.comp measurable_fst))
      have heq : (fun w : Ω => (X i).eval f (Y w.1) (singleGapHeight t ht w.1))
          =ᵐ[P] fun w => gapRead (X i) (G w) (B w) := by
        filter_upwards [hback'] with w hw
        exact (gapRead_exact hlr (X i) hXi (Y w.1) w.1.2 _ hw).symm
      rw [eLpNorm_congr_ae (heq.mono fun w hw => congrArg (_ - ·) hw)]
      refine gap_eLpNorm_read_error hn (X i) d G B hd hG hB _ fun k => ?_
      simpa only [d, G, gapLabels_site, ENNReal.ofReal_natCast] using
        hE (gapLabelEquiv f n (some (i.val, k)))
    have hb : 2 * Fintype.card (SingleGapReadoutSite f) * ENNReal.ofReal (C * R ^ (-A)) =
        ENNReal.ofReal ((2 * Fintype.card (SingleGapReadoutSite f) * C) * R ^ (-A)) := by
      rw [mul_assoc, ENNReal.ofReal_mul hC.le,
        ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * Fintype.card (SingleGapReadoutSite f) * C : ℝ)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * Fintype.card (SingleGapReadoutSite f) : ℝ)),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [ENNReal.ofReal_natCast, mul_assoc]
      norm_num
    rw [← hb]
    by_cases hi : i ∈ I
    · simpa only [Z, dite_eq_left hi, Function.comp_apply, L] using he I l₁ r₁ hl ⟨i, hi⟩ (hx i hi) _
        (measurable_fst.comp measurable_snd) he₁
    · simpa only [Z, dite_eq_right hi, Function.comp_apply, U] using he Iᶜ l₂ r₂ hr ⟨i, Finset.mem_compl.mpr hi⟩ (hy i hi) _
        (measurable_snd.comp measurable_snd) he₂

end FPPFluctuations.Landscape.Single

end
