module

public import FPPFluctuations.Landscape.Main.Single.Groups.Windows
import FPPFluctuations.Landscape.Main.Single.Grid.Error
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Independent finite approximations to the height change with its original increments
on the two windows retained (ls:284–296). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem single_group_grid_error {d : ℕ} (R x : ℝ) (z : Fin (d + 1) → ℝ)
    (t : ℝ) (ht : 0 < t) (w : BrownianField) (a : Fin (d + 1) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (ha : ∀ k, |a k - fieldAt w.1 0 t ht x (z k)| ≤ ε) :
    |singleGroupGridReadout R x z a w.2 - singleClippedGridMaximum R x z t ht w| ≤ ε := by
  let f (k : Fin (d + 1)) := a k - w.2 (z k) + w.2 x
  let g (k : Fin (d + 1)) := fieldAt w.1 0 t ht x (z k) - w.2 (z k) + w.2 x
  let F := Finset.univ.sup' Finset.univ_nonempty f
  let G := Finset.univ.sup' Finset.univ_nonempty g
  have hFG : |F - G| ≤ ε := by
    have hab (k : Fin (d + 1)) := abs_le.mp (ha k)
    have h₁ : F ≤ G + ε := Finset.sup'_le _ _ fun k hk => by
      have hk' : g k ≤ G := Finset.le_sup' g hk
      have hh := (hab k).2
      dsimp only [f, g] at *
      linarith only [hk', hh]
    have h₂ : G ≤ F + ε := Finset.sup'_le _ _ fun k hk => by
      have hk' : f k ≤ F := Finset.le_sup' f hk
      have hh := (hab k).1
      dsimp only [f, g] at *
      linarith only [hk', hh]
    exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩
  change |max (-R ^ 2) (min (R ^ 2) F) - max (-R ^ 2) (min (R ^ 2) G)| ≤ ε
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
    (by simpa only [sub_self, abs_zero] using hε)
    ((abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (by simpa only [sub_self, abs_zero] using hε) hFG)))

private theorem single_group_bad_event_norm {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {E : Set Ω} (hE : MeasurableSet E)
    {D q A R ε : ℝ} (hD : 0 ≤ D) (hq : 0 < q) (hq1 : 1 ≤ ENNReal.ofReal q)
    (hR : 0 < R) (hε : 0 ≤ ε) (hεR : ε ≤ R ^ (-A))
    (hprob : ν E ≤ ENNReal.ofReal (D * R ^ (-(A + 2) * q)))
    {f : Ω → ℝ} (hf : Measurable f) (hgood : ∀ w ∉ E, |f w| ≤ ε)
    (hbad : ∀ w, |f w| ≤ 2 * R ^ 2) :
    eLpNorm f (ENNReal.ofReal q) ν ≤ ENNReal.ofReal ((1 + 2 * D ^ (1 / q)) * R ^ (-A)) := by
  let c : Ω → ℝ := fun _ => ε
  let J := E.indicator (fun _ : Ω => 2 * R ^ 2)
  have hzero := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hnormc : eLpNorm c (ENNReal.ofReal q) ν ≤ ENNReal.ofReal (R ^ (-A)) := by
    rw [eLpNorm_const ε hzero (NeZero.ne ν), Real.enorm_eq_ofReal_abs, abs_of_nonneg hε, measure_univ, ENNReal.one_rpow, mul_one]
    exact ENNReal.ofReal_le_ofReal hεR
  have hpow : (D * R ^ (-(A + 2) * q)) ^ (1 / q) =
      D ^ (1 / q) * R ^ (-(A + 2)) := by
    rw [Real.mul_rpow hD (Real.rpow_nonneg hR.le _),
      ← Real.rpow_mul hR.le, mul_assoc, mul_one_div_cancel hq.ne', mul_one]
  have hscale : 2 * R ^ 2 * (D ^ (1 / q) * R ^ (-(A + 2))) =
      (2 * D ^ (1 / q)) * R ^ (-A) := by
    calc
      _ = (2 * D ^ (1 / q)) * (R ^ (2 : ℝ) * R ^ (-(A + 2))) := by
        rw [Real.rpow_ofNat]
        ring
      _ = _ := by rw [← Real.rpow_add hR, show 2 + -(A + 2) = -A by ring]
  have hJ : eLpNorm J (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal ((2 * D ^ (1 / q)) * R ^ (-A)) := by
    rw [eLpNorm_indicator_const hE.nullMeasurableSet hzero ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq.le, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ ENNReal.ofReal (2 * R ^ 2) * ENNReal.ofReal (D * R ^ (-(A + 2) * q)) ^ (1 / q) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hprob (by positivity)) _
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hD (Real.rpow_nonneg hR.le _))
          (by positivity), ← ENNReal.ofReal_mul (by positivity), hpow, hscale]
  calc
    _ ≤ eLpNorm (c + J) (ENNReal.ofReal q) ν := by
      apply eLpNorm_mono_real hf.aestronglyMeasurable
      intro w
      rw [Real.norm_eq_abs, Pi.add_apply]
      by_cases hw : w ∈ E
      · rw [show J w = 2 * R ^ 2 from indicator_of_mem hw _]
        exact (hbad w).trans (le_add_of_nonneg_left hε)
      · rw [show J w = 0 from indicator_of_notMem hw _, add_zero]
        exact hgood w hw
    _ ≤ eLpNorm c (ENNReal.ofReal q) ν + eLpNorm J (ENNReal.ofReal q) ν := eLpNorm_add_le hq1
    _ ≤ _ := by
      refine (add_le_add hnormc hJ).trans_eq ?_
      rw [← ENNReal.ofReal_add (Real.rpow_nonneg hR.le _) (by positivity), add_mul, one_mul]

private theorem single_group_grid_coupled_norm {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {E : Set Ω} (hE : MeasurableSet E)
    {D q A R ε : ℝ} (hD : 0 ≤ D) (hq : 0 < q) (hq1 : 1 ≤ ENNReal.ofReal q)
    (hR : 0 < R) (hε : 0 ≤ ε) (hεR : ε ≤ R ^ (-A))
    (hprob : ν E ≤ ENNReal.ofReal (D * R ^ (-(A + 2) * q)))
    (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ)) (P : Ω → BrownianField)
    (hP : MeasurePreserving P ν (singleProductLaw μ W))
    {d : ℕ} (x : ℝ) (z : Fin (d + 1) → ℝ) (t : ℝ) (ht : 0 < t)
    (a : Ω → Fin (d + 1) → ℝ) (ha : Measurable a)
    (hgood : ∀ w ∉ E, ∀ k, |a w k - fieldAt (P w).1 0 t ht x (z k)| ≤ ε)
    (K : ℝ) (hK : 0 ≤ K)
    (hmesh : eLpNorm (fun w => singleClippedGridMaximum R x z t ht w -
      (heightChange t ht univ 0 x w).toReal) (ENNReal.ofReal q) (singleProductLaw μ W) ≤
        ENNReal.ofReal (K * R ^ (-A))) :
    eLpNorm (fun w => singleGroupGridReadout R x z (a w) (P w).2 -
      (heightChange t ht univ 0 x (P w)).toReal) (ENNReal.ofReal q) ν ≤
        ENNReal.ofReal ((1 + 2 * D ^ (1 / q) + K) * R ^ (-A)) := by
  let F (w : Ω) := singleGroupGridReadout R x z (a w) (P w).2
  let G := singleClippedGridMaximum R x z t ht
  let H (w : BrownianField) := (heightChange t ht univ 0 x w).toReal
  let U := F - G ∘ P
  let V := (G - H) ∘ P
  have hU : Measurable U := ((measurable_singleGroupGridReadout R x z).comp
    (ha.prodMk (measurable_snd.comp hP.measurable))).sub
      ((measurable_singleClippedGridMaximum R x z t ht).comp hP.measurable)
  have hgood' (w : Ω) (hw : w ∉ E) : |U w| ≤ ε :=
    single_group_grid_error R x z t ht (P w) (a w) hε (hgood w hw)
  have hbad (w : Ω) : |U w| ≤ 2 * R ^ 2 := by
    change |F w - G (P w)| ≤ _
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (abs_single_grid_clip_le R _) (abs_single_grid_clip_le R _))
  have hV : eLpNorm V (ENNReal.ofReal q) ν ≤ ENNReal.ofReal (K * R ^ (-A)) := by
    rw [eLpNorm_comp_measurePreserving
      ((measurable_singleClippedGridMaximum R x z t ht).sub
        (measurable_heightChange t ht univ 0 x).ereal_toReal).aestronglyMeasurable hP]
    exact hmesh
  have heq : (fun w => F w - H (P w)) = U + V := by
    funext w
    change F w - H (P w) = F w - G (P w) + (G (P w) - H (P w))
    ring
  change eLpNorm (fun w => F w - H (P w)) _ ν ≤ _
  rw [heq]
  calc
    _ ≤ _ + _ := eLpNorm_add_le hq1
    _ ≤ _ := (add_le_add
      (single_group_bad_event_norm ν hE hD hq hq1 hR hε hεR hprob hU hgood' hbad) hV).trans_eq
      (by rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hK (Real.rpow_nonneg hR.le _)),
        add_mul (1 + 2 * D ^ (1 / q)) K, add_mul (1 : ℝ), one_mul])

private theorem single_group_expanded_mem {l u r x z : ℝ}
    (hx : x ∈ Icc l u) (hz : z ∈ Icc (x - r) (x + r)) :
    z ∈ Icc (l - r) (u + r) := by
  exact ⟨(sub_le_sub_right hx.1 r).trans hz.1, hz.2.trans (add_le_add_left hx.2 r)⟩

private theorem single_group_readouts_indep {N : ℕ} {ι κ : Type*}
    (Q : ProbabilityMeasure (SingleLabelField N)) (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) (loc : Fin N → ℝ)
    (hi : iIndepFun (fun k (w : SingleLabelField N) => w.2 k) (Q : Measure (SingleLabelField N)))
    (d : ι ⊕ κ → ℕ) (z : ∀ i, Fin (d i + 1) → ℝ) (x : ι → ℝ) (y : κ → ℝ)
    {l₁ r₁ l₂ r₂ R r H : ℝ} (h₁ : l₁ ≤ r₁) (h₂ : l₂ ≤ r₂) (hr : 0 ≤ r)
    (hx : ∀ i, x i ∈ Icc l₁ r₁) (hy : ∀ j, y j ∈ Icc l₂ r₂)
    (hz : ∀ i k, z i k ∈ Icc (Sum.elim x y i - r) (Sum.elim x y i + r))
    (hlabelgap : r₁ + H < l₂ - H) (hwindowgap : r₁ + r ≤ l₂ - r)
    (F : ∀ (i : ι ⊕ κ), Fin (d i + 1) → (LocalIndices loc (Sum.elim x y i) H → ℝ) → ℝ)
    (hF : ∀ i k, Measurable (F i k)) :
    IndepFun (fun w : SingleLabelField N × C(ℝ, ℝ) =>
      (fun i => singleGroupGridReadout R (x i) (z (.inl i))
        (fun k => F (.inl i) k (fun j => w.1.2 j)) w.2, singleWindowIncrements l₁ r₁ h₁ w.2))
      (fun w => (fun i => singleGroupGridReadout R (y i) (z (.inr i))
        (fun k => F (.inr i) k (fun j => w.1.2 j)) w.2, singleWindowIncrements l₂ r₂ h₂ w.2))
      ((Q : Measure (SingleLabelField N)).prod (W : Measure C(ℝ, ℝ))) := by
  let f (w : SingleLabelField N) (i : ι) (k : Fin (d (.inl i) + 1)) :=
    F (.inl i) k (fun j => w.2 j)
  let g (w : SingleLabelField N) (i : κ) (k : Fin (d (.inr i) + 1)) :=
    F (.inr i) k (fun j => w.2 j)
  have hm (i : ι ⊕ κ) (k : Fin (d i + 1)) :
      Measurable (fun w : SingleLabelField N => F i k (fun j => w.2 j)) :=
    (hF i k).comp (measurable_pi_iff.mpr fun j => (measurable_pi_apply j.val).comp measurable_snd)
  have hind : IndepFun f g (Q : Measure (SingleLabelField N)) :=
    single_group_label_indep loc x y Q hi hx hy hlabelgap
      (fun i k => F (.inl i) k) (fun j k => F (.inr j) k)
      (fun i k => hF (.inl i) k) (fun j k => hF (.inr j) k)
  have hl : ∀ l : ℝ, l - r ≤ l := fun l => sub_le_self l hr
  have hu : ∀ u : ℝ, u ≤ u + r := fun u => le_add_of_nonneg_right hr
  exact single_group_grid_indep (Q : Measure (SingleLabelField N)) W hW R x y
    (fun i => z (.inl i)) (fun j => z (.inr j)) f g
    (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k => hm (.inl i) k)
    (measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun k => hm (.inr j) k) hind
    h₁ h₂ (hl l₁) (hu r₁) (hl l₂) (hu r₂) hwindowgap
    (fun i => ⟨(hl l₁).trans (hx i).1, (hx i).2.trans (hu r₁)⟩)
    (fun j => ⟨(hl l₂).trans (hy j).1, (hy j).2.trans (hu r₂)⟩)
    (fun i k => single_group_expanded_mem (hx i) (hz (.inl i) k))
    (fun j k => single_group_expanded_mem (hy j) (hz (.inr j) k))

private theorem single_group_finish {ι κ : Type*} [Finite ι] [Finite κ] {N : ℕ}
    (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (Q : ProbabilityMeasure (SingleLabelField N))
    (hQ : (Q : Measure (SingleLabelField N)).map Prod.fst = (μ : Measure Field))
    (loc : Fin N → ℝ)
    (hF : iIndepFun (fun k (w : SingleLabelField N) => w.2 k) (Q : Measure (SingleLabelField N)))
    (d : ι ⊕ κ → ℕ) (z : ∀ i, Fin (d i + 1) → ℝ) (x : ι → ℝ) (y : κ → ℝ)
    {l₁ r₁ l₂ r₂ R r H : ℝ} (h₁ : l₁ ≤ r₁) (h₂ : l₂ ≤ r₂) (hr : 0 ≤ r)
    (hx : ∀ i, x i ∈ Icc l₁ r₁) (hy : ∀ j, y j ∈ Icc l₂ r₂)
    (hz : ∀ i k, z i k ∈ Icc (Sum.elim x y i - r) (Sum.elim x y i + r))
    (hlabelgap : r₁ + H < l₂ - H) (hwindowgap : r₁ + r ≤ l₂ - r)
    (F : ∀ (i : ι ⊕ κ), Fin (d i + 1) → (LocalIndices loc (Sum.elim x y i) H → ℝ) → ℝ)
    (hmeasF : ∀ i k, Measurable (F i k))
    (t : ℝ) (ht : 0 < t) (p q A D K ε : ℝ) (hpq : p ≤ q) (hq : 0 < q)
    (hq1 : 1 ≤ ENNReal.ofReal q) (hRpos : 0 < R) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hε : 0 < ε) (hεR : ε ≤ R ^ (-A))
    (hmesh : ∀ i, eLpNorm (fun w => singleClippedGridMaximum R (Sum.elim x y i) (z i) t ht w -
      (heightChange t ht univ 0 (Sum.elim x y i) w).toReal)
      (ENNReal.ofReal q) (singleProductLaw μ W) ≤ ENNReal.ofReal (K * R ^ (-A)))
    (herror : (Q : Measure (SingleLabelField N))
      (singleLabelError t ht (fun i : Σ i : ι ⊕ κ, Fin (d i + 1) => Sum.elim x y i.1)
        (fun i => z i.1 i.2) (fun w i => F i.1 i.2 (fun j => w.2 j)) ε) ≤
          ENNReal.ofReal (D * R ^ (-(A + 2) * q))) :
  ∃ Q : ProbabilityMeasure (BrownianField × ((ι → ℝ) × (κ → ℝ))),
    let P := (Q : Measure (BrownianField × ((ι → ℝ) × (κ → ℝ))))
    P.map Prod.fst = singleProductLaw μ W ∧
    IndepFun
      (fun w => (w.2.1, singleWindowIncrements l₁ r₁ h₁ w.1.2))
      (fun w => (w.2.2, singleWindowIncrements l₂ r₂ h₂ w.1.2)) P ∧
    (∀ i, eLpNorm (fun w => w.2.1 i - (heightChange t ht univ 0 (x i) w.1).toReal)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal ((1 + 2 * D ^ (1 / q) + K) * R ^ (-A))) ∧
    ∀ j, eLpNorm (fun w => w.2.2 j - (heightChange t ht univ 0 (y j) w.1).toReal)
      (ENNReal.ofReal p) P ≤ ENNReal.ofReal ((1 + 2 * D ^ (1 / q) + K) * R ^ (-A)) := by
  let a₁ (i : Σ i : ι ⊕ κ, Fin (d i + 1)) := Sum.elim x y i.1
  let a₂ (i : Σ i : ι ⊕ κ, Fin (d i + 1)) := z i.1 i.2
  let Ω := SingleLabelField N × C(ℝ, ℝ)
  let ν := (Q : Measure (SingleLabelField N)).prod (W : Measure C(ℝ, ℝ))
  let : IsProbabilityMeasure ν := by dsimp only [ν]; infer_instance
  let P₀ : Ω → BrownianField := Prod.map Prod.fst id
  have hP₀ : MeasurePreserving P₀ ν (singleProductLaw μ W) :=
    ⟨measurable_fst.prodMap measurable_id, single_label_brownian_marginal Q μ W hQ⟩
  let X := Sum.elim x y
  let S (w : SingleLabelField N) (i : Σ i : ι ⊕ κ, Fin (d i + 1)) := F i.1 i.2 (fun j => w.2 j)
  have hS (i : Σ i : ι ⊕ κ, Fin (d i + 1)) : Measurable (fun w => S w i) :=
    (hmeasF i.1 i.2).comp (measurable_pi_iff.mpr fun j => (measurable_pi_apply j.val).comp measurable_snd)
  let E₀ := singleLabelError t ht a₁ a₂ S ε
  let E : Set Ω := Prod.fst ⁻¹' E₀
  have hE₀ := measurableSet_singleLabelError t ht a₁ a₂ S hS ε
  have hE : MeasurableSet E := measurable_fst hE₀

  have hprob : ν E ≤ ENNReal.ofReal (D * R ^ (-(A + 2) * q)) := by
    have hproj : ν.map Prod.fst = (Q : Measure (SingleLabelField N)) :=
      (measurePreserving_fst (μ := (Q : Measure (SingleLabelField N)))
        (ν := (W : Measure C(ℝ, ℝ)))).map_eq
    rw [← Measure.map_apply measurable_fst hE₀, hproj]
    exact herror
  let vals (i : ι ⊕ κ) (w : Ω) (k : Fin (d i + 1)) := S w.1 ⟨i, k⟩
  have hvals (i : ι ⊕ κ) : Measurable (vals i) :=
    measurable_pi_iff.mpr fun k => (hS ⟨i, k⟩).comp measurable_fst
  let input (i : ι ⊕ κ) (w : Ω) : (Fin (d i + 1) → ℝ) × C(ℝ, ℝ) := (vals i w, w.2)
  let read (i : ι ⊕ κ) : Ω → ℝ :=
    (fun u => singleGroupGridReadout R (X i) (z i) u.1 u.2) ∘ input i
  have hread (i : ι ⊕ κ) : Measurable (read i) := by
    have hi : Measurable (input i) := (hvals i).prodMk measurable_snd
    exact (measurable_singleGroupGridReadout R (X i) (z i)).comp hi
  have hgood (i : ι ⊕ κ) (w : Ω) (hw : w ∉ E) (k : Fin (d i + 1)) :
      |vals i w k - fieldAt (P₀ w).1 0 t ht (X i) (z i k)| ≤ ε :=
    le_of_not_gt fun h => hw ⟨⟨i, k⟩, h⟩
  have hnorm (i : ι ⊕ κ) : eLpNorm (fun w => read i w -
      (heightChange t ht univ 0 (X i) (P₀ w)).toReal) (ENNReal.ofReal q) ν ≤
        ENNReal.ofReal ((1 + 2 * D ^ (1 / q) + K) * R ^ (-A)) :=
    single_group_grid_coupled_norm ν hE hD hq hq1 hRpos hε.le hεR hprob μ W P₀ hP₀
      (X i) (z i) t ht (vals i) (hvals i) (hgood i) K hK (hmesh i)
  refine single_group_package ν μ W P₀ hP₀ h₁ h₂
    x y (fun w i => read (.inl i) w) (fun w j => read (.inr j) w)
    (measurable_pi_iff.mpr fun i => hread (.inl i))
    (measurable_pi_iff.mpr fun j => hread (.inr j)) ?_ t ht p q hpq
    (ENNReal.ofReal ((1 + 2 * D ^ (1 / q) + K) * R ^ (-A)))
    (fun i => hnorm (.inl i)) (fun j => hnorm (.inr j))
  exact single_group_readouts_indep Q W hW loc hF d z x y
    h₁ h₂ hr hx hy hz
    hlabelgap hwindowgap F hmeasF

/-- Group independence with the original increments on both windows retained (ls:285–295). -/
theorem exists_independent_heightChange_approx (μ : FieldLaw) (hμ : continuum_criterion μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) (n m : ℕ) (η p A : ℝ) (hη : 0 < η) (hp : 0 < p) (hA : 0 < A) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ ∀ R ≥ R₀,
      ∀ (l₁ r₁ l₂ r₂ : ℝ) (x : Fin (n + 1) → ℝ) (y : Fin (m + 1) → ℝ),
      ∀ (hx : ∀ i, x i ∈ Icc l₁ r₁) (hy : ∀ j, y j ∈ Icc l₂ r₂), η * R ≤ l₂ - r₁ →
      ∃ Q : ProbabilityMeasure (BrownianField × ((Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ))),
        let P := (Q : Measure (BrownianField × ((Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ))))
        P.map Prod.fst = singleProductLaw μ W ∧
        IndepFun
          (fun w => (w.2.1, singleWindowIncrements l₁ r₁ ((hx 0).1.trans (hx 0).2) w.1.2))
          (fun w => (w.2.2, singleWindowIncrements l₂ r₂ ((hy 0).1.trans (hy 0).2) w.1.2)) P ∧
        (∀ i, eLpNorm (fun w => w.2.1 i - (heightChange t ht univ 0 (x i) w.1).toReal)
          (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * R ^ (-A))) ∧
        ∀ j, eLpNorm (fun w => w.2.2 j - (heightChange t ht univ 0 (y j) w.1).toReal)
          (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * R ^ (-A)) := by
  classical
  obtain ⟨C, Cp, hC, hCp, hcouple⟩ := exists_single_group_label_coupling μ hμ
  let q := max p 1
  have hq : 0 < q := hp.trans_le (le_max_left _ _)
  have hq1 : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_max_right p 1)
  let b := η / (4 * (C + 1))
  have hb : 0 < b := div_pos hη (by positivity)
  let T := t ^ ((2 : ℝ) / 3)
  have hT : 0 < T := Real.rpow_pos_of_pos ht _
  let M := (A + 2) * q
  have hM : 0 < M := mul_pos (by linarith only [hA]) hq
  let δ₀ := Cp M * (b / T) ^ (-M)
  have hδ₀ : 0 < δ₀ := mul_pos (hCp M hM) (Real.rpow_pos_of_pos (div_pos hb hT) _)
  let σ := Fin (n + 1) ⊕ Fin (m + 1)
  let D := (1 + 2 * (Fintype.card σ : ℝ)) * δ₀
  have hD : 0 ≤ D := mul_nonneg (by positivity) hδ₀.le
  obtain ⟨K, R₁, hK, hR₁, hgrids⟩ := exists_single_clipped_grid μ hμ W hW t ht b q A hb hq hA
  refine ⟨1 + 2 * D ^ (1 / q) + K, max R₁ (T / b),
    by positivity, hR₁.trans_le (le_max_left _ _), ?_⟩
  intro R hR l₁ r₁ l₂ r₂ x y hx hy hgap
  have hRpos := hR₁.trans_le ((le_max_left _ _).trans hR)
  let r := b * R
  let ρ := (b / T) * R
  have hr : ρ * T = r := by dsimp only [ρ, r]; field_simp
  have hρ : 1 ≤ ρ := by
    have h := (div_le_iff₀ hb).mp ((le_max_right R₁ (T / b)).trans hR)
    apply (le_mul_iff_one_le_left hT).mp
    rw [hr]
    simpa only [r, mul_comm b R] using h
  have hrpos : 0 < r := mul_pos hb hRpos
  have hsep : r₁ + (C + 1) * r < l₂ - (C + 1) * r := by
    have hh : (C + 1) * r = η * R / 4 := by
      dsimp only [r, b]
      field_simp
    rw [hh]
    have hpos := mul_pos hη hRpos
    linarith only [hgap, hpos]
  have hlabelgap : r₁ + C * r < l₂ - C * r := by linarith only [hsep, hrpos]
  have hwindowgap : r₁ + r ≤ l₂ - r := by
    have hh := mul_pos hC hrpos
    linarith only [hsep, hh]
  let X : σ → ℝ := Sum.elim x y
  choose d z hz hmesh using fun i : σ => hgrids R ((le_max_left _ _).trans hR) (X i)
  let ι := Σ i : σ, Fin (d i + 1)
  let a₁ (i : ι) := X i.1
  let a₂ (i : ι) := z i.1 i.2
  have hdist (i : ι) : |a₁ i - a₂ i| ≤ r := by
    have hh := hz i.1 i.2
    exact abs_le.mpr ⟨by linarith only [hh.2], by linarith only [hh.1]⟩
  let δ := δ₀ * R ^ (-M)
  have hδ : 0 < δ := mul_pos hδ₀ (Real.rpow_pos_of_pos hRpos _)
  let ε := min (R ^ (-A)) δ
  have hε : 0 < ε := lt_min (Real.rpow_pos_of_pos hRpos _) hδ
  obtain ⟨N, loc, Q, F, hQ, hF, hmeasF, herror⟩ :=
    hcouple a₁ a₂ X (fun i => ⟨i.1, rfl⟩) t ht ρ hρ r hr hdist ε M hε hM
  have hprob : (Q : Measure (SingleLabelField N))
      (singleLabelError t ht a₁ a₂ (fun w i => F i (fun j => w.2 j)) ε) ≤
        ENNReal.ofReal (D * R ^ (-(A + 2) * q)) := by
    have hδ' : Cp M * ρ ^ (-M) = δ := by
      dsimp only [ρ, δ, δ₀]
      rw [Real.mul_rpow (div_nonneg hb.le hT.le) hRpos.le, mul_assoc]
    refine herror.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hδ', show -(A + 2) * q = -M by dsimp only [M]; ring]
    have hεδ : ε ≤ δ := min_le_right _ _
    have hcards : 0 ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hεδ δ) hcards
    change ε + (Fintype.card σ : ℝ) * (δ + ε) ≤
      (1 + 2 * (Fintype.card σ : ℝ)) * δ₀ * R ^ (-M)
    rw [mul_assoc, ← show δ = δ₀ * R ^ (-M) from rfl]
    linarith only [hεδ, hmul]
  exact single_group_finish μ W hW Q hQ loc hF d z x y
    ((hx 0).1.trans (hx 0).2) ((hy 0).1.trans (hy 0).2) hrpos.le hx hy hz hlabelgap hwindowgap
    (fun i k => F ⟨i, k⟩) (fun i k => hmeasF ⟨i, k⟩) t ht p q A D K ε
    (le_max_left p 1) hq hq1 hRpos hD hK.le hε (min_le_left _ _) hmesh hprob

end FPPFluctuations.Landscape.Single

end
