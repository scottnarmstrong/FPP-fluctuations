module

public import FPPFluctuations.Landscape.Main.Single.Groups.Labels
public import FPPFluctuations.Landscape.Main.Single.Backward.Height
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import KPZDirectedLandscape.Brownian.Window.Independence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Order.Lattice

/-! Independent grouped readouts retaining the two original Brownian increment windows. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- The increments on a closed window, reanchored on the left and held constant outside. -/
def singleWindowIncrements (l r : ℝ) (_hlr : l ≤ r) (B : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun x => B (max l (min x r)) - B l,
    (B.continuous.comp (continuous_const.max (continuous_id.min continuous_const))).sub
      continuous_const⟩

theorem measurable_singleWindowIncrements (l r : ℝ) (hlr : l ≤ r) :
    Measurable (singleWindowIncrements l r hlr) :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    (ContinuousMap.measurable_eval (max l (min x r))).sub
      (ContinuousMap.measurable_eval l)

private theorem single_window_increments_eval (L U : ℝ) (hLU : L ≤ U)
    (B : C(ℝ, ℝ)) {x : ℝ} (hx : x ∈ Icc L U) :
    singleWindowIncrements L U hLU B x = B x - B L := by
  change B (max L (min x U)) - B L = _
  rw [min_eq_left hx.2, max_eq_right hx.1]

private theorem single_window_increments_nested {L U l r : ℝ} (hLU : L ≤ U) (hlr : l ≤ r)
    (hl : L ≤ l) (hr : r ≤ U) (B : C(ℝ, ℝ)) :
    singleWindowIncrements l r hlr (singleWindowIncrements L U hLU B) =
      singleWindowIncrements l r hlr B := by
  ext x
  change singleWindowIncrements L U hLU B (max l (min x r)) -
      singleWindowIncrements L U hLU B l = B (max l (min x r)) - B l
  rw [single_window_increments_eval L U hLU B
    ⟨hl.trans (le_max_left _ _), (max_le hlr (min_le_right _ _)).trans hr⟩,
    single_window_increments_eval L U hLU B ⟨hl, hlr.trans hr⟩]
  ring

private def singleExtendWindow (L U : ℝ) (hLU : L ≤ U)
    (f : C(Icc (0 : ℝ) ((⟨U - L, sub_nonneg.mpr hLU⟩ : ℝ≥0) : ℝ), ℝ)) : C(ℝ, ℝ) :=
  f.comp ⟨fun x => ⟨max L (min x U) - L,
    sub_nonneg.mpr (le_max_left _ _), sub_le_sub_right (max_le hLU (min_le_right _ _)) _⟩,
    ((continuous_const.max (continuous_id.min continuous_const)).sub
      continuous_const).subtype_mk _⟩

private theorem measurable_singleExtendWindow (L U : ℝ) (hLU : L ≤ U) :
    Measurable (singleExtendWindow L U hLU) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

private theorem single_extend_window_eq (L U : ℝ) (hLU : L ≤ U) (B : C(ℝ, ℝ)) :
    singleExtendWindow L U hLU (Brownian.window L ⟨U - L, sub_nonneg.mpr hLU⟩ B) =
      singleWindowIncrements L U hLU B := by
  ext x
  change B (L + (max L (min x U) - L)) - B L = B (max L (min x U)) - B L
  rw [add_sub_cancel]

private theorem single_window_increments_indep (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : isTwoSidedWienerVar2 W) {L₁ U₁ L₂ U₂ : ℝ}
    (h₁ : L₁ ≤ U₁) (h₂ : L₂ ≤ U₂) (hgap : U₁ ≤ L₂) :
    IndepFun (singleWindowIncrements L₁ U₁ h₁) (singleWindowIncrements L₂ U₂ h₂)
      (W : Measure C(ℝ, ℝ)) := by
  let s : Fin 2 → ℝ := Fin.cases L₁ (fun _ => L₂)
  let T : Fin 2 → ℝ≥0 := Fin.cases ⟨U₁ - L₁, sub_nonneg.mpr h₁⟩
    (fun _ => ⟨U₂ - L₂, sub_nonneg.mpr h₂⟩)
  have hd : Disjoint (Ioo (s 0) (s 0 + T 0)) (Ioo (s 1) (s 1 + T 1)) := by
    change Disjoint (Ioo L₁ (L₁ + (U₁ - L₁))) (Ioo L₂ (L₂ + (U₂ - L₂)))
    rw [add_sub_cancel, add_sub_cancel]
    exact Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge hgap) (hb.1.trans ha.2)
  have hdisj : Pairwise fun i j =>
      Disjoint (Ioo (s i) (s i + T i)) (Ioo (s j) (s j + T j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hij rfl).elim
  have hw := (Brownian.iIndepFun_windows ((isTwoSidedWienerVar2_iff_kp2 W).mp hW)
    2 s T hdisj).indepFun (i := 0) (j := 1) (by decide)
  have hh := hw.comp (measurable_singleExtendWindow L₁ U₁ h₁)
    (measurable_singleExtendWindow L₂ U₂ h₂)
  change IndepFun
    (singleExtendWindow L₁ U₁ h₁ ∘ Brownian.window L₁ ⟨U₁ - L₁, sub_nonneg.mpr h₁⟩)
    (singleExtendWindow L₂ U₂ h₂ ∘ Brownian.window L₂ ⟨U₂ - L₂, sub_nonneg.mpr h₂⟩) _ at hh
  exact hh.congr (ae_of_all _ (single_extend_window_eq L₁ U₁ h₁))
    (ae_of_all _ (single_extend_window_eq L₂ U₂ h₂))

private theorem single_map_shuffle {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (a : Measure α) (b : Measure β) (c : Measure γ) (d : Measure δ)
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] [IsFiniteMeasure d] :
    ((a.prod b).prod (c.prod d)).map
      (fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))) = (a.prod c).prod (b.prod d) := by
  let swapInner : β × γ × δ → γ × β × δ := fun x => (x.2.1, x.1, x.2.2)
  have hinner : (b.prod (c.prod d)).map swapInner = c.prod (b.prod d) := by
    let rotate : (β × γ) × δ → (γ × β) × δ := Prod.map Prod.swap id
    have hr : Measurable rotate := measurable_swap.prodMap measurable_id
    have he : swapInner = MeasurableEquiv.prodAssoc ∘ rotate ∘ MeasurableEquiv.prodAssoc.symm := rfl
    have hassoc : (b.prod (c.prod d)).map
        (MeasurableEquiv.prodAssoc.symm : β × γ × δ ≃ᵐ (β × γ) × δ) = (b.prod c).prod d :=
      (measurePreserving_prodAssoc b c d).symm.map_eq
    rw [he, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
      (hr.comp MeasurableEquiv.prodAssoc.symm.measurable),
      ← Measure.map_map hr MeasurableEquiv.prodAssoc.symm.measurable, hassoc]
    rw [show rotate = Prod.map Prod.swap id from rfl, ← Measure.map_prod_map _ _
      measurable_swap measurable_id, Measure.prod_swap, Measure.map_id, Measure.prodAssoc_prod]
  let middle : α × (β × γ × δ) → α × (γ × β × δ) := Prod.map id swapInner
  have hm : Measurable middle := measurable_id.prodMap (by dsimp [swapInner]; fun_prop)
  have he : (fun w : (α × β) × γ × δ => ((w.1.1, w.2.1), (w.1.2, w.2.2))) =
      MeasurableEquiv.prodAssoc.symm ∘ middle ∘ MeasurableEquiv.prodAssoc := rfl
  rw [he, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
    (hm.comp MeasurableEquiv.prodAssoc.measurable),
    ← Measure.map_map hm MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod]
  rw [show middle = Prod.map id swapInner from rfl, ← Measure.map_prod_map _ _
    measurable_id (by dsimp [swapInner]; fun_prop), Measure.map_id, hinner]
  exact (measurePreserving_prodAssoc a c (b.prod d)).symm.map_eq

private theorem single_indep_group_prod {Ω Θ α β γ δ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure Ω} {ν : Measure Θ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → α} {g : Ω → β} {u : Θ → γ} {v : Θ → δ}
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v)
    (hfg : IndepFun f g μ) (huv : IndepFun u v ν) :
    IndepFun (fun w : Ω × Θ => (f w.1, u w.2)) (fun w => (g w.1, v w.2)) (μ.prod ν) := by
  refine (indepFun_iff_map_prod_eq_prod_map_map
    ((hf.comp measurable_fst).prodMk (hu.comp measurable_snd)).aemeasurable
    ((hg.comp measurable_fst).prodMk (hv.comp measurable_snd)).aemeasurable).mpr ?_
  let F : Ω → α × β := fun w => (f w, g w)
  let G : Θ → γ × δ := fun w => (u w, v w)
  let shuffle : (α × β) × γ × δ → (α × γ) × β × δ :=
    fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))
  have hs : Measurable shuffle := by dsimp [shuffle]; fun_prop
  change (μ.prod ν).map (shuffle ∘ Prod.map F G) =
    ((μ.prod ν).map (Prod.map f u)).prod ((μ.prod ν).map (Prod.map g v))
  rw [← Measure.map_map hs ((hf.prodMk hg).prodMap (hu.prodMk hv)),
    ← Measure.map_prod_map μ ν (hf.prodMk hg) (hu.prodMk hv),
    show μ.map F = _ from hfg.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    show ν.map G = _ from huv.map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable,
    ← Measure.map_prod_map μ ν hf hu, ← Measure.map_prod_map μ ν hg hv]
  exact single_map_shuffle _ _ _ _

/-- Label readouts for starts in disjoint expanded label windows are independent. -/
theorem single_group_label_indep {N : ℕ} {ι κ : Type*} {d : ι → ℕ} {e : κ → ℕ}
    (z : Fin N → ℝ) (x : ι → ℝ) (y : κ → ℝ) (Q : ProbabilityMeasure (SingleLabelField N))
    (hi : iIndepFun (fun i (w : SingleLabelField N) => w.2 i) (Q : Measure (SingleLabelField N)))
    {l₁ r₁ l₂ r₂ H : ℝ} (hx : ∀ i, x i ∈ Icc l₁ r₁) (hy : ∀ j, y j ∈ Icc l₂ r₂)
    (hgap : r₁ + H < l₂ - H)
    (F : ∀ i, Fin (d i + 1) → (LocalIndices z (x i) H → ℝ) → ℝ)
    (G : ∀ j, Fin (e j + 1) → (LocalIndices z (y j) H → ℝ) → ℝ)
    (hF : ∀ i k, Measurable (F i k)) (hG : ∀ j k, Measurable (G j k)) :
    IndepFun (fun w i k => F i k (fun a => w.2 a))
      (fun w j k => G j k (fun a => w.2 a)) (Q : Measure (SingleLabelField N)) := by
  let L := singleGroupLabels z (l₁ - H) (r₁ + H)
  let U := singleGroupLabels z (l₂ - H) (r₂ + H)
  have hin {l r v : ℝ} (hv : v ∈ Icc l r) (a : LocalIndices z v H) :
      a.val ∈ singleGroupLabels z (l - H) (r + H) := by
    apply (mem_singleGroupLabels _ _ _ _).mpr
    obtain ⟨ha, hb⟩ := abs_le.mp a.property
    exact ⟨by linarith only [hv.1, ha], by linarith only [hv.2, hb]⟩
  let f (w : L → ℝ) (i : ι) (k : Fin (d i + 1)) := F i k (fun a => w ⟨a.val, hin (hx i) a⟩)
  let g (w : U → ℝ) (j : κ) (k : Fin (e j + 1)) := G j k (fun a => w ⟨a.val, hin (hy j) a⟩)
  have hf : Measurable f := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k =>
    (hF i k).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have hg : Measurable g := measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun k =>
    (hG j k).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  exact (hi.indepFun_finset L U (single_group_labels_disjoint z hgap)
    (fun i => (measurable_pi_apply i).comp measurable_snd)).comp hf hg

/-- Clip the maximum obtained from a finite vector of local kernel approximants. -/
noncomputable def singleGroupGridReadout {d : ℕ} (R x : ℝ) (z : Fin (d + 1) → ℝ)
    (a : Fin (d + 1) → ℝ) (B : C(ℝ, ℝ)) : ℝ :=
  max (-R ^ 2) (min (R ^ 2) (Finset.univ.sup' Finset.univ_nonempty
    (fun k => a k - B (z k) + B x)))

theorem measurable_singleGroupGridReadout {d : ℕ} (R x : ℝ) (z : Fin (d + 1) → ℝ) :
    Measurable (fun w : (Fin (d + 1) → ℝ) × C(ℝ, ℝ) => singleGroupGridReadout R x z w.1 w.2) := by
  let v (k : Fin (d + 1)) (w : (Fin (d + 1) → ℝ) × C(ℝ, ℝ)) :=
    w.1 k - w.2 (z k) + w.2 x
  have hv (k : Fin (d + 1)) : Measurable (v k) :=
    (((measurable_pi_apply k).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval (z k)).comp measurable_snd)).add
        ((ContinuousMap.measurable_eval x).comp measurable_snd)
  simpa only [singleGroupGridReadout, Finset.sup'_apply, v] using
    (measurable_const.max (measurable_const.min
      (Finset.measurable_sup' Finset.univ_nonempty (fun k _ => hv k))) :
      Measurable (fun w => max (-R ^ 2) (min (R ^ 2) ((Finset.univ.sup' Finset.univ_nonempty v) w))))

private theorem single_group_grid_window {d : ℕ} (R x : ℝ) (z : Fin (d + 1) → ℝ)
    (a : Fin (d + 1) → ℝ) (B : C(ℝ, ℝ)) {L U : ℝ} (hLU : L ≤ U)
    (hx : x ∈ Icc L U) (hz : ∀ k, z k ∈ Icc L U) :
    singleGroupGridReadout R x z a (singleWindowIncrements L U hLU B) =
      singleGroupGridReadout R x z a B := by
  unfold singleGroupGridReadout
  congr 2
  congr 1
  funext k
  rw [single_window_increments_eval L U hLU B hx,
    single_window_increments_eval L U hLU B (hz k)]
  ring

private noncomputable def singleGroupWindowReadout {ι : Type*} {d : ι → ℕ}
    (R : ℝ) (x : ι → ℝ) (z : ∀ i, Fin (d i + 1) → ℝ) (l r : ℝ) (hlr : l ≤ r)
    (w : (∀ i, Fin (d i + 1) → ℝ) × C(ℝ, ℝ)) : (ι → ℝ) × C(ℝ, ℝ) :=
  (fun i => singleGroupGridReadout R (x i) (z i) (w.1 i) w.2,
    singleWindowIncrements l r hlr w.2)

private theorem measurable_singleGroupWindowReadout {ι : Type*} {d : ι → ℕ}
    (R : ℝ) (x : ι → ℝ) (z : ∀ i, Fin (d i + 1) → ℝ) (l r : ℝ) (hlr : l ≤ r) :
    Measurable (singleGroupWindowReadout R x z l r hlr) :=
  (measurable_pi_iff.mpr fun i => (measurable_singleGroupGridReadout R (x i) (z i)).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)).prodMk
      ((measurable_singleWindowIncrements _ _ _).comp measurable_snd)

private theorem single_group_window_readout_eq {ι : Type*} {d : ι → ℕ}
    (R : ℝ) (x : ι → ℝ) (z : ∀ i, Fin (d i + 1) → ℝ) {l r L U : ℝ}
    (hlr : l ≤ r) (hLU : L ≤ U) (hl : L ≤ l) (hr : r ≤ U)
    (hx : ∀ i, x i ∈ Icc L U) (hz : ∀ i k, z i k ∈ Icc L U)
    (a : ∀ i, Fin (d i + 1) → ℝ) (B : C(ℝ, ℝ)) :
    singleGroupWindowReadout R x z l r hlr (a, singleWindowIncrements L U hLU B) =
      singleGroupWindowReadout R x z l r hlr (a, B) :=
  Prod.ext (funext fun i => single_group_grid_window _ _ _ _ _ hLU (hx i) (hz i))
    (single_window_increments_nested hLU hlr hl hr B)

/-- On the product of the label coupling and the original Brownian law, the two grouped
readouts and their respective original increment paths are independent. -/
theorem single_group_grid_indep {Ω ι κ : Type*} [MeasurableSpace Ω]
    {d : ι → ℕ} {e : κ → ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν]
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (R : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (z₁ : ∀ i, Fin (d i + 1) → ℝ) (z₂ : ∀ j, Fin (e j + 1) → ℝ)
    (f : Ω → ∀ i, Fin (d i + 1) → ℝ) (g : Ω → ∀ j, Fin (e j + 1) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hfg : IndepFun f g ν)
    {L₁ U₁ L₂ U₂ l₁ r₁ l₂ r₂ : ℝ} (h₁ : l₁ ≤ r₁) (h₂ : l₂ ≤ r₂)
    (hl₁ : L₁ ≤ l₁) (hr₁ : r₁ ≤ U₁) (hl₂ : L₂ ≤ l₂) (hr₂ : r₂ ≤ U₂)
    (hgap : U₁ ≤ L₂) (hx : ∀ i, x i ∈ Icc L₁ U₁) (hy : ∀ j, y j ∈ Icc L₂ U₂)
    (hz₁ : ∀ i k, z₁ i k ∈ Icc L₁ U₁) (hz₂ : ∀ j k, z₂ j k ∈ Icc L₂ U₂) :
    IndepFun
      (fun w : Ω × C(ℝ, ℝ) =>
        (fun i => singleGroupGridReadout R (x i) (z₁ i) (f w.1 i) w.2,
          singleWindowIncrements l₁ r₁ h₁ w.2))
      (fun w => (fun j => singleGroupGridReadout R (y j) (z₂ j) (g w.1 j) w.2,
          singleWindowIncrements l₂ r₂ h₂ w.2)) (ν.prod (W : Measure C(ℝ, ℝ))) := by
  have hLU₁ := hl₁.trans (h₁.trans hr₁)
  have hLU₂ := hl₂.trans (h₂.trans hr₂)
  have huv := single_window_increments_indep W hW hLU₁ hLU₂ hgap
  have hh := single_indep_group_prod hf hg (measurable_singleWindowIncrements _ _ hLU₁)
    (measurable_singleWindowIncrements _ _ hLU₂) hfg huv
  have h := hh.comp (measurable_singleGroupWindowReadout R x z₁ l₁ r₁ h₁)
    (measurable_singleGroupWindowReadout R y z₂ l₂ r₂ h₂)
  exact h.congr (ae_of_all _ fun w =>
    single_group_window_readout_eq R x z₁ h₁ hLU₁ hl₁ hr₁ hx hz₁ (f w.1) w.2)
    (ae_of_all _ fun w =>
      single_group_window_readout_eq R y z₂ h₂ hLU₂ hl₂ hr₂ hy hz₂ (g w.1) w.2)

/-- Independence descends to a measurable pushforward when the readouts factor through it. -/
theorem single_group_map_indep {Ω Θ α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace α] [MeasurableSpace β] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {φ : Ω → Θ} (hφ : Measurable φ) {f : Θ → α} {g : Θ → β}
    (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun (f ∘ φ) (g ∘ φ) ν) : IndepFun f g (ν.map φ) := by
  let : IsProbabilityMeasure (ν.map φ) := ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mpr
  rw [Measure.map_map (hf.prodMk hg) hφ, Measure.map_map hf hφ, Measure.map_map hg hφ]
  exact h.map_prod_eq_prod_map_map (hf.comp hφ).aemeasurable (hg.comp hφ).aemeasurable

/-- Adding the actual Brownian path as an independent product factor gives the original
field/Brownian law after discarding the labels. -/
theorem single_label_brownian_marginal {N : ℕ} (Q : ProbabilityMeasure (SingleLabelField N))
    (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (hQ : (Q : Measure (SingleLabelField N)).map Prod.fst = (μ : Measure Field)) :
    ((Q : Measure (SingleLabelField N)).prod (W : Measure C(ℝ, ℝ))).map
      (Prod.map Prod.fst id) = singleProductLaw μ W := by
  rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, hQ, Measure.map_id, singleProductLaw]

/-- Push both readouts forward with the original field and path to the specified carrier. -/
theorem single_group_package {Ω ι κ : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (P₀ : Ω → BrownianField) (hP₀ : MeasurePreserving P₀ ν (singleProductLaw μ W))
    {l₁ r₁ l₂ r₂ : ℝ} (h₁ : l₁ ≤ r₁) (h₂ : l₂ ≤ r₂)
    (x : ι → ℝ) (y : κ → ℝ) (f : Ω → ι → ℝ) (g : Ω → κ → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hind : IndepFun (fun w => (f w, singleWindowIncrements l₁ r₁ h₁ (P₀ w).2))
      (fun w => (g w, singleWindowIncrements l₂ r₂ h₂ (P₀ w).2)) ν)
    (t : ℝ) (ht : 0 < t) (p q : ℝ) (hpq : p ≤ q) (L : ℝ≥0∞)
    (hx : ∀ i, eLpNorm (fun w => f w i - (heightChange t ht univ 0 (x i) (P₀ w)).toReal)
      (ENNReal.ofReal q) ν ≤ L)
    (hy : ∀ j, eLpNorm (fun w => g w j - (heightChange t ht univ 0 (y j) (P₀ w)).toReal)
      (ENNReal.ofReal q) ν ≤ L) :
    ∃ Q : ProbabilityMeasure (BrownianField × ((ι → ℝ) × (κ → ℝ))),
      let P := (Q : Measure (BrownianField × ((ι → ℝ) × (κ → ℝ))))
      P.map Prod.fst = singleProductLaw μ W ∧
      IndepFun (fun w => (w.2.1, singleWindowIncrements l₁ r₁ h₁ w.1.2))
        (fun w => (w.2.2, singleWindowIncrements l₂ r₂ h₂ w.1.2)) P ∧
      (∀ i, eLpNorm (fun w => w.2.1 i - (heightChange t ht univ 0 (x i) w.1).toReal)
        (ENNReal.ofReal p) P ≤ L) ∧
      ∀ j, eLpNorm (fun w => w.2.2 j - (heightChange t ht univ 0 (y j) w.1).toReal)
        (ENNReal.ofReal p) P ≤ L := by
  let φ (w : Ω) : BrownianField × ((ι → ℝ) × (κ → ℝ)) := (P₀ w, (f w, g w))
  have hφ : Measurable φ := hP₀.measurable.prodMk (hf.prodMk hg)
  let Q₀ : ProbabilityMeasure Ω := ⟨ν, inferInstance⟩
  refine ⟨Q₀.map φ, ?_, ?_, ?_, ?_⟩
  · change (ν.map φ).map Prod.fst = singleProductLaw μ W
    rw [Measure.map_map measurable_fst hφ]
    exact hP₀.map_eq
  · change IndepFun _ _ (ν.map φ)
    exact single_group_map_indep hφ
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_singleWindowIncrements _ _ _).comp (measurable_snd.comp measurable_fst)))
      ((measurable_snd.comp measurable_snd).prodMk
        ((measurable_singleWindowIncrements _ _ _).comp (measurable_snd.comp measurable_fst))) hind
  · intro i
    let V (w : BrownianField × ((ι → ℝ) × (κ → ℝ))) :=
      w.2.1 i - (heightChange t ht univ 0 (x i) w.1).toReal
    have hV : Measurable V := ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd)).sub
        ((measurable_heightChange t ht univ 0 (x i)).ereal_toReal.comp measurable_fst)
    change eLpNorm V _ (ν.map φ) ≤ L
    rw [eLpNorm_map_measure hV.aestronglyMeasurable hφ.aemeasurable]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)).trans (hx i)
  · intro j
    let V (w : BrownianField × ((ι → ℝ) × (κ → ℝ))) :=
      w.2.2 j - (heightChange t ht univ 0 (y j) w.1).toReal
    have hV : Measurable V := ((measurable_pi_apply j).comp
      (measurable_snd.comp measurable_snd)).sub
        ((measurable_heightChange t ht univ 0 (y j)).ereal_toReal.comp measurable_fst)
    change eLpNorm V _ (ν.map φ) ≤ L
    rw [eLpNorm_map_measure hV.aestronglyMeasurable hφ.aemeasurable]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq)).trans (hy j)

end FPPFluctuations.Landscape.Single

end
