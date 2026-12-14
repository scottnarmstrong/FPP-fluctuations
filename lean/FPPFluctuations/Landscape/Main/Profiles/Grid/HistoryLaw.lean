module

public import FPPFluctuations.Landscape.Main.Profiles.Grid.GridHistory
public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw
import FPPFluctuations.Landscape.Main.Profiles.Adjacent.Independence
import FPPFluctuations.Landscape.Main.Profiles.Single.Wedge
import KPZDirectedLandscape.Defs.DirectedLawLemmas
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The joint law of a finite-grid wedge history

Induct on the independent time slices. Each history extension uses the
single-profile law at the deterministic heights specified by its past.
See landscape.tex lines 176–184, 225–229, and 734–741, and MQR (4.7).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Profiles

open KPZDirectedLandscape

private abbrev SpatialSlice := C(ℝ × ℝ, ℝ)

private theorem map_extend_grid_eq {H V : Type*}
    [MeasurableSpace H] [MeasurableSpace V]
    (μ ν : FieldLaw) {P : Field → H} {X : Field → SpatialSlice}
    (hP : Measurable P) (hX : Measurable X)
    (hiμ : IndepFun P X (μ : Measure Field)) (hiν : IndepFun P X (ν : Measure Field))
    {extend : H × SpatialSlice → V} (hextend : Measurable extend)
    (hpast : (μ : Measure Field).map P = (ν : Measure Field).map P)
    (hnext : ∀ p : H,
      (μ : Measure Field).map (fun K => extend (p, X K)) =
        (ν : Measure Field).map (fun K => extend (p, X K))) :
    (μ : Measure Field).map (fun K => extend (P K, X K)) =
      (ν : Measure Field).map (fun K => extend (P K, X K)) := by
  change (μ : Measure Field).map (extend ∘ fun K => (P K, X K)) =
    (ν : Measure Field).map (extend ∘ fun K => (P K, X K))
  rw [← Measure.map_map hextend (hP.prodMk hX), ← Measure.map_map hextend (hP.prodMk hX),
    hiμ.map_prod_eq_prod_map_map hP.aemeasurable hX.aemeasurable,
    hiν.map_prod_eq_prod_map_map hP.aemeasurable hX.aemeasurable, hpast]
  ext E hE
  rw [Measure.map_apply hextend hE, Measure.map_apply hextend hE,
    Measure.prod_apply (hextend hE), Measure.prod_apply (hextend hE)]
  apply lintegral_congr
  intro p
  have hm : Measurable (fun S : SpatialSlice => extend (p, S)) :=
    hextend.comp (measurable_const.prodMk measurable_id)
  have heq := hnext p
  change (μ : Measure Field).map ((fun S => extend (p, S)) ∘ X) =
    (ν : Measure Field).map ((fun S => extend (p, S)) ∘ X) at heq
  rw [← Measure.map_map hm hX, ← Measure.map_map hm hX] at heq
  have heqE := congrArg (fun ρ : Measure V => ρ E) heq
  simpa only [Measure.map_apply hm hE, Set.preimage_preimage, Function.comp_def] using heqE

private noncomputable def gridSliceScan {A : Finset ℝ} (hA : A.Nonempty)
    {k : ℕ} (initial : SpatialSlice → A → ℝ) (S : Fin (k + 1) → SpatialSlice) :
    Fin (k + 1) → A → ℝ :=
  wedgeGridScan hA (initial (S 0)) (S ∘ Fin.succ)

private theorem measurable_gridSliceScan {A : Finset ℝ} (hA : A.Nonempty)
    {k : ℕ} {initial : SpatialSlice → A → ℝ} (hini : Measurable initial) :
    Measurable (gridSliceScan hA (k := k) initial) :=
  (continuous_wedgeGridScan hA k).measurable.comp
    ((hini.comp (measurable_pi_apply 0)).prodMk
      (Measurable.of_eval fun i => measurable_pi_apply i.succ))

private theorem indep_grid_prefix_last {A : Finset ℝ} (hA : A.Nonempty)
    {k : ℕ} {initial : SpatialSlice → A → ℝ} (hini : Measurable initial)
    (ρ : FieldLaw) {X : Fin (k + 2) → Field → SpatialSlice}
    (hX : ∀ i, Measurable (X i)) (hρ : iIndepFun X (ρ : Measure Field)) :
    IndepFun (fun K => gridSliceScan hA initial (fun i : Fin (k + 1) => X i.castSucc K))
      (X (Fin.last (k + 1))) (ρ : Measure Field) := by
  classical
  let past : Finset (Fin (k + 2)) := Finset.univ.image Fin.castSucc
  let next : Finset (Fin (k + 2)) := {Fin.last (k + 1)}
  have hpast (i : Fin (k + 1)) : i.castSucc ∈ past :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hdisj : Disjoint past next := by
    refine Finset.disjoint_singleton_right.mpr ?_
    intro hmem
    obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hmem
    exact (ne_of_lt i.castSucc_lt_last) heq
  let reorder (S : past → SpatialSlice) (i : Fin (k + 1)) := S ⟨i.castSucc, hpast i⟩
  let read (S : next → SpatialSlice) := S ⟨Fin.last (k + 1), Finset.mem_singleton_self _⟩
  have hreorder : Measurable reorder :=
    Measurable.of_eval fun i => measurable_pi_apply (⟨i.castSucc, hpast i⟩ : past)
  exact (iIndepFun.indepFun_finset past next hdisj hρ hX).comp
    ((measurable_gridSliceScan hA hini).comp hreorder)
    (measurable_pi_apply (⟨Fin.last (k + 1), Finset.mem_singleton_self _⟩ : next) : Measurable read)

private theorem map_gridSliceScan_eq {A : Finset ℝ} (hA : A.Nonempty)
    (μ ν : FieldLaw) {initial : SpatialSlice → A → ℝ} (hini : Measurable initial)
    {k : ℕ} (X : Fin (k + 1) → Field → SpatialSlice)
    (hX : ∀ i, Measurable (X i))
    (hiμ : iIndepFun X (μ : Measure Field)) (hiν : iIndepFun X (ν : Measure Field))
    (hfirst : (μ : Measure Field).map (initial ∘ X 0) = (ν : Measure Field).map (initial ∘ X 0))
    (hstep : ∀ (i : Fin k) (v : A → ℝ),
      (μ : Measure Field).map (wedgeGridStep hA v ∘ X i.succ) =
        (ν : Measure Field).map (wedgeGridStep hA v ∘ X i.succ)) :
    (μ : Measure Field).map (fun K => gridSliceScan hA initial (fun i => X i K)) =
      (ν : Measure Field).map (fun K => gridSliceScan hA initial (fun i => X i K)) := by
  induction k with
  | zero =>
    let constantHistory (v : A → ℝ) : Fin 1 → A → ℝ := fun _ => v
    have hr : Measurable constantHistory := Measurable.of_eval fun _ => measurable_id
    have heq : (fun K => gridSliceScan hA initial (fun i => X i K)) = constantHistory ∘ initial ∘ X 0 := by
      funext K i
      have hi : i = 0 := Fin.eq_of_val_eq (Nat.lt_one_iff.mp i.isLt)
      rw [hi]
      exact wedgeGridScan_zero hA _ _
    rw [heq, ← Measure.map_map hr (hini.comp (hX 0)), ← Measure.map_map hr (hini.comp (hX 0)),
      hfirst]
  | succ k ih =>
    let P (K : Field) := gridSliceScan hA initial (fun i : Fin (k + 1) => X i.castSucc K)
    let L := X (Fin.last (k + 1))
    let extend (p : (Fin (k + 1) → A → ℝ) × SpatialSlice) : Fin (k + 2) → A → ℝ :=
      Fin.lastCases (wedgeGridStep hA (p.1 (Fin.last k)) p.2) p.1
    have hP : Measurable P :=
      (measurable_gridSliceScan hA hini).comp (Measurable.of_eval fun i => hX i.castSucc)
    have hL : Measurable L := hX _
    have hlast : Measurable (fun p : (Fin (k + 1) → A → ℝ) × SpatialSlice =>
        (p.1 (Fin.last k), p.2)) :=
      ((measurable_pi_apply (Fin.last k)).comp measurable_fst).prodMk measurable_snd
    have happly : Measurable (fun p : (Fin (k + 1) → A → ℝ) × SpatialSlice =>
        wedgeGridStep hA (p.1 (Fin.last k)) p.2) :=
      (continuous_wedgeGridStep hA).measurable.comp hlast
    have hextend : Measurable extend := by
      apply Measurable.of_eval
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [extend, Fin.lastCases_last] using happly
      · simpa only [extend, Fin.lastCases_castSucc, Function.comp_def] using
          (measurable_pi_apply j).comp
            (measurable_fst : Measurable (Prod.fst : (Fin (k + 1) → A → ℝ) × SpatialSlice → _))
    have hscan : (fun K => gridSliceScan hA initial (fun i => X i K)) =
        fun K => extend (P K, L K) := by
      funext K i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [extend, Fin.lastCases_last, gridSliceScan]
        rw [← Fin.succ_last, wedgeGridScan_succ, wedgeGridScan_castSucc]
        rfl
      · simp only [extend, Fin.lastCases_castSucc, P, gridSliceScan, wedgeGridScan_castSucc]
        rfl
    have hpast : (μ : Measure Field).map P = (ν : Measure Field).map P :=
      ih (X ∘ Fin.castSucc) (fun i => hX i.castSucc)
        (hiμ.precomp (g := Fin.castSucc) (Fin.castSucc_injective _))
        (hiν.precomp (g := Fin.castSucc) (Fin.castSucc_injective _)) hfirst
        (fun i v => hstep i.castSucc v)
    rw [hscan]
    refine map_extend_grid_eq μ ν hP hL
      (indep_grid_prefix_last hA hini μ hX hiμ) (indep_grid_prefix_last hA hini ν hX hiν)
      hextend hpast ?_
    intro p
    let append (v : A → ℝ) : Fin (k + 2) → A → ℝ := Fin.lastCases v p
    have ha : Measurable append := by
      apply Measurable.of_eval
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [append, Fin.lastCases_last]
        exact measurable_id
      · simpa only [append, Fin.lastCases_castSucc] using
          (measurable_const : Measurable (fun _ : A → ℝ => p j))
    let update := wedgeGridStep hA (p (Fin.last k)) ∘ L
    have hu : Measurable update :=
      (continuous_wedgeGridStep hA).measurable.comp (measurable_const.prodMk hL)
    change (μ : Measure Field).map (append ∘ update) = (ν : Measure Field).map (append ∘ update)
    rw [← Measure.map_map ha hu, ← Measure.map_map ha hu]
    exact congrArg (Measure.map append) (hstep (Fin.last k) (p (Fin.last k)))

private theorem map_grid_profile_eq {A : Finset ℝ} (μ ν : FieldLaw)
    (hμ : IsDLLaw μ) (hν : IsDLLaw ν)
    (h : FiniteWedge) (s t : ℝ) (hst : s < t) :
    (μ : Measure Field).map (fun K (y : A) => evolveWedge K h s t hst y) =
      (ν : Measure Field).map (fun K (y : A) => evolveWedge K h s t hst y) := by
  let eval (f : C(ℝ, ℝ)) (y : A) : ℝ := f y
  have he : Measurable eval :=
    (continuous_pi fun y : A => continuous_eval_const (y : ℝ)).measurable
  have hp := (continuous_evolveWedgeProfile h s t hst).measurable
  have hlaw := congrArg ProbabilityMeasure.toMeasure
    (map_wedge_profile_eq_of_isDLLaw μ ν hμ hν h s t hst)
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map] at hlaw
  change (μ : Measure Field).map (eval ∘ evolveWedgeProfile h s t hst) =
    (ν : Measure Field).map (eval ∘ evolveWedgeProfile h s t hst)
  rw [← Measure.map_map he hp, ← Measure.map_map he hp, hlaw]

/-- Every intrinsic landscape law gives the same joint history on a finite grid. -/
theorem map_wedge_grid_history_eq_of_isDLLaw (μ ν : FieldLaw)
    (hμ : IsDLLaw μ) (hν : IsDLLaw ν)
    {A : Finset ℝ} (hA : A.Nonempty)
    {k : ℕ} (s : ℝ) (t : Fin (k + 1) → ℝ) (hst : s < t 0)
    (ht : StrictMono t) (h : FiniteWedge) :
    μ.map (wedgeGridHistory hA s t hst ht h) = ν.map (wedgeGridHistory hA s t hst ht h) := by
  let start : Fin (k + 1) → ℝ := Fin.cases s (fun j => t j.castSucc)
  have hstart : ∀ i, start i < t i := by
    intro i
    refine Fin.cases hst (fun j => ?_) i
    exact ht j.castSucc_lt_succ
  have hsep {i j : Fin (k + 1)} (hij : i < j) : t i ≤ start j := by
    revert hij
    refine Fin.cases (fun hi => (Fin.not_lt_zero _ hi).elim) (fun j hi => ?_) j
    exact ht.monotone (show i ≤ j.castSucc from Nat.le_of_lt_succ hi)
  have hdisj : Pairwise (fun i j => Disjoint (Ioo (start i) (t i)) (Ioo (start j) (t j))) := by
    have hordered {i j : Fin (k + 1)} (hij : i < j) :
        Disjoint (Ioo (start i) (t i)) (Ioo (start j) (t j)) :=
      Set.disjoint_left.mpr fun _ hx hy => (hx.2.trans_le (hsep hij)).not_gt hy.1
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hordered hlt
    · exact (hordered hgt).symm
  let X (i : Fin (k + 1)) := profileSlice (start i) (t i) (hstart i)
  have hX (i : Fin (k + 1)) : Measurable (X i) :=
    (continuous_profileSlice (start i) (t i) (hstart i)).measurable
  let initial (S : SpatialSlice) (y : A) : ℝ :=
    h.sites.attach.sup' (Finset.attach_nonempty_iff.mpr h.nonempty)
      (fun x => h.height x + S (x, y))
  have hini : Measurable initial := by
    apply Continuous.measurable
    apply continuous_pi
    intro y
    exact Continuous.finset_sup'_apply _ fun x _ =>
      continuous_const.add (continuous_eval_const (x.val, y.val))
  have hhistory : wedgeGridHistory hA s t hst ht h =
      fun K => gridSliceScan hA initial (fun i => X i K) := rfl
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, hhistory]
  refine map_gridSliceScan_eq hA μ ν hini X hX
    (iIndepFun_profileSlice_of_disjoint_interiors μ hμ.1 _ start t hstart hdisj)
    (iIndepFun_profileSlice_of_disjoint_interiors ν hν.1 _ start t hstart hdisj)
    (map_grid_profile_eq μ ν hμ hν h s (t 0) hst) ?_
  intro i v
  exact map_grid_profile_eq μ ν hμ hν ⟨A, hA, v⟩ (t i.castSucc) (t i.succ)
    (ht i.castSucc_lt_succ)

end FPPFluctuations.Landscape.Profiles
