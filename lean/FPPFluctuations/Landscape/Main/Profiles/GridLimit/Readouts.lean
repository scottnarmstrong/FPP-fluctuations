module

public import FPPFluctuations.Landscape.Main.Profiles.Grid.GridHistory
public import KPZDirectedLandscape.Frozen.Defs.MetricComposition
import Mathlib.Topology.Closure
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Basic

/-!
# Continuum readouts from increasing finite grids

Metric composition bounds every grid-restricted join from above. Its
least-upper-bound property and spatial continuity supply near-optimal joins
in the dense union of grids. See landscape.tex lines 176–184, 225–229,
and 736–741.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Profiles

open KPZDirectedLandscape

private theorem grid_join_le_evolveWedge
    (K : Field) (h : FiniteWedge) {s u t : ℝ} (hsu : s < u) (hut : u < t)
    {z y : ℝ}
    (hcomp : ∀ x : ℝ, IsLUB (range fun w =>
      fieldAt K s u hsu x w + fieldAt K u t hut w y)
      (fieldAt K s t (hsu.trans hut) x y)) :
    evolveWedge K h s u hsu z + fieldAt K u t hut z y ≤
      evolveWedge K h s t (hsu.trans hut) y := by
  apply le_sub_iff_add_le.mp
  unfold evolveWedge
  refine (Finset.sup'_le_iff _ _).mpr fun x hx => le_sub_iff_add_le.mpr ?_
  calc
    (h.height x + fieldAt K s u hsu x z) + fieldAt K u t hut z y =
        h.height x + (fieldAt K s u hsu x z + fieldAt K u t hut z y) :=
      add_assoc _ _ _
    _ ≤ h.height x + fieldAt K s t (hsu.trans hut) x y :=
      add_le_add le_rfl ((hcomp x).1 (mem_range_self z))
    _ ≤ _ := Finset.le_sup' (fun x : h.sites => h.height x +
      fieldAt K s t (hsu.trans hut) x y) hx

private theorem exists_grid_join_above
    (K : Field) (h : FiniteWedge) {s u t : ℝ} (hsu : s < u) (hut : u < t)
    {y a : ℝ}
    (hcomp : ∀ x : ℝ, IsLUB (range fun w =>
      fieldAt K s u hsu x w + fieldAt K u t hut w y)
      (fieldAt K s t (hsu.trans hut) x y))
    {D : Set ℝ} (hdense : Dense D)
    (ha : a < evolveWedge K h s t (hsu.trans hut) y) :
    ∃ z ∈ D, a - fieldAt K u t hut z y < evolveWedge K h s u hsu z := by
  obtain ⟨x, hx, hmax⟩ :=
    Finset.exists_mem_eq_sup' (Finset.attach_nonempty_iff.mpr h.nonempty)
      (fun x : h.sites => h.height x + fieldAt K s t (hsu.trans hut) x y)
  unfold evolveWedge at ha
  rw [hmax] at ha
  have ha' : a - h.height x < fieldAt K s t (hsu.trans hut) x y :=
    sub_lt_iff_lt_add.mpr (by rwa [add_comm])
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (lt_isLUB_iff (hcomp x)).mp ha'
  have hleft : Continuous (fun w : ℝ => fieldAt K s u hsu x w) :=
    (profileSlice s u hsu K).continuous.comp (continuous_const.prodMk continuous_id)
  have hright : Continuous (fun w : ℝ => fieldAt K u t hut w y) :=
    (profileSlice u t hut K).continuous.comp (continuous_id.prodMk continuous_const)
  -- The strict margin persists on an open set meeting the dense union.
  obtain ⟨w, hwD, hw⟩ := hdense.exists_mem_open
    (isOpen_lt continuous_const (hleft.add hright)) ⟨z, hz⟩
  have hw' : a - h.height x < fieldAt K s u hsu x w + fieldAt K u t hut w y := hw
  refine ⟨w, hwD, sub_lt_iff_lt_add.mpr ?_⟩
  calc
    a < (fieldAt K s u hsu x w + fieldAt K u t hut w y) + h.height x :=
      sub_lt_iff_lt_add.mp hw'
    _ = (h.height x + fieldAt K s u hsu x w) + fieldAt K u t hut w y := by
      rw [add_comm _ (h.height x), add_assoc]
    _ ≤ evolveWedge K h s u hsu w + fieldAt K u t hut w y :=
      add_le_add
        (Finset.le_sup' (fun x : h.sites => h.height x + fieldAt K s u hsu x w) hx) le_rfl

section

variable {K : Field}
  (hcomp : ∀ (s u t x y : ℝ) (hsu : s < u) (hut : u < t),
    IsLUB (range fun z => fieldAt K s u hsu x z + fieldAt K u t hut z y)
      (fieldAt K s t (hsu.trans hut) x y))
variable {k : ℕ} (s : ℝ) (t : Fin (k + 1) → ℝ) (hst : s < t 0)
  (ht : StrictMono t) (h : FiniteWedge)

include hcomp in
private theorem wedgeGridHistory_le_evolveWedge {A : Finset ℝ} (hA : A.Nonempty) :
    ∀ (j : Fin (k + 1)) (y : A),
      wedgeGridHistory hA s t hst ht h K j y ≤
        evolveWedge K h s (t j) (hst.trans_le (ht.monotone (Fin.zero_le j))) y := by
  intro j
  induction j using Fin.induction with
  | zero =>
    intro y
    rw [wedgeGridHistory_zero]
  | succ j ih =>
    intro y
    rw [wedgeGridHistory_succ]
    unfold wedgeGridStep
    refine (Finset.sup'_le_iff _ _).mpr fun z _ => ?_
    have hsu := hst.trans_le (ht.monotone (Fin.zero_le j.castSucc))
    have hut := ht (Fin.castSucc_lt_succ (i := j))
    calc
      _ ≤ evolveWedge K h s (t j.castSucc) hsu z + fieldAt K _ _ hut z y :=
        add_le_add (ih z) le_rfl
      _ ≤ _ := grid_join_le_evolveWedge K h hsu hut
        (fun x => hcomp s (t j.castSucc) (t j.succ) x y hsu hut)

include hcomp in
private theorem eventually_lt_wedgeGridHistory
    (A : ℕ → Finset ℝ) (hne : ∀ n, (A n).Nonempty) (hmono : Monotone A)
    (hdense : Dense (⋃ n, (A n : Set ℝ))) :
    ∀ (j : Fin (k + 1)) (y : ℝ), y ∈ (⋃ n, (A n : Set ℝ)) →
      ∀ a < evolveWedge K h s (t j) (hst.trans_le (ht.monotone (Fin.zero_le j))) y,
        ∀ᶠ n in atTop, ∃ hy : y ∈ A n, a < wedgeGridHistory (hne n) s t hst ht h K j ⟨y, hy⟩ := by
  intro j
  induction j using Fin.induction with
  | zero =>
    intro y hy a ha
    obtain ⟨N, hyN⟩ := mem_iUnion.mp hy
    filter_upwards [eventually_ge_atTop N] with n hn
    refine ⟨hmono hn hyN, ?_⟩
    rw [wedgeGridHistory_zero]
    exact ha
  | succ j ih =>
    intro y hy a ha
    have hsu := hst.trans_le (ht.monotone (Fin.zero_le j.castSucc))
    have hut := ht (Fin.castSucc_lt_succ (i := j))
    obtain ⟨z, hz, haz⟩ := exists_grid_join_above K h hsu hut
      (fun x => hcomp s (t j.castSucc) (t j.succ) x y hsu hut) hdense ha
    obtain ⟨N, hyN⟩ := mem_iUnion.mp hy
    filter_upwards [eventually_ge_atTop N, ih z hz _ haz] with n hn hzn
    obtain ⟨hzA, hprev⟩ := hzn
    refine ⟨hmono hn hyN, ?_⟩
    rw [wedgeGridHistory_succ]
    unfold wedgeGridStep
    exact (sub_lt_iff_lt_add.mp hprev).trans_le (Finset.le_sup'
      (fun w : A n => wedgeGridHistory (hne n) s t hst ht h K j.castSucc w +
        fieldAt K (t j.castSucc) (t j.succ) hut w y)
      (Finset.mem_attach (A n) ⟨z, hzA⟩))

end

/-- Increasing finite joins with dense union recover the joint evaluation
of the continuum finite-wedge profiles at the prescribed observations. -/
theorem tendsto_wedge_grid_readouts_of_metric_composition
    (μ : FieldLaw) (hcomp : metric_composition μ)
    {k : ℕ} (s : ℝ) (t : Fin (k + 1) → ℝ) (hst : s < t 0)
    (ht : StrictMono t) (h : FiniteWedge)
    (A : ℕ → Finset ℝ) (hne : ∀ n, (A n).Nonempty) (hmono : Monotone A)
    (hdense : Dense (⋃ n, (A n : Set ℝ)))
    {m : ℕ} (y : Fin m → ℝ) (hy : ∀ n i, y i ∈ A n) :
    ∀ᵐ K ∂(μ : Measure Field),
      Tendsto (fun n (j : Fin (k + 1)) (i : Fin m) =>
        wedgeGridHistory (hne n) s t hst ht h K j ⟨y i, hy n i⟩) atTop
        (𝓝 (fun (j : Fin (k + 1)) (i : Fin m) =>
          evolveWedge K h s (t j) (hst.trans_le (ht.monotone (Fin.zero_le j))) (y i))) := by
  filter_upwards [hcomp] with K hK
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    have hyD : y i ∈ (⋃ n, (A n : Set ℝ)) := mem_iUnion.mpr ⟨0, hy 0 i⟩
    filter_upwards [eventually_lt_wedgeGridHistory hK s t hst ht h A hne hmono hdense
      j (y i) hyD a ha] with n hn
    obtain ⟨_, hlt⟩ := hn
    exact hlt
  · intro a ha
    exact Eventually.of_forall fun n =>
      (wedgeGridHistory_le_evolveWedge hK s t hst ht h (hne n) j ⟨y i, hy n i⟩).trans_lt ha

end FPPFluctuations.Landscape.Profiles
