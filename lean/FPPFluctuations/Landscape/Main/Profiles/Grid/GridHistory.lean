module

public import FPPFluctuations.Landscape.Main.Profiles.Grid.GridStep
public import FPPFluctuations.Landscape.Main.Profiles.Adjacent.Slice
import Mathlib.Topology.CompactOpen

/-! Indexed scan histories of finite-grid updates. -/

public section

open scoped Topology

namespace FPPFluctuations.Landscape.Profiles

open KPZDirectedLandscape

/-- All the grid vectors, starting with the profile at the first positive interval. -/
@[expose] noncomputable def wedgeGridHistory {A : Finset ℝ} (hA : A.Nonempty)
    {k : ℕ} (s : ℝ) (t : Fin (k + 1) → ℝ) (hst : s < t 0)
    (ht : StrictMono t) (h : FiniteWedge) (K : Field) : Fin (k + 1) → A → ℝ :=
  let states := List.ofFn fun j : Fin k =>
    profileSlice (t j.castSucc) (t j.succ) (ht (Fin.castSucc_lt_succ (i := j))) K
  let values := states.scanl (wedgeGridStep hA) (fun y => evolveWedge K h s (t 0) hst y)
  fun j => getElem values j.val (by simpa [values, states, List.length_scanl] using j.isLt)

/-- The scan of a tuple of slices from a given initial grid vector. -/
@[expose] noncomputable def wedgeGridScan {A : Finset ℝ} (hA : A.Nonempty)
    {k : ℕ} (v : A → ℝ) (S : Fin k → C(ℝ × ℝ, ℝ)) : Fin (k + 1) → A → ℝ :=
  fun i => getElem ((List.ofFn S).scanl (wedgeGridStep hA) v) i.val
    (by simpa only [List.length_scanl, List.length_ofFn] using i.isLt)

theorem wedgeGridScan_zero {A : Finset ℝ} (hA : A.Nonempty)
    {k : ℕ} (v : A → ℝ) (S : Fin k → C(ℝ × ℝ, ℝ)) :
    wedgeGridScan hA v S 0 = v := by
  exact List.getElem_scanl_zero

theorem wedgeGridScan_succ {A : Finset ℝ} (hA : A.Nonempty)
    {k : ℕ} (v : A → ℝ) (S : Fin k → C(ℝ × ℝ, ℝ)) (i : Fin k) :
    wedgeGridScan hA v S i.succ = wedgeGridStep hA (wedgeGridScan hA v S i.castSucc) (S i) := by
  unfold wedgeGridScan
  simp only [Fin.val_succ, List.getElem_succ_scanl, List.getElem_ofFn, Fin.val_castSucc]

theorem wedgeGridScan_castSucc {A : Finset ℝ} (hA : A.Nonempty)
    {k : ℕ} (v : A → ℝ) (S : Fin (k + 1) → C(ℝ × ℝ, ℝ)) (i : Fin (k + 1)) :
    wedgeGridScan hA v S i.castSucc = wedgeGridScan hA v (S ∘ Fin.castSucc) i := by
  simp only [wedgeGridScan, List.getElem_scanl, Fin.val_castSucc]
  rw [List.ofFn_succ_last (f := S), List.take_append_of_le_length]
  · rfl
  · simpa only [List.length_ofFn] using Nat.le_of_lt_succ i.isLt

theorem continuous_wedgeGridScan {A : Finset ℝ} (hA : A.Nonempty)
    (k : ℕ) :
    Continuous (fun p : (A → ℝ) × (Fin k → C(ℝ × ℝ, ℝ)) => wedgeGridScan hA p.1 p.2) := by
  induction k with
  | zero =>
    apply continuous_pi
    intro i
    have hi : i = 0 := Fin.eq_of_val_eq (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
    simpa only [wedgeGridScan_zero] using
      (continuous_fst : Continuous (Prod.fst : (A → ℝ) × (Fin 0 → C(ℝ × ℝ, ℝ)) → A → ℝ))
  | succ k ih =>
    have hprefix : Continuous (fun p : (A → ℝ) × (Fin (k + 1) → C(ℝ × ℝ, ℝ)) =>
        wedgeGridScan hA p.1 (p.2 ∘ Fin.castSucc)) :=
      ih.comp (continuous_fst.prodMk (continuous_pi fun i =>
        (continuous_apply i.castSucc).comp continuous_snd))
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [← Fin.succ_last, wedgeGridScan_succ, wedgeGridScan_castSucc]
      exact (continuous_wedgeGridStep hA).comp
        (((continuous_apply (Fin.last k)).comp hprefix).prodMk
          ((continuous_apply (Fin.last k)).comp continuous_snd))
    · simp only [wedgeGridScan_castSucc]
      exact (continuous_apply j).comp hprefix

theorem wedgeGridHistory_zero {A : Finset ℝ} (hA : A.Nonempty)
    {k : ℕ} (s : ℝ) (t : Fin (k + 1) → ℝ) (hst : s < t 0)
    (ht : StrictMono t) (h : FiniteWedge) (K : Field) :
    wedgeGridHistory hA s t hst ht h K 0 = fun y : A => evolveWedge K h s (t 0) hst y := by
  exact wedgeGridScan_zero hA _ _

theorem wedgeGridHistory_succ {A : Finset ℝ} (hA : A.Nonempty)
    {k : ℕ} (s : ℝ) (t : Fin (k + 1) → ℝ) (hst : s < t 0)
    (ht : StrictMono t) (h : FiniteWedge) (K : Field) (i : Fin k) :
    wedgeGridHistory hA s t hst ht h K i.succ =
      wedgeGridStep hA (wedgeGridHistory hA s t hst ht h K i.castSucc)
        (profileSlice (t i.castSucc) (t i.succ) (ht (Fin.castSucc_lt_succ (i := i))) K) := by
  exact wedgeGridScan_succ hA _ _ i

end FPPFluctuations.Landscape.Profiles
