module

public import FPPFluctuations.Landscape.Main.Single.Action.Actions
import FPPFluctuations.Landscape.Main.Single.Graph.DenseGraph

/-! Increasing finite-wedge exhaustion of a parabolic barrier (landscape.tex, line 384). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- An increasing sequence of finite wedges recovers all continuous-test suprema. -/
theorem exists_wedgeBarrier_graph_exhaustion (h : Barrier) (hh : parabolic_barrier h) :
    ∃ f : ℕ → FiniteWedge,
      Monotone (fun n => wedgeBarrier (f n)) ∧
      (∀ n, wedgeBarrier (f n) ≤ h) ∧
      ∀ g : C(ℝ, ℝ), (⨆ n : ℕ, ⨆ x : ℝ, wedgeBarrier (f n) x + (g x : EReal)) =
        ⨆ x : ℝ, h x + (g x : EReal) := by
  classical
  obtain ⟨_, ⟨x₀, r₀, h₀⟩, M, b, _, hupper⟩ := hh
  obtain ⟨p, hp, htest⟩ := exists_wedge_finite_graph_samples h x₀ r₀ h₀
  let sites (n : ℕ) : Finset ℝ :=
    insert x₀ ((Finset.range n).image (fun i => (p i).1))
  -- Each sampled site takes its height from the original graph, even if sampled repeatedly.
  let f (n : ℕ) : FiniteWedge :=
    ⟨sites n, ⟨x₀, Finset.mem_insert_self _ _⟩, fun x => (h x).toReal⟩
  have hsites : Monotone sites := fun _ _ hmn =>
    Finset.insert_subset_insert x₀ (Finset.image_subset_image (Finset.range_mono hmn))
  have hfinite {n : ℕ} {x : ℝ} (hx : x ∈ sites n) : ∃ r : ℝ, h x = (r : EReal) := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨r₀, h₀⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(p i).2, hp i⟩
  have hmem {n : ℕ} {x : ℝ} (hx : x ∈ sites n) : wedgeBarrier (f n) x = h x := by
    obtain ⟨r, hr⟩ := hfinite hx
    rw [wedgeBarrier, dite_eq_left (show x ∈ (f n).sites from hx)]
    change ((h x).toReal : EReal) = h x
    rw [hr, EReal.toReal_coe]
  have hmiss {n : ℕ} {x : ℝ} (hx : x ∉ sites n) : wedgeBarrier (f n) x = ⊥ := by
    rw [wedgeBarrier, dite_eq_right (show x ∉ (f n).sites from hx)]
  have hwle (n : ℕ) : wedgeBarrier (f n) ≤ h := by
    intro x
    by_cases hx : x ∈ sites n
    · rw [hmem hx]
    · rw [hmiss hx]
      exact bot_le
  refine ⟨f, ?_, hwle, ?_⟩
  · intro m n hmn x
    change wedgeBarrier (f m) x ≤ wedgeBarrier (f n) x
    by_cases hx : x ∈ sites m
    · rw [hmem hx, hmem (hsites hmn hx)]
    · rw [hmiss hx]
      exact bot_le
  · intro g
    apply le_antisymm
    · refine iSup_le fun n => iSup_le fun x => ?_
      calc
        wedgeBarrier (f n) x + (g x : EReal) ≤ h x + (g x : EReal) :=
          add_le_add (hwle n x) le_rfl
        _ ≤ ⨆ y : ℝ, h y + (g y : EReal) :=
          le_iSup (fun y : ℝ => h y + (g y : EReal)) x
    · let u : EReal := ⨆ n : ℕ, ⨆ x : ℝ, wedgeBarrier (f n) x + (g x : EReal)
      have hsamples (i : ℕ) : (((p i).2 + g (p i).1 : ℝ) : EReal) ≤ u := by
        have hx : (p i).1 ∈ sites (i + 1) :=
          Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i, Finset.self_mem_range_succ i, rfl⟩)
        rw [EReal.coe_add, ← hp i, ← hmem hx]
        exact (le_iSup (fun x : ℝ => wedgeBarrier (f (i + 1)) x + (g x : EReal))
          (p i).1).trans (le_iSup (fun n : ℕ => ⨆ x : ℝ,
            wedgeBarrier (f n) x + (g x : EReal)) (i + 1))
      refine iSup_le fun x => ?_
      by_cases hx : h x = ⊥
      · rw [hx, EReal.bot_add]
        exact bot_le
      · have htop : h x ≠ ⊤ := fun ht =>
          EReal.coe_ne_top (M - b * x ^ 2) (top_le_iff.mp (ht ▸ hupper x))
        have hr : h x = ((h x).toReal : EReal) := (EReal.coe_toReal htop hx).symm
        calc
          h x + (g x : EReal) = (((h x).toReal + g x : ℝ) : EReal) := by
            rw [EReal.coe_add, ← hr]
          _ ≤ u := htest g u hsamples x (h x).toReal hr

end FPPFluctuations.Landscape.Single

end
