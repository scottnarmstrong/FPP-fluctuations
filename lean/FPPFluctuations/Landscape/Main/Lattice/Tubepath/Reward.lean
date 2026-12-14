module

public import FPPFluctuations.Landscape.Main.Lattice.Tubepath.TubeGraph
public import FPPFluctuations.Landscape.Main.Lattice.Strip.Reward
public import FPPFluctuations.Frozen.Landscape.Defs.LocalIndices
public import CurvatureVariance.Statements.Weights.IsIIDWeights
import FPPFluctuations.Landscape.Main.Lattice.Point.Finiteness
import FPPFluctuations.Lattice.Strip.PassageTime
import FPPFluctuations.Lattice.Strip.Geometry
import CurvatureVariance.Infra.FPP.Walks
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith

/-! Restricted rewards use only the independent weights of the finite union of the tubes. -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open CurvatureVariance FPPLattice SimpleGraph Set MeasureTheory ProbabilityTheory
open CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal

/-- The normalized reward of an individual walk. -/
noncomputable def km4TubeWalkReward (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (w : Config 1) {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) : ℝ :=
  (tangentCost g θ (v - u) - (walkCost w p : ℝ)) /
    (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))

/-- The maximum reward over the simple paths of the tube. -/
noncomputable def km4TubeReward (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (w : Config 1) (u v : Vertex 1) (x R : ℝ) : ℝ :=
  ⨆ p : Km4TubePath u v (fun z => (latticeCoordinates n θ U z).1) x R,
    km4TubeWalkReward n g θ U w p.val

theorem km4_tube_reward_den_pos (n : ℕ+) (U : LatticeUnits) :
    0 < U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
  mul_pos U.height_pos (Real.rpow_pos_of_pos (by positivity) _)

theorem km4_tube_reward_path_finite (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (u v : Vertex 1) (x R : ℝ) :
    Finite (Km4TubePath u v (fun z => (latticeCoordinates n θ U z).1) x R) :=
  km4_tube_path_finite _ _ _ _ _ (km4_tube_vertices_finite _ _ θ _ _ _
    (mul_pos U.transverse_pos (Real.rpow_pos_of_pos (by positivity) _)))

theorem km4_tube_reward_le_strip (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (w : Config 1) (u v : Vertex 1) (x R : ℝ)
    (h : u.1 + 2 ≤ v.1)
    (hne : Nonempty (Km4TubePath u v (fun z => (latticeCoordinates n θ U z).1) x R)) :
    km4TubeReward n g θ U w u v x R ≤ stripReward n g θ U w u v h := by
  let _ := hne
  apply ciSup_le
  intro p
  apply div_le_div_of_nonneg_right _ (km4_tube_reward_den_pos n U).le
  apply sub_le_sub_left
  simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top
    (stripTime_le_walkCost _ _ w p.val p.property.2.1)

/-- If every escaping walk has strictly smaller reward than the unrestricted value,
the finite tube maximum equals the unrestricted strip reward. This uses the
infimum defining the strip time and works without an attainment hypothesis. -/
theorem km4_tube_reward_eq_of_escape_bound (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (w : Config 1) (u v : Vertex 1) (x R B : ℝ)
    (h : u.1 + 2 ≤ v.1)
    (hne : Nonempty (Km4TubePath u v (fun z => (latticeCoordinates n θ U z).1) x R))
    (hB : B < stripReward n g θ U w u v h)
    (hescape : ∀ (p : (latticeGraph 1).Walk u v), IsStripWalk u.1 v.1 p →
      (∃ z ∈ p.support, R < |(latticeCoordinates n θ U z).1 - x|) →
      km4TubeWalkReward n g θ U w p ≤ B) :
    km4TubeReward n g θ U w u v x R = stripReward n g θ U w u v h := by
  classical
  let f (z : Vertex 1) := (latticeCoordinates n θ U z).1
  let T := km4TubeReward n g θ U w u v x R
  let X := stripReward n g θ U w u v h
  let Q := U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  let c := tangentCost g θ (v - u)
  have hQ : 0 < Q := km4_tube_reward_den_pos n U
  have huv : u.1 ≤ v.1 := by omega
  have hfin := km4_strip_time_finite w u v h
  let _ := km4_tube_reward_path_finite n θ U u v x R
  refine le_antisymm (km4_tube_reward_le_strip n g θ U w u v x R h hne) ?_
  by_contra! hTX
  let b := max T B
  have hb : b < X := max_lt hTX hB
  have hw (p : (latticeGraph 1).Walk u v) (hp : IsStripWalk u.1 v.1 p) :
      km4TubeWalkReward n g θ U w p ≤ b := by
    by_cases he : ∃ z ∈ p.bypass.support, R < |f z - x|
    · have hcost : km4TubeWalkReward n g θ U w p ≤ km4TubeWalkReward n g θ U w p.bypass := by
        apply div_le_div_of_nonneg_right _ hQ.le
        exact sub_le_sub_left (by exact_mod_cast walkCost_bypass_le w p) _
      exact hcost.trans ((hescape p.bypass hp.bypass he).trans (le_max_right _ _))
    · have hs (z : Vertex 1) (hz : z ∈ p.bypass.support) :
          z ∈ km4TubeVertices u.1 v.1 f x R :=
        ⟨km4_tube_support_in_strip huv p.bypass hp.bypass z hz, le_of_not_gt (fun hz' => he ⟨z, hz, hz'⟩)⟩
      let q : Km4TubePath u v f x R := ⟨p.bypass, p.bypass_isPath, hp.bypass, hs⟩
      have hq : km4TubeWalkReward n g θ U w q.val ≤ T :=
        le_ciSup (finite_range (fun p : Km4TubePath u v f x R => km4TubeWalkReward n g θ U w p.val)).bddAbove q
      have hcost : km4TubeWalkReward n g θ U w p ≤ km4TubeWalkReward n g θ U w q.val := by
        apply div_le_div_of_nonneg_right _ hQ.le
        exact sub_le_sub_left (by exact_mod_cast walkCost_bypass_le w p) _
      exact hcost.trans (hq.trans (le_max_left _ _))
  have hb' : (stripTime u.1 v.1 w u v).toReal < c - b * Q := by
    have hh := (lt_div_iff₀ hQ).mp hb
    linarith only [hh]
  have hE : ENNReal.ofReal (c - b * Q) ≤ stripTime u.1 v.1 w u v := by
    refine le_iInf₂ fun p hp => ?_
    have hle := (div_le_iff₀ hQ).mp (hw p hp)
    have hle' : c - b * Q ≤ (walkCost w p : ℝ) := by linarith only [hle]
    simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle'
  have hnon : 0 ≤ c - b * Q := (ENNReal.toReal_nonneg.trans hb'.le)
  exact (not_lt_of_ge (by
    simpa only [ENNReal.toReal_ofReal hnon] using ENNReal.toReal_mono hfin.ne hE)) hb'

private noncomputable def km4_tube_midpoint (f : Vertex 1 → ℝ) (e : Edge 1) : ℝ :=
  Sym2.lift ⟨fun v w => (f v + f w) / 2, fun v w => by dsimp only; rw [add_comm]⟩ e.val

private theorem km4_tube_midpoint_mem (f : Vertex 1 → ℝ) (d : (latticeGraph 1).Dart)
    {x R : ℝ} (h₁ : |f d.fst - x| ≤ R) (h₂ : |f d.snd - x| ≤ R) :
    |km4_tube_midpoint f ⟨d.edge, d.edge_mem⟩ - x| ≤ R := by
  rw [km4_tube_midpoint]
  change |(f d.fst + f d.snd) / 2 - x| ≤ R
  obtain ⟨hl, hr⟩ := abs_le.mp h₁
  obtain ⟨hl', hr'⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith only [hl, hl'], by linarith only [hr, hr']⟩

private def km4_tube_dartEdge (d : (latticeGraph 1).Dart) : Edge 1 := ⟨d.edge, d.edge_mem⟩

private theorem km4_tube_list_sum_mono {α : Type*} (l : List α)
    (a b : α → ℝ) (h : ∀ i, a i ≤ b i) : (l.map a).sum ≤ (l.map b).sum := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => exact add_le_add (h i) ih

/-- A common finite vector of negative edge weights realizes all restricted rewards.
Each reward is monotone on its entire real input space. -/
theorem km4_tube_encode_rewards
    (F : Measure ℝ≥0) (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    {k : ℕ} (u v : Fin k → Vertex 1) (x : Fin k → ℝ) (R : ℝ)
    (hne : ∀ j, Nonempty (Km4TubePath (u j) (v j) (fun z => (latticeCoordinates n θ U z).1) (x j) R)) :
    ∃ (N : ℕ) (z : Fin N → ℝ) (W : Config 1 → Fin N → ℝ)
      (A : ∀ j : Fin k, (LocalIndices z (x j) R → ℝ) → ℝ),
      Measurable W ∧ iIndepFun (fun i w => W w i) P ∧
      (∀ j, Measurable (A j) ∧ Monotone (A j)) ∧
      ∀ w j, A j (fun i => W w i) = km4TubeReward n g θ U w (u j) (v j) (x j) R := by
  classical
  let f (z : Vertex 1) := (latticeCoordinates n θ U z).1
  let T (j : Fin k) := Km4TubePath (u j) (v j) f (x j) R
  let _ : ∀ j, Finite (T j) := fun j => km4_tube_reward_path_finite n θ U (u j) (v j) (x j) R
  let _ : ∀ j, Nonempty (T j) := hne
  let moves (s : Σ j, T j) : List ((latticeGraph 1).Dart) := s.2.val.darts
  let E : Set (Edge 1) := ⋃ s : Σ j, T j, {e | e ∈ (moves s).map km4_tube_dartEdge}
  have hE : E.Finite := Set.finite_iUnion fun s => (moves s |>.map km4_tube_dartEdge).finite_toSet
  let _ : Fintype E := hE.fintype
  let d := (Fintype.equivFin E).symm
  let z (i : Fin (Fintype.card E)) := km4_tube_midpoint f (d i).val
  let W (w : Config 1) (i : Fin (Fintype.card E)) := -(w (d i).val : ℝ)
  let index (j : Fin k) (p : T j) (a : {a // a ∈ p.val.darts}) : LocalIndices z (x j) R :=
    let ha : km4_tube_dartEdge a.val ∈ E :=
      mem_iUnion.mpr ⟨⟨j, p⟩, List.mem_map_of_mem a.property⟩
    ⟨d.symm ⟨km4_tube_dartEdge a.val, ha⟩, by
      change |km4_tube_midpoint f (d (d.symm ⟨_, ha⟩)).val - x j| ≤ R
      rw [Equiv.apply_symm_apply]
      exact km4_tube_midpoint_mem f a.val
        (p.property.2.2 _ (p.val.dart_fst_mem_support_of_mem_darts a.property)).2
        (p.property.2.2 _ (p.val.dart_snd_mem_support_of_mem_darts a.property)).2⟩
  let Q := U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  let H (j : Fin k) (p : T j) (s : LocalIndices z (x j) R → ℝ) :=
    (tangentCost g θ (v j - u j) + (p.val.darts.attach.map (fun a => s (index j p a))).sum) / Q
  let A (j : Fin k) (s : LocalIndices z (x j) R → ℝ) := ⨆ p : T j, H j p s
  refine ⟨_, z, W, A, measurable_pi_iff.mpr (fun i => (measurable_pi_apply (d i).val).coe_nnreal_real.neg),
    ?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun i => (d i).val) :=
      Subtype.val_injective.comp d.injective
    exact (hP.1.precomp hinj).comp (fun _ (z : ℝ≥0) => -(z : ℝ)) (fun _ => by fun_prop)
  · intro j
    constructor
    · refine Measurable.iSup fun p => (measurable_const.add ?_).div_const _
      have aux (l : List {a // a ∈ p.val.darts}) :
          Measurable (fun s : LocalIndices z (x j) R → ℝ => (l.map (fun a => s (index j p a))).sum) := by
        induction l with
        | nil => exact measurable_const
        | cons a l ih => exact (measurable_pi_apply (index j p a)).add ih
      exact aux _
    · intro s t hst
      exact ciSup_mono (finite_range _).bddAbove fun p =>
        div_le_div_of_nonneg_right (add_le_add_right (km4_tube_list_sum_mono _ _ _ fun a => hst _) _)
          (km4_tube_reward_den_pos n U).le
  · intro w j
    apply iSup_congr
    intro p
    have he (a : {a // a ∈ p.val.darts}) :
        W w (index j p a) = -(w (km4_tube_dartEdge a.val) : ℝ) := by
      dsimp only [W, index]
      rw [Equiv.apply_symm_apply]
    have hm : (p.val.darts.attach.map (fun a => W w (index j p a))).sum = -(walkCost w p.val : ℝ) := by
      simp only [he, walkCost, NNReal.coe_list_sum, List.map_map,
        Function.comp_def, List.sum_neg]
      have hmap := List.attach_map_val (l := p.val.darts)
        (f := fun a => -(w (km4_tube_dartEdge a) : ℝ))
      exact congrArg List.sum hmap
    simp only [H, hm, sub_eq_add_neg, km4TubeWalkReward, Q]

end FPPFluctuations.Landscape.Lattice
