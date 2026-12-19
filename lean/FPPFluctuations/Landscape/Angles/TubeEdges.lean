module

public import FPPFluctuations.Landscape.Main.Lattice.Tubepath.Reward
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Probability.Independence.Basic
import FPPFluctuations.Landscape.Angles.ChartChange

/-! The edges used by tube rewards, and independence of the tube rewards of two slope charts
whose center lines are far apart (landscape.tex, proof of Corollary 10.3, divergent case). -/

public section

namespace FPPFluctuations.Landscape.Angles

open CurvatureVariance FPPLattice SimpleGraph Set MeasureTheory ProbabilityTheory
open FPPFluctuations.Landscape.Lattice
open scoped ENNReal NNReal

/-- The edges whose endpoints have transverse coordinate at most `R` in the chart and rescaled
time at least `δ` in absolute value. -/
@[expose] def anglesTubeEdges (n : ℕ+) (θ : Slope) (U : LatticeUnits) (R δ : ℝ) : Set (Edge 1) :=
  {e | ∀ z ∈ (e : Sym2 (Vertex 1)), |(latticeCoordinates n θ U z).1| ≤ R ∧
    δ ≤ |(latticeCoordinates n θ U z).2|}

/-- Away from time zero the two tube regions are disjoint once the scaled angle is large. -/
theorem angles_tubeEdges_disjoint (n : ℕ+) (θ θ' : Slope) (U U' : LatticeUnits) {R R' δ : ℝ}
    (h : R + U'.transverse / U.transverse * R' <
      |((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((θ' : ℝ) - θ) / U.transverse| * δ) :
    Disjoint (anglesTubeEdges n θ U R δ) (anglesTubeEdges n θ' U' R' δ) := by
  rw [Set.disjoint_left]
  rintro ⟨e, _⟩ h₁ h₂
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨hx, _⟩ := h₁ a (Sym2.mem_mk_left a b)
    obtain ⟨hx', ht⟩ := h₂ a (Sym2.mem_mk_left a b)
    have heq := angles_coordinate_change n θ θ' U U' a
    set q := U'.transverse / U.transverse
    set c := ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((θ' : ℝ) - θ) / U.transverse
    have hq : 0 ≤ q := (div_pos U'.transverse_pos U.transverse_pos).le
    have hc : c * (latticeCoordinates n θ' U' a).2 =
        (latticeCoordinates n θ U a).1 - q * (latticeCoordinates n θ' U' a).1 := by
      linarith only [heq]
    have hb := abs_sub (latticeCoordinates n θ U a).1 (q * (latticeCoordinates n θ' U' a).1)
    rw [← hc, abs_mul, abs_mul, abs_of_nonneg hq] at hb
    have h₃ := mul_le_mul_of_nonneg_left hx' hq
    have h₄ := mul_le_mul_of_nonneg_left ht (abs_nonneg c)
    linarith only [h, hb, h₃, h₄, hx]

/-- The information carried by the weights of a set of edges. -/
abbrev anglesEdgeInfo (E : Set (Edge 1)) : MeasurableSpace (Config 1) :=
  ⨆ e ∈ E, (inferInstance : MeasurableSpace ℝ≥0).comap (fun w : Config 1 => w e)

private theorem angles_measurable_weight {E : Set (Edge 1)} {e : Edge 1} (he : e ∈ E) :
    Measurable[anglesEdgeInfo E] (fun w : Config 1 => w e) :=
  (comap_measurable _).mono
    (le_iSup₂ (f := fun (e : Edge 1) (_ : e ∈ E) =>
      (inferInstance : MeasurableSpace ℝ≥0).comap (fun w : Config 1 => w e)) e he) le_rfl

/-- The tube reward is a function of the weights of the edges in the tube region. -/
theorem angles_measurable_tubeReward (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (u v : Vertex 1) (x R δ R' : ℝ) (hR : |x| + R ≤ R')
    (htime : ∀ z : Vertex 1, InStrip u.1 v.1 z → δ ≤ |(latticeCoordinates n θ U z).2|) :
    Measurable[anglesEdgeInfo (anglesTubeEdges n θ U R' δ)]
      (fun w => km4TubeReward n g θ U w u v x R) := by
  let m := anglesEdgeInfo (anglesTubeEdges n θ U R' δ)
  let : Finite (Km4TubePath u v (fun z => (latticeCoordinates n θ U z).1) x R) :=
    km4_tube_reward_path_finite n θ U u v x R
  refine Measurable.iSup fun p => ?_
  have hvertex (z : Vertex 1) (hz : z ∈ p.val.support) :
      |(latticeCoordinates n θ U z).1| ≤ R' ∧ δ ≤ |(latticeCoordinates n θ U z).2| := by
    obtain ⟨hs, hx⟩ := p.property.2.2 z hz
    refine ⟨?_, htime z hs⟩
    have := abs_sub_abs_le_abs_sub (latticeCoordinates n θ U z).1 x
    linarith only [this, hx, hR]
  have hcost : Measurable[m] (fun w : Config 1 => walkCost w p.val) := by
    unfold walkCost
    have aux (l : List (latticeGraph 1).Dart) (hl : ∀ d ∈ l, d ∈ p.val.darts) :
        Measurable[m] (fun w : Config 1 =>
          (l.map (fun d => w ⟨d.edge, d.edge_mem⟩)).sum) := by
      induction l with
      | nil => exact @measurable_const _ _ _ m _
      | cons d l ih =>
        have hd := hl d List.mem_cons_self
        have he : (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ anglesTubeEdges n θ U R' δ := by
          intro z hz
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact hvertex _ (p.val.dart_fst_mem_support_of_mem_darts hd)
          · exact hvertex _ (p.val.dart_snd_mem_support_of_mem_darts hd)
        have h₁ := angles_measurable_weight he
        have h₂ := ih fun d hd => hl d (List.mem_cons_of_mem _ hd)
        simp only [List.map_cons, List.sum_cons]
        exact Measurable.add h₁ h₂
    exact aux _ fun _ h => h
  have h₁ : Measurable[m] (fun w : Config 1 => (walkCost w p.val : ℝ)) :=
    measurable_coe_nnreal_real.comp hcost
  exact (h₁.const_sub _).div_const _

/-- Families of random variables carried by disjoint sets of edges are independent. -/
theorem angles_indep_of_disjoint_edges {F : Measure ℝ≥0} {P : Measure (Config 1)}
    (hP : IsIIDWeights P F) {E E' : Set (Edge 1)} (hE : Disjoint E E')
    {ι ι' : Type*} {X : Config 1 → ι → ℝ} {Y : Config 1 → ι' → ℝ}
    (hX : ∀ i, Measurable[anglesEdgeInfo E] (fun w => X w i))
    (hY : ∀ i, Measurable[anglesEdgeInfo E'] (fun w => Y w i)) : IndepFun X Y P := by
  have h : Indep (anglesEdgeInfo E) (anglesEdgeInfo E') P :=
    indep_iSup_of_disjoint (fun e => (measurable_pi_apply e).comap_le) hP.1 hE
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right h
    (@measurable_pi_iff _ _ _ (anglesEdgeInfo E') _ _ |>.mpr hY).comap_le)
    (@measurable_pi_iff _ _ _ (anglesEdgeInfo E) _ _ |>.mpr hX).comap_le

end FPPFluctuations.Landscape.Angles

end
