module

public import FPPFluctuations.Landscape.NearGeodesics.Walks
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import FPPFluctuations.Curvature.Found.Useful.Defs
import CurvatureVariance.Infra.FPP.Model
import FPPFluctuations.Curvature.Found.Useful.Basic
import FPPFluctuations.Lattice.CorChart.Geodesic
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid

/-! Measurability of the near-geodesic set and of the trace of a selection, almost sure
finiteness of the set of visits, and existence of minimizers (landscape.tex line 1111). -/

public section

open MeasureTheory Filter Set TopologicalSpace CurvatureVariance CurvatureVariance.Infra.FPP
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.NearGeodesics

open FPPFluctuations.Landscape.Lattice FPPCurvature FPPLattice

theorem measurableSet_isNearGeodesic (n : ℕ+) (U : LatticeUnits) {u v : Vertex 1} (ε : ℝ)
    (p : (latticeGraph 1).Walk u v) : MeasurableSet {w | IsNearGeodesic n U w ε p} := by
  unfold IsNearGeodesic
  exact measurableSet_le (measurable_walkCost_real p)
    ((measurable_passageTime_real u v).add_const _)

theorem measurable_nearVisits (n : ℕ+) (U : LatticeUnits) (u v : Vertex 1) (ε : ℝ) :
    Measurable fun w => nearVisits n U w u v ε := by
  refine measurable_set_iff.2 fun z => measurableSet_setOfPred.1 ?_
  have h : {w | z ∈ nearVisits n U w u v ε} = ⋃ p : (latticeGraph 1).Walk u v,
      {w | IsNearGeodesic n U w ε p} ∩ {_w | z ∈ p.support} := by
    ext w
    simp [nearVisits]
  rw [h]
  exact MeasurableSet.iUnion fun p =>
    (measurableSet_isNearGeodesic n U ε p).inter (MeasurableSet.const _)

theorem coordinates_injective (n : ℕ+) (θ : Slope) (U : LatticeUnits) :
    Function.Injective (latticeCoordinates n θ U) := by
  intro u v h
  have hn : 0 < ((n : ℕ) : ℝ) := by positivity
  have ha : 0 < U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3) :=
    mul_pos U.transverse_pos (Real.rpow_pos_of_pos hn _)
  simp only [latticeCoordinates, Prod.mk.injEq, div_left_inj' hn.ne', div_left_inj' ha.ne',
    Int.cast_inj] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [h₂, sub_left_inj, Int.cast_inj] at h₁
  refine Prod.ext h₂ (funext fun j => ?_)
  rw [Subsingleton.elim j 0]
  exact h₁

theorem coordinates_image_visits (n : ℕ+) (θ : Slope) (U : LatticeUnits) (w : Config 1)
    (u v : Vertex 1) (ε : ℝ) : {q | ∃ p : (latticeGraph 1).Walk u v, IsNearGeodesic n U w ε p ∧
      ∃ z ∈ p.support, latticeCoordinates n θ U z = q} =
      latticeCoordinates n θ U '' nearVisits n U w u v ε := by
  ext q
  constructor
  · rintro ⟨p, hp, z, hz, rfl⟩
    exact ⟨z, ⟨p, hp, hz⟩, rfl⟩
  · rintro ⟨z, ⟨p, hp, hz⟩, rfl⟩
    exact ⟨p, hp, z, hz, rfl⟩

/-- When finite and nonempty, `G_n` is the scaled set of visits. -/
theorem coe_nearGeodesicSet (n : ℕ+) (θ : Slope) (U : LatticeUnits) (w : Config 1)
    (u v : Vertex 1) (ε : ℝ) (hf : (nearVisits n U w u v ε).Finite)
    (hne : (nearVisits n U w u v ε).Nonempty) :
    (nearGeodesicSet n θ U w u v ε : Set (ℝ × ℝ)) =
      latticeCoordinates n θ U '' nearVisits n U w u v ε := by
  classical
  have h := coordinates_image_visits n θ U w u v ε
  unfold nearGeodesicSet
  dsimp only
  rw [dite_eq_left (by rw [h]; exact ⟨hf.image _, hne.image _⟩)]
  exact h

/-- Off the finite nonempty sets of visits the near-geodesic set is constant. -/
theorem nearGeodesicSet_of_not {n : ℕ+} {θ : Slope} {U : LatticeUnits} {w : Config 1}
    {u v : Vertex 1} {ε : ℝ}
    (h : ¬ ((nearVisits n U w u v ε).Finite ∧ (nearVisits n U w u v ε).Nonempty)) :
    nearGeodesicSet n θ U w u v ε =
      ⟨⟨{(0, 0)}, isCompact_singleton⟩, singleton_nonempty _⟩ := by
  classical
  unfold nearGeodesicSet
  dsimp only
  rw [dite_eq_right]
  rw [coordinates_image_visits]
  exact fun hf => h ⟨Finite.of_finite_image hf.1 (coordinates_injective n θ U).injOn,
    hf.2.of_image⟩

/-- The near-geodesic set depends on the configuration through the set of visits. -/
theorem nearGeodesicSet_congr {n : ℕ+} {θ : Slope} {U : LatticeUnits} {w w' : Config 1}
    {u v : Vertex 1} {ε : ℝ} (h : nearVisits n U w u v ε = nearVisits n U w' u v ε) :
    nearGeodesicSet n θ U w u v ε = nearGeodesicSet n θ U w' u v ε := by
  by_cases hf : (nearVisits n U w u v ε).Finite ∧ (nearVisits n U w u v ε).Nonempty
  · refine SetLike.coe_injective ?_
    rw [coe_nearGeodesicSet n θ U w u v ε hf.1 hf.2,
      coe_nearGeodesicSet n θ U w' u v ε (h ▸ hf.1) (h ▸ hf.2), h]
  · rw [nearGeodesicSet_of_not hf, nearGeodesicSet_of_not (by rwa [← h])]

theorem measurable_nearGeodesicSet (n : ℕ+) (θ : Slope) (U : LatticeUnits) (u v : Vertex 1)
    (ε : ℝ) : Measurable fun w => nearGeodesicSet n θ U w u v ε := by
  have hV := measurable_nearVisits n U u v ε
  have hcount : {S : Set (Vertex 1) | S.Finite}.Countable := by
    simpa using countable_ofPred_finite_subset (countable_univ (α := Vertex 1))
  intro B _
  let D : Set (Set (Vertex 1)) := {S | S.Finite ∧ ∃ w, nearVisits n U w u v ε = S ∧
    nearGeodesicSet n θ U w u v ε ∈ B}
  have hD : D.Countable := hcount.mono fun S hS => hS.1
  have hset : (fun w => nearGeodesicSet n θ U w u v ε) ⁻¹' B =
      (fun w => nearVisits n U w u v ε) ⁻¹' D ∪
        ((fun w => nearVisits n U w u v ε) ⁻¹' {S : Set (Vertex 1) | S.Finite}ᶜ ∩
          {_w | (⟨⟨{(0, 0)}, isCompact_singleton⟩, singleton_nonempty _⟩ :
            NonemptyCompacts (ℝ × ℝ)) ∈ B}) := by
    ext w
    by_cases hf : (nearVisits n U w u v ε).Finite
    · constructor
      · exact fun h => Or.inl ⟨hf, w, rfl, h⟩
      · rintro (⟨-, w', hw', h⟩ | h)
        · change nearGeodesicSet n θ U w u v ε ∈ B
          rwa [nearGeodesicSet_congr hw'.symm]
        · exact absurd hf h.1
    · constructor
      · refine fun h => Or.inr ⟨hf, ?_⟩
        rw [mem_preimage, nearGeodesicSet_of_not fun h => hf h.1] at h
        exact h
      · rintro (h | h)
        · exact absurd h.1 hf
        · change nearGeodesicSet n θ U w u v ε ∈ B
          rw [nearGeodesicSet_of_not fun h => hf h.1]
          exact h.2
  rw [hset]
  exact (hV hD.measurableSet).union
    ((hV hcount.measurableSet.compl).inter (MeasurableSet.const _))

/-- Any function of a selection with measurable fibres is measurable. -/
theorem measurable_comp_selection {α : Type*} [MeasurableSpace α] {u v : Vertex 1}
    {sel : Config 1 → (latticeGraph 1).Walk u v} (h : ∀ p, MeasurableSet {w | sel w = p})
    (f : (latticeGraph 1).Walk u v → α) : Measurable fun w => f (sel w) := by
  let _ : MeasurableSpace ((latticeGraph 1).Walk u v) := ⊤
  exact (measurable_from_top (f := f)).comp (measurable_to_countable' fun p => h p)

/-- Almost surely the set of visits is finite for every pair, scale and tolerance, and the
passage times are attained. -/
theorem ae_finite_visits (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hU : UsefulLaw F) (hP : IsIIDWeights P F) :
    ∀ᵐ w ∂P, ∀ (n : ℕ+) (U : LatticeUnits) (u v : Vertex 1) (ε : ℝ),
      (nearVisits n U w u v ε).Finite ∧
        (0 ≤ ε → ∃ p : (latticeGraph 1).Walk u v, IsNearGeodesic n U w ε p) := by
  filter_upwards [ae_cor_cost_ball_finite_and_timeIn_attained F hU.assumptionW.2 P hP,
    km4_compose_ae_attainment F P hU hP] with w hfin hatt n U u v ε
  constructor
  · refine (hfin.1 u (passageTime w u v + ε * U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3))).subset ?_
    rintro z ⟨p, hp, hz⟩
    exact le_trans (by exact_mod_cast passageTime_le_of_mem hz true) hp
  · intro hε
    obtain ⟨p, hp⟩ := hatt u v
    refine ⟨p, ?_⟩
    unfold IsNearGeodesic
    rw [hp]
    have := mul_nonneg (mul_nonneg hε U.height_pos.le)
      (Real.rpow_nonneg (Nat.cast_nonneg (n : ℕ)) ((1 : ℝ) / 3))
    linarith only [this]

end FPPFluctuations.Landscape.NearGeodesics

end
