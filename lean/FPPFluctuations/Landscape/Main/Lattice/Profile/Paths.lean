module

public import FPPFluctuations.Frozen.Landscape.Defs.TiltedStripProfile
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import FPPFluctuations.Lattice.CorContact.Defs
public import FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import FPPFluctuations.Lattice.CorChart.PassageTime
import FPPFluctuations.Lattice.IntCells.Geometry
import KPZDirectedLandscape.FieldProbability.Evaluation.DenseBorel

/-! The attained profile locus and its measurable continuous interpolants
(landscape.tex lines 783–787). -/

public section

open MeasureTheory Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP (measurable_walkCost)
open KPZDirectedLandscape
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

/-- Configurations with an attained real tilted minimum at every integer start. -/
@[expose] def flatProfileLocus (N : ℕ+) (q : ℝ) : Set (Config 1) :=
  {w | ∀ i : ℤ, has_tilted_strip_minimum N q i w}

/-- The linear interpolation of all integer-start minima. -/
@[expose] noncomputable def flatProfilePath (N : ℕ+) (q : ℝ) (w : flatProfileLocus N q) :
    C(ℝ, ℝ) :=
  let f := fun i : ℤ => tiltedStripProfile N q i ⟨w.1, w.2 i⟩
  ⟨linInterp f, continuous_linInterp f⟩

/-- The interpolated profile anchored at `j` in positive spatial and height units. -/
@[expose] noncomputable def anchoredFlatPath (N : ℕ+) (q : ℝ) (j : ℤ) (a b : Set.Ioi (0 : ℝ))
    (w : flatProfileLocus N q) : C(ℝ, ℝ) :=
  let f := flatProfilePath N q w
  ⟨fun x => (f ((j : ℝ) + (a : ℝ) * x) - f j) / (b : ℝ), by fun_prop⟩

private theorem measurable_profile_strip_cost (N : ℕ+) (i j : ℤ) :
    Measurable (fun w => stripCost 0 (N : ℕ) w i j) :=
  measurable_corTimeIn _ _ _

private theorem measurable_profile_tilted_cost (N : ℕ+) (q : ℝ) (i j : ℤ) :
    Measurable (tiltedStripCost N q i j) := by
  unfold tiltedStripCost
  simp_rw [sub_eq_add_neg, ← EReal.coe_neg]
  exact (measurable_profile_strip_cost N i j).coe_ereal_ennreal.add_const _

/-- Attainment is a countable union of walk tests and countable intersections of cost tests. -/
theorem km4_measurableSet_flatProfileLocus (N : ℕ+) (q : ℝ) :
    MeasurableSet (flatProfileLocus N q) := by
  classical
  have heq (i : ℤ) :
      {w : Config 1 | has_tilted_strip_minimum N q i w} =
        ⋃ j : ℤ, ⋃ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx (N : ℕ) j),
          ⋃ _ : corWalkIn (corStripEdges 0 0 (N : ℕ)) γ,
            {w | (walkCost w γ : ℝ≥0∞) = stripCost 0 (N : ℕ) w i j} ∩
              ⋂ l : ℤ, {w | tiltedStripCost N q i j w ≤ tiltedStripCost N q i l w} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, has_tilted_strip_minimum]
    constructor
    · rintro ⟨j, γ, a, hγ, hw, ha, hmin⟩
      exact ⟨j, γ, hγ, hw, fun l => ha.symm ▸ hmin l⟩
    · rintro ⟨j, γ, hγ, hw, hmin⟩
      refine ⟨j, γ, (walkCost w γ : ℝ) - q * ((j : ℝ) - i), hγ, hw, ?_, ?_⟩
      · simp only [tiltedStripCost, ← hw, EReal.coe_nnreal_eq_coe_real, EReal.coe_sub]
      · intro l
        convert hmin l using 1
        simp only [tiltedStripCost, ← hw, EReal.coe_nnreal_eq_coe_real, EReal.coe_sub]
  rw [show flatProfileLocus N q = ⋂ i : ℤ, {w : Config 1 | has_tilted_strip_minimum N q i w} by
    ext w
    simp only [flatProfileLocus, mem_iInter, mem_ofPred_eq]]
  refine MeasurableSet.iInter fun i => ?_
  rw [heq]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun γ =>
    MeasurableSet.iUnion fun _ =>
      (measurableSet_eq_fun (measurable_walkCost γ).coe_nnreal_ennreal
        (measurable_profile_strip_cost N i j)).inter
        (MeasurableSet.iInter fun l =>
          measurableSet_le (measurable_profile_tilted_cost N q i j)
            (measurable_profile_tilted_cost N q i l))

/-- The continuous interpolant is measurable by its evaluations on a countable dense set. -/
theorem km4_measurable_flatProfilePath (N : ℕ+) (q : ℝ) :
    Measurable (flatProfilePath N q) := by
  obtain ⟨D, _, _, _, hD⟩ :=
    FieldProbability.exists_countable_dense_field_eval_generators (X := ℝ) dense_univ
  change @Measurable _ _ _ (borel C(ℝ, ℝ)) _
  rw [hD, measurable_comap_iff]
  apply measurable_pi_iff.mpr
  have hnode (i : ℤ) :
      Measurable (fun w : flatProfileLocus N q => tiltedStripProfile N q i ⟨w.1, w.2 i⟩) :=
    ((Measurable.iInf (measurable_profile_tilted_cost N q i)).ereal_toReal).comp
      measurable_subtype_coe
  intro x
  change Measurable (fun w : flatProfileLocus N q =>
    linInterp (fun i => tiltedStripProfile N q i ⟨w.1, w.2 i⟩) (x : ℝ))
  unfold linInterp
  exact (hnode _).add (measurable_const.mul ((hnode _).sub (hnode _)))

/-- The endpoint cost agrees with the chart-zero exit term at every width, including one. -/
theorem km4_iInf_tiltedStripCost_eq_corLinearExit (N : ℕ+) (q : ℝ) (i : ℤ) (w : Config 1) :
    (⨅ j : ℤ, tiltedStripCost N q i j w) = corLinearExit 0 (N : ℕ) q i w := by
  simp only [tiltedStripCost, corLinearExit, corExit, stripCost, EReal.coe_neg, sub_eq_add_neg]

/-- On the attained locus the real profile recovers the extended-real exit value. -/
theorem km4_tiltedStripProfile_eq_corLinearExit (N : ℕ+) (q : ℝ) (i : ℤ)
    (w : {w : Config 1 // has_tilted_strip_minimum N q i w}) :
    (tiltedStripProfile N q i w : EReal) = corLinearExit 0 (N : ℕ) q i w.1 := by
  obtain ⟨j, _, a, _, _, ha, hmin⟩ := w.2
  have h : (⨅ l : ℤ, tiltedStripCost N q i l w.1) = (a : EReal) :=
    le_antisymm ((iInf_le _ j).trans_eq ha) (le_iInf hmin)
  rw [← km4_iInf_tiltedStripCost_eq_corLinearExit, tiltedStripProfile, h, EReal.toReal_coe]

end FPPFluctuations.Landscape.Lattice
