module

public import FPPFluctuations.Landscape.Main.Lattice.Cut.Profile
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeTilt
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnits
public import FPPFluctuations.Curvature.Found.Useful.Defs
import FPPFluctuations.Landscape.Main.Lattice.Cut.Finiteness
import CurvatureVariance.Infra.FPP.Model

/-! The simultaneous real locus and joint vector for the scaled one-cut profiles (ls:1022–1044). -/

@[expose] public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP (measurable_translate)
open scoped ENNReal NNReal Topology

/-- The one-cut profiles and their shared continuation are simultaneously real. -/
def km4CurrentLocus {l : ℕ} (r N : ℕ+) (q : ℝ) (i : Fin l → ℤ) : Set (Config 1) :=
  {w | (∀ e, w ∈ km4OneCutLocus r N q (i e)) ∧
    CurvatureVariance.Infra.FPP.translate (vtx (r : ℕ) 0) w ∈ flatProfileLocus N q}

/-- The centered and scaled one-cut profiles at the prescribed starting heights. -/
noncomputable def km4CurrentVector {l : ℕ} (n : ℕ+) (g : SmoothSlopeCost)
    (θ : Slope) (U : LatticeUnits) (r N : ℕ+) (q : ℝ) (i : Fin l → ℤ) (j₀ : ℤ)
    (w : km4CurrentLocus r N q i) : Fin l → ℝ :=
  let w' := CurvatureVariance.Infra.FPP.translate (vtx (r : ℕ) 0) w.1
  let F₀ := flatProfilePath N q ⟨w', w.2.2⟩
  let b := U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  fun e => ((oneCutProfile r N q (i e) w.1).toReal - F₀ j₀ -
    (r : ℕ) * (slopeCost g.1 θ - q * θ)) / b

theorem km4_current_locus {l : ℕ}
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1)
    (v : ℝ) (_hv : |v| ≤ 5 / 4) (r N : ℕ+) (i : Fin l → ℤ) :
    let q := deriv (slopeCost g.1) v
    MeasurableSet (km4CurrentLocus r N q i) ∧ (∀ᵐ w ∂P, w ∈ km4CurrentLocus r N q i) := by
  dsimp only
  let q := deriv (slopeCost g.1) v
  let T := CurvatureVariance.Infra.FPP.translate (vtx (r : ℕ) 0)
  have hc (e : Fin l) := km4_one_cut_profile_real F P _hU _hP g _hg v _hv r N (i e)
  have hN := km4_flat_profile_domain F P _hU _hP g _hg v _hv N
  have hT : MeasurePreserving T P P := CurvatureVariance.Infra.FPP.IsIIDWeights.measurePreserving_translate _hP _
  have heq : km4CurrentLocus r N q i =
      (⋂ e, km4OneCutLocus r N q (i e)) ∩ T ⁻¹' flatProfileLocus N q := by
    ext w
    simp only [km4CurrentLocus, mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq, T]
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact (MeasurableSet.iInter fun e => (hc e).1).inter (hT.measurable hN.1)
  · exact (ae_all_iff.mpr fun e => (hc e).2).and (hT.quasiMeasurePreserving.ae hN.2.1)

theorem km4_current_vector_measurable {l : ℕ}
    (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (r N : ℕ+) (q : ℝ) (i : Fin l → ℤ) (j₀ : ℤ) :
    Measurable (km4CurrentVector n g θ U r N q i j₀) := by
  let shift (w : km4CurrentLocus r N q i) : flatProfileLocus N q :=
    ⟨CurvatureVariance.Infra.FPP.translate (vtx (r : ℕ) 0) w.1, w.2.2⟩
  have hval : Measurable (Subtype.val : km4CurrentLocus r N q i → Config 1) :=
    measurable_subtype_coe
  have hs : Measurable shift :=
    ((measurable_translate _).comp hval).subtype_mk (h := fun w => w.2.2)
  have hanchor : Measurable (fun w => flatProfilePath N q (shift w) (j₀ : ℝ)) :=
    (ContinuousMap.measurable_eval _).comp ((km4_measurable_flatProfilePath N q).comp hs)
  refine measurable_pi_iff.mpr fun e => ?_
  have hcut := ((km4_measurable_oneCutProfile r N q (i e)).ereal_toReal).comp
    hval
  exact ((hcut.sub hanchor).sub_const _).div_const _

end FPPFluctuations.Landscape.Lattice
