module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import KPZIdentification.Frozen.Defs.DovFieldLaw
public import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import CurvatureVariance.Statements.Companions.ExistsIsIIDWeights
import FPPFluctuations.Frozen.Landscape.Roots.LatticeTightSubseqIsDLLawAndObservables
import FPPFluctuations.Landscape.Converse.UniformWeight
import FPPFluctuations.Lattice.ThmD
import KPZIdentification.Frozen.Roots.IsDLLawIffEqDovFieldLaw

/-! The directed landscape satisfies the continuum criterion (landscape.tex lines 746 and
757–767), by the lattice route of D-28: the rescaled passage times with uniform weights
converge to the Dauvergne–Ortmann–Virág law (A-K3′ and A-K4), and every limit of these laws
satisfies the criterion (A-K3′). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Converse

open KPZDirectedLandscape KPZIdentification PathLaws.DL.Draft

/-- The Dauvergne–Ortmann–Virág law satisfies the continuum criterion. -/
theorem continuum_criterion_dovFieldLaw (Λ : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ))
    (hΛ : IsDirectedLandscapeLaw Λ) : continuum_criterion (dovFieldLaw Λ) := by
  obtain ⟨F, hF, hexp, hmin, hzero⟩ := exists_uniform_weight_law
  have hatom : F {minWeight F} < 1 / 2 := by
    rw [hmin, hzero]
    simp
  obtain ⟨P, hPprob, hP⟩ := exists_isIIDWeights 1 F
  obtain ⟨g, hg⟩ := exists_isTimeConstant_of_atom_lt_half F hexp
    (assumptionW_of_atom_lt_half F hexp hatom).2 P hP
  obtain ⟨hgC₂, ζ, σ, hσ, hg₂, -, -, -, -, hlaws⟩ :=
    lattice_tight_subseq_isDLLaw_and_observables.{0} F hexp (fun h => h ▸ hatom)
      (fun h => absurd hmin h.ne') P hP g hg
  obtain ⟨-, hlimit, hobserve⟩ := hlaws fun _ => ⟨0, by norm_num, by norm_num⟩
  have hDL : IsDLLaw (dovFieldLaw Λ) := (isDLLaw_iff_eq_dovFieldLaw Λ hΛ _).mpr rfl
  have hlim := (hobserve _ hDL).2.2 FieldLaw id (fun _ _ => continuousAt_id)
    (fun ν hν => (isDLLaw_iff_eq_dovFieldLaw Λ hΛ ν).mp hν)
  exact (hlimit (dovFieldLaw Λ) id strictMono_id hlim).1

end FPPFluctuations.Landscape.Converse

end
