module

public import KPZDirectedLandscape.Frozen.Defs.EvolveWedgeProfile
public import KPZDirectedLandscape.Frozen.Defs.IsDLLaw
import FPPFluctuations.Landscape.Main.Profiles.Adjacent.Independence
import FPPFluctuations.Landscape.Main.Profiles.Single.Wedge
import KPZDirectedLandscape.Defs.DirectedLawLemmas
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order.Lattice

/-!
# Joint law of finite-wedge profiles on disjoint time intervals

Each profile is a continuous readout of its spatial slice. Independence makes the
joint law a product of the single-profile laws (landscape.tex lines 181–185,
225–229 and 741).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Profiles

open KPZDirectedLandscape

private theorem continuous_wedge_slice_eval (h : FiniteWedge) :
    Continuous (fun p : C(ℝ × ℝ, ℝ) × ℝ =>
      h.sites.attach.sup' (Finset.attach_nonempty_iff.mpr h.nonempty)
        (fun x => h.height x + p.1 (x, p.2))) := by
  refine Continuous.finset_sup'_apply _ fun x _ => continuous_const.add ?_
  exact continuous_fst.eval (continuous_const.prodMk continuous_snd)

private noncomputable def wedgeSliceProfile (h : FiniteWedge) (S : C(ℝ × ℝ, ℝ)) :
    C(ℝ, ℝ) :=
  ⟨fun y => h.sites.attach.sup' (Finset.attach_nonempty_iff.mpr h.nonempty)
      (fun x => h.height x + S (x, y)),
    (continuous_wedge_slice_eval h).comp (continuous_const.prodMk continuous_id)⟩

private theorem continuous_wedgeSliceProfile (h : FiniteWedge) :
    Continuous (wedgeSliceProfile h) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_wedge_slice_eval h)

private theorem wedgeSliceProfile_comp_profileSlice (h : FiniteWedge)
    (s t : ℝ) (hst : s < t) :
    wedgeSliceProfile h ∘ profileSlice s t hst = evolveWedgeProfile h s t hst := by
  funext K
  ext y
  rfl

private theorem measure_map_disjoint_wedge_profiles (μ : FieldLaw) (hμ : IsDLLaw μ)
    (k : ℕ) (s t : Fin k → ℝ) (hst : ∀ i, s i < t i)
    (h : Fin k → FiniteWedge)
    (hdisj : Pairwise (fun i j => Disjoint (Icc (s i) (t i)) (Icc (s j) (t j)))) :
    (μ : Measure Field).map (fun K i => evolveWedgeProfile (h i) (s i) (t i) (hst i) K) =
      Measure.pi (fun i => (μ : Measure Field).map
        (evolveWedgeProfile (h i) (s i) (t i) (hst i))) := by
  have hinteriors : Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) :=
    fun _ _ hij => (hdisj hij).mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hslices := iIndepFun_profileSlice_of_disjoint_interiors μ hμ.1 k s t hst hinteriors
  have hprofiles := hslices.comp (fun i => wedgeSliceProfile (h i))
    (fun i => (continuous_wedgeSliceProfile (h i)).measurable)
  simp only [wedgeSliceProfile_comp_profileSlice] at hprofiles
  exact hprofiles.map_fun_eq_pi_map
    (fun i => (continuous_evolveWedgeProfile (h i) (s i) (t i) (hst i)).measurable.aemeasurable)

/-- Joint finite-wedge readouts over disjoint closed time intervals have determined law. -/
theorem map_disjoint_wedge_profiles_eq_of_isDLLaw (μ ν : FieldLaw)
    (hμ : IsDLLaw μ) (hν : IsDLLaw ν)
    (k : ℕ) (s t : Fin k → ℝ) (hst : ∀ i, s i < t i)
    (h : Fin k → FiniteWedge)
    (hdisj : Pairwise (fun i j => Disjoint (Icc (s i) (t i)) (Icc (s j) (t j)))) :
    let profiles := fun (K : Field) i => evolveWedgeProfile (h i) (s i) (t i) (hst i) K
    μ.map profiles = ν.map profiles := by
  dsimp only
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    measure_map_disjoint_wedge_profiles μ hμ k s t hst h hdisj,
    measure_map_disjoint_wedge_profiles ν hν k s t hst h hdisj]
  apply congrArg Measure.pi
  funext i
  exact congrArg ProbabilityMeasure.toMeasure
    (map_wedge_profile_eq_of_isDLLaw μ ν hμ hν (h i) (s i) (t i) (hst i))

end FPPFluctuations.Landscape.Profiles
