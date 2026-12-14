module

public import KPZDirectedLandscape.Frozen.Defs.IncrementIndependent
public import KPZDirectedLandscape.Frozen.Defs.SlabIndependent

/-! Independence of two-time slices from whole-slab independence (landscape.tex, lines 181–185,
and Dauvergne–Zhang, Definition 2.1(I)). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

theorem criterion_increment_independent (μ : FieldLaw) (hμ : slab_independent μ) :
    increment_independent μ := by
  intro k s t hst hclosed
  have hopen : Pairwise (fun i j => Disjoint (Ioo (s i) (t i)) (Ioo (s j) (t j))) :=
    fun _ _ hij => (hclosed hij).mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  let spatial (i : Fin k) : C(ℝ × ℝ, SlabPoints (s i) (t i)) :=
    ⟨fun z => ⟨⟨(z.1, s i, z.2, t i), hst i⟩, le_rfl, le_rfl⟩, by fun_prop⟩
  exact (hμ k s t hst hopen).comp (fun i g => g.comp (spatial i))
    (fun i => (ContinuousMap.continuous_precomp (spatial i)).measurable)

end FPPFluctuations.Landscape.Single
