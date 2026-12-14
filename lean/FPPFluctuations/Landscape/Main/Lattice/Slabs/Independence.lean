module

public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import KPZDirectedLandscape.Frozen.Defs.SlabIndependent
public import CurvatureVariance.Statements.Weights.IsIIDWeights
import FPPFluctuations.Landscape.Main.Lattice.Slabs.Cylinder
import FPPFluctuations.Landscape.Main.Lattice.Slabs.Intervals
import FPPFluctuations.Landscape.Main.Lattice.Strip.MovingVector
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds

/-! Any subsequential limit of the lattice field has independent restrictions to
slabs with disjoint interiors, as in ls:933. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem slab_map_map {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (P : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

/-- Every weak subsequential limit has independent whole slabs with disjoint interiors. -/
theorem km4_limit_slab_independent
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) (_hs : StrictMono subseq)
    (_hl : Tendsto (fun j => let v := θ (subseq j)
      latticeLaw P (subseq j) g v (latticeUnits g σ v (hσ.2.1 v) (hg₂ v))) atTop (𝓝 μ)) :
    slab_independent μ := by
  classical
  intro k s t hst hdisj
  apply km4_slab_iIndepFun_restrictSlab s t μ
  intro J _ z
  let I := (i : Fin k) × J i
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let point (d : I) : R4up := (z d.1 d.2).val
  let θj (j : ℕ+) := θ (subseq j)
  let U (j : ℕ+) := latticeUnits g σ (θj j) (hσ.2.1 (θj j)) (hg₂ (θj j))
  let col (j : ℕ+) (r : ℝ) := round (((subseq j : ℕ) : ℝ) * r)
  let u (j : ℕ+) (d : I) :=
    roundedLatticeVertex (subseq j) (θj j) (U j) (point d).1.1 (point d).1.2.1
  let v₀ (j : ℕ+) (d : I) :=
    roundedLatticeVertex (subseq j) (θj j) (U j) (point d).1.2.2.1 (point d).1.2.2.2
  -- At the finitely many early scales where a readout is narrower than two columns,
  -- use a forward pair so the strip reward is defined on the entire sequence.
  let v (j : ℕ+) (d : I) := if (u j d).1 + 2 ≤ (v₀ j d).1 then v₀ j d
    else vtx ((u j d).1 + 2) 0
  have huv (j : ℕ+) (d : I) : (u j d).1 + 2 ≤ (v j d).1 := by
    dsimp only [v]
    split
    · assumption
    · exact le_rfl
  have hn : Tendsto (fun j => (((subseq j : ℕ+) : ℕ) : ℝ)) atTop atTop := by
    let o := OrderIso.pnatIsoNat
    have hmono : StrictMono (fun j : ℕ => (subseq (o.symm j) : ℕ)) := fun i j hij =>
      (PNat.coe_lt_coe _ _).2 (_hs (o.symm.strictMono hij))
    simpa only [Function.comp_def, OrderIso.symm_apply_apply] using
      (tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop).comp o.tendsto_atTop
  have hgood (d : I) : ∀ᶠ j in atTop, (u j d).1 + 2 ≤ (v₀ j d).1 := by
    simpa only [u, v₀, km4_slab_rounded_column] using km4_slab_eventually_gap hn (point d).2
  have hv (d : I) : ∀ᶠ j in atTop, v j d = v₀ j d :=
    (hgood d).mono fun _ hj => ite_eq_left hj
  obtain ⟨c, _, hc, _, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  have hp (d : I) :
      Tendsto (fun j => latticePairPoint (subseq j) (θj j) (U j) (u j d) (v j d)
        (by have := huv j d; omega)) atTop (𝓝 (point d)) :=
    km4_slab_rounded_pair_tendsto hn hc (fun j => (hbounds (θj j)).1) _
      (fun j => by have := huv j d; omega) (Eventually.of_forall fun _ => rfl) (hv d)
  obtain ⟨hY, hX, hlim⟩ := km4_strip_vector_tendsto F P g ζ σ hσ hg₂ _hU _hP _hg θ μ subseq _hs
    (fun j d => u j (e d)) (fun j d => v j (e d)) (fun j d => huv j (e d)) (point ∘ e)
    (fun d => hp (e d)) _hl
  let group (x : Fin (Fintype.card I) → ℝ) (i : Fin k) (a : J i) := x (e.symm ⟨i, a⟩)
  have hgroup : Continuous group :=
    continuous_pi fun i => continuous_pi fun a => continuous_apply (e.symm ⟨i, a⟩)
  let X (j : ℕ+) (w : Config 1) (i : Fin k) (a : J i) :=
    stripReward (subseq j) g (θj j) (U j) w (u j ⟨i, a⟩) (v j ⟨i, a⟩) (huv j ⟨i, a⟩)
  let Y (K : Field) (i : Fin k) (a : J i) := K (point ⟨i, a⟩)
  let flatX (j : ℕ+) (w : Config 1) (d : Fin (Fintype.card I)) :=
    stripReward (subseq j) g (θj j) (U j) w (u j (e d)) (v j (e d)) (huv j (e d))
  let flatY (K : Field) (d : Fin (Fintype.card I)) := K (point (e d))
  change Measurable flatY at hY
  change ∀ j, Measurable (flatX j) at hX
  have hcompX (j : ℕ+) : group ∘ flatX j = X j := by
    funext w i a
    simp only [group, Function.comp_apply, flatX, Equiv.apply_symm_apply, X]
  have hcompY : group ∘ flatY = Y := by
    funext K i a
    simp only [group, Function.comp_apply, flatY, Equiv.apply_symm_apply, Y]
  let P₀ : ProbabilityMeasure (Config 1) := ⟨P, inferInstance⟩
  have hgroupLim : Tendsto (fun j => P₀.map (X j)) atTop (𝓝 (μ.map Y)) := by
    have H := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun j => P₀.map (flatX j)) (μ.map flatY) hlim hgroup
    rw [slab_map_map _ hY hgroup.measurable, hcompY] at H
    exact H.congr fun j => by rw [slab_map_map _ (hX j) hgroup.measurable, hcompX]
  refine km4_slab_iIndepFun_of_map_tendsto P₀ μ (X := X) (Y := Y)
    (fun j => hcompX j ▸ hgroup.measurable.comp (hX j))
    (hcompY ▸ hgroup.measurable.comp hY) hgroupLim ?_
  have hfaces (j : ℕ+) : Pairwise fun i l => col j (t i) ≤ col j (s l) ∨ col j (t l) ≤ col j (s i) :=
    fun i l hil => (km4_slab_order (hst i) (hst l) (hdisj hil)).imp
      (fun h => km4_slab_column_mono (subseq j) h) (fun h => km4_slab_column_mono (subseq j) h)
  filter_upwards [eventually_all.mpr hv] with j hj
  refine km4_slab_iIndepFun_stripReward F P _hP (subseq j) g (θj j) (U j)
    (fun i => col j (s i)) (fun i => col j (t i)) (hfaces j)
    (fun i a => u j ⟨i, a⟩) (fun i a => v j ⟨i, a⟩) ?_ ?_ (fun i a => huv j ⟨i, a⟩)
  · intro i a
    exact km4_slab_column_mono (subseq j) (z i a).property.1
  · intro i a
    rw [hj ⟨i, a⟩]
    exact km4_slab_column_mono (subseq j) (z i a).property.2

end FPPFluctuations.Landscape.Lattice
