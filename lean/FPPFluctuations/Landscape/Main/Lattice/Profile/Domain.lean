module

public import FPPFluctuations.Landscape.Main.Lattice.Profile.Paths
public import FPPFluctuations.Frozen.Landscape.Defs.SmoothSlopeCost
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Lattice.Strip.Fields
import FPPFluctuations.Landscape.Main.Lattice.Profile.Attainment
import FPPFluctuations.Lattice.CorChart.PassageTime

/-! The full-measure domain and vertical stationarity of attained lattice profiles
(landscape.tex lines 783–787). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open SimpleGraph CurvatureVariance.Infra.FPP
open CurvatureVariance.Infra.Percolation (latticeShift)
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

/-- A chart derivative gives a measurable full-measure domain of real profile paths. -/
theorem km4_flat_profile_domain
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) (v : ℝ) (_hv : |v| ≤ 5 / 4)
    (N : ℕ+) :
    let q := deriv (slopeCost g.1) v
    MeasurableSet (flatProfileLocus N q) ∧ (∀ᵐ w ∂P, w ∈ flatProfileLocus N q) ∧
      Measurable (flatProfilePath N q) ∧
      ∀ w : flatProfileLocus N q, ∀ i : ℤ,
        (tiltedStripProfile N q i ⟨w.1, w.2 i⟩ : EReal) =
          corLinearExit 0 (N : ℕ) q i w.1 := by
  dsimp only
  refine ⟨km4_measurableSet_flatProfileLocus _ _, ?_, km4_measurable_flatProfilePath _ _,
    fun w i => km4_tiltedStripProfile_eq_corLinearExit _ _ i ⟨w.1, w.2 i⟩⟩
  exact ae_all_iff.mpr (km4_ae_has_tilted_strip_minimum F _hU P _hP g.1 _hg v _hv N)

private theorem profile_vtx_add_height (a i k : ℤ) :
    vtx a i + vtx 0 k = vtx a (i + k) :=
  Prod.ext (add_zero _) rfl

private theorem profile_strip_cost_translate (N : ℕ+) (k i j : ℤ) (w : Config 1) :
    stripCost 0 (N : ℕ) (translate (vtx 0 k) w) i j =
      stripCost 0 (N : ℕ) w (i + k) (j + k) := by
  simp only [stripCost, corVtx, zero_mul, sub_zero, corTime_zero_chart, stripTime_translate,
    show (vtx 0 k).1 = 0 from rfl, add_zero, profile_vtx_add_height]

private theorem profile_tilted_cost_translate (N : ℕ+) (q : ℝ) (k i j : ℤ) (w : Config 1) :
    tiltedStripCost N q i j (translate (vtx 0 k) w) = tiltedStripCost N q (i + k) (j + k) w := by
  simp only [tiltedStripCost, profile_strip_cost_translate, Int.cast_add, add_sub_add_right_eq_sub]

private theorem profile_attainment_of_translate (N : ℕ+) (q : ℝ) (k i : ℤ) (w : Config 1)
    (hw : has_tilted_strip_minimum N q i (translate (vtx 0 k) w)) :
    has_tilted_strip_minimum N q (i + k) w := by
  obtain ⟨j, γ, a, hγ, hcost, hval, hmin⟩ := hw
  let Φ := latticeShift (vtx 0 k)
  have hs : Φ (vtx 0 i) = vtx 0 (i + k) := profile_vtx_add_height 0 i k
  have ht : Φ (vtx (N : ℕ) j) = vtx (N : ℕ) (j + k) := profile_vtx_add_height (N : ℕ) j k
  let π := (γ.map Φ.toHom).copy hs ht
  have hc : walkCost w π = walkCost (translate (vtx 0 k) w) γ := by
    simpa only [π, walkCost, Walk.darts_copy] using walkCost_map_latticeShift (vtx 0 k) w γ
  refine ⟨j + k, π, a, ?_, ?_, ?_, fun l => ?_⟩
  · rw [corStripEdges_zero] at hγ ⊢
    intro d hd
    change d ∈ ((γ.map Φ.toHom).copy hs ht).darts at hd
    rw [Walk.darts_copy, Walk.darts_map, List.mem_map] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have H := hγ e he
    have h₁ : (Φ.toHom.mapDart e).fst.1 = e.fst.1 := add_zero _
    have h₂ : (Φ.toHom.mapDart e).snd.1 = e.snd.1 := add_zero _
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases Sym2.mem_iff.mp hz with rfl | rfl
      · rw [h₁]
        exact H.1 _ (Sym2.mem_mk_left _ _)
      · rw [h₂]
        exact H.1 _ (Sym2.mem_mk_right _ _)
    · rintro ⟨c, hc', hh⟩
      apply H.2
      refine ⟨c, hc', fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact h₁.symm.trans (hh _ (Sym2.mem_mk_left _ _))
      · exact h₂.symm.trans (hh _ (Sym2.mem_mk_right _ _))
  · rwa [hc, ← profile_strip_cost_translate]
  · rwa [profile_tilted_cost_translate] at hval
  · simpa only [profile_tilted_cost_translate, sub_add_cancel] using hmin (l - k)

/-- Integer vertical translation preserves the entire attained locus. -/
theorem km4_flatProfileLocus_translate (N : ℕ+) (q : ℝ) (k : ℤ) (w : Config 1) :
    translate (vtx 0 k) w ∈ flatProfileLocus N q ↔ w ∈ flatProfileLocus N q := by
  constructor
  · intro hw i
    simpa only [sub_add_cancel] using
      profile_attainment_of_translate N q k (i - k) w (hw (i - k))
  · intro hw i
    have h := profile_attainment_of_translate N q (-k) (i + k) (translate (vtx 0 k) w)
    have hzero : vtx 0 (-k) + vtx 0 k = (0 : Vertex 1) := by
      rw [profile_vtx_add_height, neg_add_cancel]
      rfl
    rw [translate_translate, hzero, translate_zero, add_neg_cancel_right] at h
    exact h (hw (i + k))

/-- The joint law of the integer profile values is invariant under every integer shift
on the full-measure attained locus. -/
theorem km4_flatProfilePath_stationary
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (N : ℕ+) (q : ℝ)
    (hfull : ∀ᵐ w ∂P, w ∈ flatProfileLocus N q) (k : ℤ) :
    let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
    IdentDistrib (fun w : flatProfileLocus N q => fun i : ℤ => flatProfilePath N q w (i + k : ℤ))
      (fun w : flatProfileLocus N q => fun i : ℤ => flatProfilePath N q w i) Q Q := by
  let read (B : Vertex 1 × Vertex 1 → ℝ≥0∞) (i : ℤ) : ℝ :=
    (⨅ j : ℤ, (B (vtx 0 i, vtx (N : ℕ) j) : EReal) -
      ((q * ((j : ℝ) - i) : ℝ) : EReal)).toReal
  have hread : Measurable read := by
    apply measurable_pi_iff.mpr
    intro i
    apply Measurable.ereal_toReal
    refine Measurable.iInf fun j => ?_
    simp only [sub_eq_add_neg, ← EReal.coe_neg]
    exact (measurable_pi_apply _).coe_ereal_ennreal.add_const _
  let f (w : Config 1) (uv : Vertex 1 × Vertex 1) :=
    stripTime 0 (N : ℕ) w (uv.1 + vtx 0 k) (uv.2 + vtx 0 k)
  let g (w : Config 1) (uv : Vertex 1 × Vertex 1) := stripTime 0 (N : ℕ) w uv.1 uv.2
  have hfg : IdentDistrib f g P P := by
    simpa only [show (vtx 0 k).1 = 0 from rfl, add_zero] using
      identDistrib_stripTime_add F P hP 0 (N : ℕ) (vtx 0 k)
  have hstrip (w : Config 1) (i j : ℤ) :
      stripTime 0 (N : ℕ) w (vtx 0 i) (vtx (N : ℕ) j) = stripCost 0 (N : ℕ) w i j := by
    simp only [stripCost, corVtx, zero_mul, sub_zero, corTime_zero_chart]
  have hnode (w : flatProfileLocus N q) (i : ℤ) :
      flatProfilePath N q w i = tiltedStripProfile N q i ⟨w.1, w.2 i⟩ := by
    change linInterp (fun j => tiltedStripProfile N q j ⟨w.1, w.2 j⟩) i = _
    exact linInterp_intCast _ _
  have hf (w : flatProfileLocus N q) :
      read (f w.1) = fun i : ℤ => flatProfilePath N q w (i + k : ℤ) := by
    funext i
    rw [hnode, tiltedStripProfile]
    rw [← Equiv.iInf_comp (Equiv.addRight k)]
    have hadd (j : ℤ) : Equiv.addRight k j = j + k := rfl
    simp only [read, f, hadd, profile_vtx_add_height,
      hstrip, tiltedStripCost, Int.cast_add, add_sub_add_right_eq_sub]
  have hg (w : flatProfileLocus N q) :
      read (g w.1) = fun i : ℤ => flatProfilePath N q w i := by
    funext i
    rw [hnode]
    simp only [read, g, hstrip, tiltedStripCost, tiltedStripProfile]
  let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
  have hmap : Q.map Subtype.val = P := by
    rw [map_comap_subtype_coe (km4_measurableSet_flatProfileLocus N q),
      Measure.restrict_eq_self_of_ae_mem hfull]
  have hm₁ : Measurable (read ∘ f) :=
    hread.comp (measurable_pi_iff.mpr fun uv => measurable_stripTime _ _ _ _)
  have hm₂ : Measurable (read ∘ g) :=
    hread.comp (measurable_pi_iff.mpr fun uv => measurable_stripTime _ _ _ _)
  have hsub : IdentDistrib ((read ∘ f) ∘ Subtype.val) ((read ∘ g) ∘ Subtype.val) Q Q := by
    refine ⟨(hm₁.comp measurable_subtype_coe).aemeasurable,
      (hm₂.comp measurable_subtype_coe).aemeasurable, ?_⟩
    rw [← Measure.map_map hm₁ measurable_subtype_coe, ← Measure.map_map hm₂ measurable_subtype_coe,
      hmap, (hfg.comp hread).map_eq]
  change IdentDistrib (fun w : flatProfileLocus N q => read (f w.1))
    (fun w : flatProfileLocus N q => read (g w.1)) Q Q at hsub
  simpa only [hf, hg] using hsub

end FPPFluctuations.Landscape.Lattice
