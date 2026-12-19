module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import FPPFluctuations.Frozen.Landscape.Defs.GridInterp
public import FPPFluctuations.Frozen.Landscape.Defs.InstLocallyCompactSpaceR4up
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeCoordinates
public import FPPFluctuations.Frozen.Landscape.Defs.InstMeasurableSpaceNonemptyCompactsPlane
public import FPPFluctuations.Frozen.Landscape.Defs.InstBorelSpaceNonemptyCompactsPlane
public import FPPFluctuations.Frozen.Landscape.Defs.IsNearGeodesic
public import FPPFluctuations.Frozen.Landscape.Defs.NearGeodesicSet
public import FPPFluctuations.Frozen.Landscape.Defs.WalkColumnTrace
public import FPPFluctuations.Frozen.Landscape.Defs.IsUniqueGeodesic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Maps.Proper.Basic

/-! The geodesic as a measurable function of the field, and the passage from a continuous path
to its graph in the Hausdorff metric (identification of the limit law in Corollary 10.2). -/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

namespace FPPFluctuations.Landscape.NearGeodesics

open KPZDirectedLandscape

/-- The graph of a path over `[s, t]`, as a nonempty compact subset of the plane. -/
@[expose] noncomputable def pathGraph {s t : ℝ} (hst : s ≤ t) (f : C(Icc s t, ℝ)) :
    NonemptyCompacts (ℝ × ℝ) :=
  ⟨⟨range fun r : Icc s t => (f r, (r : ℝ)), isCompact_range (by fun_prop)⟩,
    ⟨_, mem_range_self ⟨s, left_mem_Icc.2 hst⟩⟩⟩

theorem coe_pathGraph {s t : ℝ} (hst : s ≤ t) (f : C(Icc s t, ℝ)) :
    (pathGraph hst f : Set (ℝ × ℝ)) = range fun r : Icc s t => (f r, (r : ℝ)) := rfl

theorem continuous_pathGraph {s t : ℝ} (hst : s ≤ t) : Continuous (pathGraph hst) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f f' => ?_)
  rw [NNReal.coe_one, one_mul, NonemptyCompacts.dist_eq]
  have h (a b : C(Icc s t, ℝ)) (q : ℝ × ℝ) (hq : q ∈ (pathGraph hst a : Set (ℝ × ℝ))) :
      ∃ q' ∈ (pathGraph hst b : Set (ℝ × ℝ)), dist q q' ≤ dist a b := by
    obtain ⟨r, rfl⟩ := hq
    refine ⟨_, mem_range_self r, ?_⟩
    rw [Prod.dist_eq, dist_self]
    exact max_le (ContinuousMap.dist_apply_le_dist r) dist_nonneg
  exact Metric.hausdorffDist_le_of_mem_dist dist_nonneg (h f f')
    fun q hq => dist_comm f f' ▸ h f' f q hq

open Classical in
/-- The geodesic of a field on `[s, t]` where it exists and is unique, and zero elsewhere. -/
noncomputable def geodesicMap (x s y t : ℝ) (hst : s < t) (K : Field) : C(Icc s t, ℝ) :=
  if h : ∃ π, IsUniqueGeodesic K x s y t hst π then
    ⟨fun r => h.choose r, h.choose_spec.1.domRestrict⟩ else 0

theorem geodesicMap_spec {x s y t : ℝ} {hst : s < t} {K : Field}
    (h : ∃ π, IsUniqueGeodesic K x s y t hst π) :
    ∃ π, IsUniqueGeodesic K x s y t hst π ∧
      ∀ r : Icc s t, geodesicMap x s y t hst K r = π r := by
  refine ⟨h.choose, h.choose_spec, fun r => ?_⟩
  rw [geodesicMap, dite_eq_left h]
  rfl

private theorem isClosed_meets {x s y t : ℝ} (hst : s < t) {r : ℝ} (hr : r ∈ Ioo s t)
    (a b : ℝ) : IsClosed {K : Field | ∃ z ∈ Icc a b,
      fieldAt K s t hst x y = fieldAt K s r hr.1 x z + fieldAt K r t hr.2 z y} := by
  have hf (f : Field × Icc a b → R4up) (hf : Continuous f) :
      Continuous fun p : Field × Icc a b => p.1 (f p) := continuous_eval.comp
    (continuous_fst.prodMk hf)
  have hc : IsClosed {p : Field × Icc a b |
      fieldAt p.1 s t hst x y = fieldAt p.1 s r hr.1 x p.2 + fieldAt p.1 r t hr.2 p.2 y} :=
    isClosed_eq (hf (fun _ => ⟨(x, s, y, t), hst⟩) continuous_const)
      ((hf (fun p => ⟨(x, s, (p.2 : ℝ), r), hr.1⟩) (by fun_prop)).add
        (hf (fun p => ⟨((p.2 : ℝ), r, y, t), hr.2⟩) (by fun_prop)))
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext K
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨(K, ⟨z, hz⟩), h, rfl⟩
  · rintro ⟨⟨K', z⟩, h, rfl⟩
    exact ⟨z, z.2, h⟩

/-- If almost every field has a unique geodesic, the geodesic is, off a null set, a measurable
function of the field. -/
theorem exists_measurable_geodesic (μ : Measure Field) (x s y t : ℝ) (hst : s < t)
    (h : ∀ᵐ K ∂μ, ∃ π, IsUniqueGeodesic K x s y t hst π) :
    ∃ (Γ : Field → C(Icc s t, ℝ)) (G : Set Field), Measurable Γ ∧ MeasurableSet G ∧
      (∀ᵐ K ∂μ, K ∈ G) ∧ ∀ K ∈ G, ∃ π, IsUniqueGeodesic K x s y t hst π ∧
        ∀ r : Icc s t, Γ K r = π r := by
  classical
  obtain ⟨N, hN, hNm, hN₀⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hgood (K) (hK : K ∈ Nᶜ) : ∃ π, IsUniqueGeodesic K x s y t hst π :=
    not_not.1 fun hn => hK (hN hn)
  refine ⟨fun K => if K ∈ N then 0 else geodesicMap x s y t hst K, Nᶜ, ?_, hNm.compl,
    measure_eq_zero_iff_ae_notMem.1 hN₀, fun K hK => ?_⟩
  · refine ContinuousMap.measurable_iff_eval.2 fun r => ?_
    have he (K) : (if K ∈ N then (0 : C(Icc s t, ℝ)) else geodesicMap x s y t hst K) r =
        if K ∈ N then 0 else geodesicMap x s y t hst K r := by split_ifs <;> rfl
    simp_rw [he]
    by_cases hr : (r : ℝ) ∈ Ioo s t
    · refine measurable_of_Iic fun b => ?_
      have hset : (fun K => if K ∈ N then 0 else geodesicMap x s y t hst K r) ⁻¹' Iic b =
          (N ∩ {_K | 0 ≤ b}) ∪ (Nᶜ ∩ ⋃ j : ℕ, {K : Field | ∃ z ∈ Icc (-(j : ℝ)) b,
            fieldAt K s t hst x y = fieldAt K s r hr.1 x z + fieldAt K r t hr.2 z y}) := by
        ext K
        by_cases hK : K ∈ N
        · simp [hK]
        · obtain ⟨π, hπ, hval⟩ := geodesicMap_spec (hgood K hK)
          simp only [mem_preimage, hK, ite_false, mem_Iic, mem_union, mem_inter_iff, false_and,
            mem_compl_iff, not_false_eq_true, true_and, false_or, mem_iUnion, mem_ofPred_eq,
            hval, hπ.2.2.2 r hr]
          constructor
          · intro hb
            obtain ⟨j, hj⟩ := exists_nat_ge (-π r)
            exact ⟨j, π r, ⟨by linarith only [hj], hb⟩, rfl⟩
          · rintro ⟨j, z, hz, rfl⟩
            exact hz.2
      rw [hset]
      exact (hNm.inter (MeasurableSet.const _)).union
        (hNm.compl.inter (MeasurableSet.iUnion fun j => (isClosed_meets hst hr _ _).measurableSet))
    · have hend : (r : ℝ) = s ∨ (r : ℝ) = t := by
        by_contra hne
        rw [not_or] at hne
        exact hr ⟨lt_of_le_of_ne r.2.1 (Ne.symm hne.1), lt_of_le_of_ne r.2.2 hne.2⟩
      have hconst : ∃ c : ℝ, ∀ K ∉ N, geodesicMap x s y t hst K r = c := by
        rcases hend with hrs | hrt
        · refine ⟨x, fun K hK => ?_⟩
          obtain ⟨π, hπ, hval⟩ := geodesicMap_spec (hgood K hK)
          rw [hval, hrs, hπ.2.1]
        · refine ⟨y, fun K hK => ?_⟩
          obtain ⟨π, hπ, hval⟩ := geodesicMap_spec (hgood K hK)
          rw [hval, hrt, hπ.2.2.1]
      obtain ⟨c, hc⟩ := hconst
      have heq : (fun K => if K ∈ N then 0 else geodesicMap x s y t hst K r) =
          fun K => if K ∈ N then 0 else c := by
        funext K
        split_ifs with hK
        · rfl
        · exact hc K hK
      rw [heq]
      exact Measurable.ite hNm measurable_const measurable_const
  · obtain ⟨π, hπ, hval⟩ := geodesicMap_spec (hgood K hK)
    refine ⟨π, hπ, fun r => ?_⟩
    dsimp only
    rw [ite_eq_right hK]
    exact hval r

end FPPFluctuations.Landscape.NearGeodesics

end
