module

public import FPPFluctuations.Landscape.NearGeodesics.Walks
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeField
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid
import FPPFluctuations.Landscape.Main.Lattice.Nodal.Values
import FPPFluctuations.Landscape.NearGeodesics.PairPoint
import FPPFluctuations.Landscape.NearGeodesics.Visits

/-! If the interpolated field is close to a field with a unique geodesic, then every visit of
every near-geodesic walk is close to the graph of the geodesic (landscape.tex lines 1128–1131). -/

public section

open Filter Set CurvatureVariance
open scoped Topology

namespace FPPFluctuations.Landscape.NearGeodesics

open KPZDirectedLandscape FPPFluctuations.Landscape.Lattice

/-- Evaluation at a pair of points of space-time, zero if the times are not increasing. -/
private noncomputable def pairEval (K : Field) (p q : ℝ × ℝ) : ℝ := by
  classical
  exact if h : p.2 < q.2 then K ⟨(p.1, p.2, q.1, q.2), h⟩ else 0

private theorem pairEval_of_lt (K : Field) {p q : ℝ × ℝ} (h : p.2 < q.2) :
    pairEval K p q = K ⟨(p.1, p.2, q.1, q.2), h⟩ := by
  rw [pairEval, dite_eq_left h]

private theorem continuousAt_pairEval {K : Field} {p q : ℝ × ℝ} (h : p.2 < q.2) :
    ContinuousAt (fun c : Field × (ℝ × ℝ) × (ℝ × ℝ) => pairEval c.1 c.2.1 c.2.2) (K, p, q) := by
  let O : Set (Field × (ℝ × ℝ) × (ℝ × ℝ)) := {c | c.2.1.2 < c.2.2.2}
  have hO : IsOpen O := isOpen_lt (by fun_prop) (by fun_prop)
  refine ContinuousOn.continuousAt (s := O) ?_ (hO.mem_nhds h)
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun c : O => c.1.1
      (⟨(c.1.2.1.1, c.1.2.1.2, c.1.2.2.1, c.1.2.2.2), c.2⟩ : R4up) :=
    continuous_eval.comp ((by fun_prop : Continuous fun c : O => c.1.1).prodMk (by fun_prop))
  refine hc.congr fun c => ?_
  exact (pairEval_of_lt c.1.1 c.2).symm

/-- The defect of the two-step sum through `q`. -/
private noncomputable def defect (c : Field × (ℝ × ℝ) × (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ :=
  pairEval c.1 c.2.1 c.2.2 - pairEval c.1 c.2.1 q - pairEval c.1 q c.2.2

/-- Off the zeros of the defect, on a compact set, the defect has a lower bound that is stable
under perturbation of the field and of the endpoints. -/
private theorem eventually_defect_lower {K : Field} {p p' : ℝ × ℝ} (hp : p.2 < p'.2)
    {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hne : ∀ q ∈ Q, p.2 < q.2 ∧ q.2 < p'.2 ∧ defect (K, p, p') q ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ c in 𝓝 (K, p, p'), ∀ q ∈ Q, κ < |defect c q| := by
  refine hQ.induction_on (p := fun S => ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ c in 𝓝 (K, p, p'),
    ∀ q ∈ S, κ < |defect c q|) ⟨1, one_pos, .of_forall fun _ _ h => h.elim⟩ ?_ ?_ fun q hq => ?_
  · rintro S S' hS ⟨κ, hκ, h⟩
    exact ⟨κ, hκ, h.mono fun c hc q hq => hc q (hS hq)⟩
  · rintro S S' ⟨κ, hκ, h⟩ ⟨κ', hκ', h'⟩
    refine ⟨min κ κ', lt_min hκ hκ', ?_⟩
    filter_upwards [h, h'] with c hc hc' q hq
    exact hq.elim (fun hq => (min_le_left _ _).trans_lt (hc q hq))
      fun hq => (min_le_right _ _).trans_lt (hc' q hq)
  · obtain ⟨h₁, h₂, h₃⟩ := hne q hq
    have hc : ContinuousAt (fun a : (Field × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => |defect a.1 a.2|)
        ((K, p, p'), q) := by
      have hsub {f : (Field × (ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) → Field × (ℝ × ℝ) × (ℝ × ℝ)}
          (hf : Continuous f) (h : (f ((K, p, p'), q)).2.1.2 < (f ((K, p, p'), q)).2.2.2) :
          ContinuousAt (fun a => pairEval (f a).1 (f a).2.1 (f a).2.2) ((K, p, p'), q) :=
        (continuousAt_pairEval h).comp (f := f) hf.continuousAt
      exact (((hsub (f := fun a => a.1) (by fun_prop) hp).sub
        (hsub (f := fun a => (a.1.1, a.1.2.1, a.2)) (by fun_prop) h₁)).sub
          (hsub (f := fun a => (a.1.1, a.2, a.1.2.2)) (by fun_prop) h₂)).abs
    have hpos : 0 < |defect (K, p, p') q| := abs_pos.2 h₃
    have hev := hc.eventually (lt_mem_nhds (half_lt_self hpos))
    rw [nhds_prod_eq, eventually_prod_iff] at hev
    obtain ⟨A, hA, B, hB, hAB⟩ := hev
    exact ⟨{q | B q}, mem_nhdsWithin_of_mem_nhds hB, _, half_pos hpos,
      hA.mono fun c hc q hq => hAB hc hq⟩

/-- The defect of the interpolated field at a visit is the defect of the rewards. -/
private theorem abs_defect_visit_le {n : ℕ+} (g : SmoothSlopeCost) {θ : Slope} {U : LatticeUnits}
    {w : Config 1} {u v z : Vertex 1} {ε : ℝ} (hz : z ∈ nearVisits n U w u v ε)
    (huz : u.1 < z.1) (hzv : z.1 < v.1) :
    |defect (latticeField n g θ U w, latticeCoordinates n θ U u, latticeCoordinates n θ U v)
      (latticeCoordinates n θ U z)| ≤ ε := by
  have hval {a b : Vertex 1} (h : a.1 < b.1) :
      pairEval (latticeField n g θ U w) (latticeCoordinates n θ U a) (latticeCoordinates n θ U b) =
        latticeReward n g θ U w a b := by
    rw [← km4_field_at_lattice_pair n g θ U w a b h]
    exact pairEval_of_lt _ (latticePairPoint n θ U a b h).2
  obtain ⟨p, hp, hzp⟩ := hz
  obtain ⟨a, b, rfl⟩ := exists_split hzp
  have h₁ := latticeReward_sub_le_walkReward g θ hp
  rw [walkReward_append] at h₁
  have h₂ := walkReward_le_latticeReward n g θ U w a
  have h₃ := walkReward_le_latticeReward n g θ U w b
  have h₄ := km4_compose_reward_le n g θ U w u z v
  rw [defect]
  dsimp only
  rw [hval (huz.trans hzv), hval huz, hval hzv, abs_of_nonneg (by linarith only [h₄])]
  linarith only [h₁, h₂, h₃]

/-- Every visit outside the exceptional events is close to the graph, once the interpolated
field is close to `K` and the scale is large. -/
theorem visits_near_graph (g : SmoothSlopeCost) {θ : ℕ+ → Slope} {U : ℕ+ → LatticeUnits}
    {u v : ℕ+ → Vertex 1} {x s y t : ℝ} (hst : s < t)
    (hu : Tendsto (fun n => latticeCoordinates n (θ n) (U n) (u n)) atTop (𝓝 (x, s)))
    (hv : Tendsto (fun n => latticeCoordinates n (θ n) (U n) (v n)) atTop (𝓝 (y, t)))
    {e : ℕ+ → ℝ} (he : Tendsto e atTop (𝓝 0)) {E : ℕ+ → Set (Config 1)} {R : ℝ}
    (hstrip : ∀ᶠ n in atTop, ∀ w ∉ E n, ∀ z ∈ nearVisits n (U n) w (u n) (v n) (e n),
      (u n).1 ≤ z.1 → z.1 ≤ (v n).1 → |(latticeCoordinates n (θ n) (U n) z).1| ≤ R)
    (hstart : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ w ∉ E n,
      ∀ z ∈ nearVisits n (U n) w (u n) (v n) (e n), (latticeCoordinates n (θ n) (U n) z).2 ≤
        (latticeCoordinates n (θ n) (U n) (u n)).2 + δ →
          dist (latticeCoordinates n (θ n) (U n) z)
            (latticeCoordinates n (θ n) (U n) (u n)) ≤ η)
    (hend : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ w ∉ E n,
      ∀ z ∈ nearVisits n (U n) w (u n) (v n) (e n), (latticeCoordinates n (θ n) (U n) (v n)).2 - δ ≤
        (latticeCoordinates n (θ n) (U n) z).2 →
          dist (latticeCoordinates n (θ n) (U n) z)
            (latticeCoordinates n (θ n) (U n) (v n)) ≤ η)
    {K : Field} {π : ℝ → ℝ} (hπ : IsUniqueGeodesic K x s y t hst π) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ V ∈ 𝓝 K, ∀ᶠ n in atTop, ∀ w ∉ E n, latticeField n g (θ n) (U n) w ∈ V →
      ∀ z ∈ nearVisits n (U n) w (u n) (v n) (e n),
        ∃ r ∈ Icc s t, dist (latticeCoordinates n (θ n) (U n) z) (π r, r) ≤ ρ := by
  obtain ⟨δ₁, hδ₁, hstart⟩ := hstart (ρ / 2) (half_pos hρ)
  obtain ⟨δ₂, hδ₂, hend⟩ := hend (ρ / 2) (half_pos hρ)
  let Q : Set (ℝ × ℝ) := (Icc (-R) R ×ˢ Icc (s + δ₁ / 2) (t - δ₂ / 2)) ∩
    ⋂ r ∈ Icc s t, {q | ρ ≤ dist q (π r, r)}
  have hQ : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_biInter fun r _ => isClosed_le continuous_const (by fun_prop))
  have hne : ∀ q ∈ Q, s < q.2 ∧ q.2 < t ∧ defect (K, (x, s), (y, t)) q ≠ 0 := by
    rintro ⟨a, r⟩ ⟨⟨-, hr⟩, hfar⟩
    have hr₁ : s < r := by linarith only [hr.1, hδ₁]
    have hr₂ : r < t := by linarith only [hr.2, hδ₂]
    refine ⟨hr₁, hr₂, fun h₀ => ?_⟩
    rw [defect] at h₀
    dsimp only at h₀
    rw [pairEval_of_lt K (p := (x, s)) (q := (y, t)) hst,
      pairEval_of_lt K (p := (x, s)) (q := (a, r)) hr₁,
      pairEval_of_lt K (p := (a, r)) (q := (y, t)) hr₂] at h₀
    have ha : a = π r := (hπ.2.2.2 r ⟨hr₁, hr₂⟩ a).1 (by
      unfold fieldAt
      linarith only [h₀])
    have h := mem_iInter₂.1 hfar r ⟨hr₁.le, hr₂.le⟩
    rw [mem_ofPred_eq, ha, dist_self] at h
    exact h.not_gt hρ
  obtain ⟨κ, hκ, hdef⟩ := eventually_defect_lower (K := K) (p := (x, s)) (p' := (y, t)) hst hQ hne
  rw [nhds_prod_eq, eventually_prod_iff] at hdef
  obtain ⟨A, hA, B, hB, hAB⟩ := hdef
  refine ⟨{K | A K}, hA, ?_⟩
  filter_upwards [hstrip, hstart, hend, (hu.prodMk_nhds hv).eventually hB,
    he.eventually_lt_const hκ, hu.eventually (Metric.closedBall_mem_nhds _ (half_pos hρ)),
    hv.eventually (Metric.closedBall_mem_nhds _ (half_pos hρ)),
    hu.snd_nhds.eventually_const_le (show s - δ₁ / 2 < s by linarith only [hδ₁]),
    hv.snd_nhds.eventually_le_const (show t < t + δ₂ / 2 by linarith only [hδ₂])]
    with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ w hw hK z hz
  by_contra! hfar
  have hz₁ : (latticeCoordinates n (θ n) (U n) (u n)).2 + δ₁ <
      (latticeCoordinates n (θ n) (U n) z).2 := by
    refine not_le.1 fun h => (hfar s (left_mem_Icc.2 hst.le)).not_ge ?_
    rw [hπ.2.1]
    exact (dist_triangle _ _ _).trans ((add_le_add (h₂ w hw z hz h) h₆).trans_eq (add_halves ρ))
  have hz₂ : (latticeCoordinates n (θ n) (U n) z).2 <
      (latticeCoordinates n (θ n) (U n) (v n)).2 - δ₂ := by
    refine not_le.1 fun h => (hfar t (right_mem_Icc.2 hst.le)).not_ge ?_
    rw [hπ.2.2.1]
    exact (dist_triangle _ _ _).trans ((add_le_add (h₃ w hw z hz h) h₇).trans_eq (add_halves ρ))
  have huz : (u n).1 < z.1 := not_le.1 fun h => by
    have := (coordinates_snd_le n (θ n) (U n)).2 h
    linarith only [this, hz₁, hδ₁]
  have hzv : z.1 < (v n).1 := not_le.1 fun h => by
    have := (coordinates_snd_le n (θ n) (U n)).2 h
    linarith only [this, hz₂, hδ₂]
  have hmem : latticeCoordinates n (θ n) (U n) z ∈ Q :=
    ⟨⟨abs_le.1 (h₁ w hw z hz huz.le hzv.le), by linarith only [hz₁, h₈],
      by linarith only [hz₂, h₉]⟩, mem_iInter₂.2 fun r hr => (hfar r hr).le⟩
  exact ((hAB hK h₄ _ hmem).trans_le (abs_defect_visit_le g hz huz hzv)).not_gt h₅

end FPPFluctuations.Landscape.NearGeodesics

end
