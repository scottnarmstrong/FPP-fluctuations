module

public import FPPFluctuations.Landscape.Main.Rank.Confine.LocalMax
public import FPPFluctuations.Landscape.Main.Rank.Couple.Cells
import FPPFluctuations.Landscape.Main.Rank.Clip.Local
import FPPFluctuations.Landscape.Main.Rank.Clip.Profile
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Compact spatial approximation of the confined perturbation, uniformly over
the central interval, with the grid chosen from the field marginal (ls:555–590). -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Rank

open KPZDirectedLandscape

private theorem couple_bracketing_grid {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ Y : Finset ℝ, (↑Y : Set ℝ) ⊆ Icc a b ∧
      ∀ y ∈ Icc a b, ∃ u ∈ Y, ∃ v ∈ Y, u ≤ y ∧ y ≤ v ∧ v - u ≤ δ := by
  classical
  let M := ⌊(b - a) / δ⌋₊ + 2
  let node (i : ℕ) := min b (a + (i : ℝ) * δ)
  refine ⟨(Finset.range M).image node, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨le_min hab (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
  intro y hy
  let j := ⌊(y - a) / δ⌋₊
  have hj : j ≤ ⌊(b - a) / δ⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hy.2 a) hδ.le)
  have hlo := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hy.1) hδ.le))
  have hhi := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((y - a) / δ))
  have hleft : a + (j : ℝ) * δ ≤ y := by linarith only [hlo]
  have hright : y ≤ a + ((j + 1 : ℕ) : ℝ) * δ := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hhi]
  refine ⟨node j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by dsimp [M]; omega), rfl⟩,
    node (j + 1), Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by dsimp [M]; omega), rfl⟩,
    (min_le_right _ _).trans hleft, le_min hy.2 hright, ?_⟩
  dsimp only [node]
  rw [min_eq_right (hleft.trans hy.2), Nat.cast_add, Nat.cast_one]
  linarith only [min_le_right b (a + ((j : ℝ) + 1) * δ)]

private def couplePerturbation (h : C(ℝ, ℝ)) (t : ℝ) (ht : 0 < t)
    (K : Field) (p : ℝ × ℝ) : ℝ :=
  h p.1 + fieldAt K 0 t ht p.1 p.2 - h p.2

private theorem continuous_couplePerturbation (h : C(ℝ, ℝ)) (t : ℝ) (ht : 0 < t)
    (K : Field) : Continuous (couplePerturbation h t ht K) := by
  unfold couplePerturbation fieldAt
  exact ((h.continuous.comp continuous_fst).add
    (K.continuous.comp ((continuous_fst.prodMk
      (continuous_const.prodMk (continuous_snd.prodMk continuous_const))).subtype_mk _))).sub
    (h.continuous.comp continuous_snd)

private theorem continuous_couplePerturbation_field (h : C(ℝ, ℝ)) (t : ℝ) (ht : 0 < t)
    (p : ℝ × ℝ) : Continuous (fun K : Field => couplePerturbation h t ht K p) :=
  (continuous_const.add (continuous_eval_const _)).sub continuous_const

private theorem couple_uniform_event (μ : FieldLaw) (h : C(ℝ, ℝ)) (t : ℝ) (ht : 0 < t)
    (B η ξ δ₀ : ℝ) (hη : 0 < η) (hξ : 0 < ξ) (hδ₀ : 0 < δ₀) :
    ∃ (δ : ℝ) (E : Set Field), 0 < δ ∧ δ ≤ δ₀ ∧ MeasurableSet E ∧
      (μ : Measure Field) Eᶜ ≤ ENNReal.ofReal ξ ∧
      ∀ K ∈ E, ∀ p ∈ (Icc (-B) B ×ˢ Icc (-B) B), ∀ q ∈ (Icc (-B) B ×ˢ Icc (-B) B),
        dist p q ≤ 2 * δ → |couplePerturbation h t ht K p - couplePerturbation h t ht K q| ≤ η := by
  let T : Set (ℝ × ℝ) := Icc (-B) B ×ˢ Icc (-B) B
  let s (n : ℕ) : ℝ := min δ₀ (1 / (↑n + 1))
  let E (n : ℕ) : Set Field := {K | ∀ p ∈ T, ∀ q ∈ T, dist p q ≤ 2 * s n →
    |couplePerturbation h t ht K p - couplePerturbation h t ht K q| ≤ η}
  have hclosed (n : ℕ) : IsClosed (E n) := by
    have heq : E n = ⋂ (v : {p : T × T // dist (p.1 : ℝ × ℝ) p.2 ≤ 2 * s n}),
        {K | |couplePerturbation h t ht K v.val.1 - couplePerturbation h t ht K v.val.2| ≤ η} := by
      ext K
      simp only [E, mem_ofPred_eq, mem_iInter, Subtype.forall, Prod.forall]
    rw [heq]
    exact isClosed_iInter fun v => isClosed_le
      (((continuous_couplePerturbation_field h t ht v.val.1).sub
        (continuous_couplePerturbation_field h t ht v.val.2)).abs) continuous_const
  have hmono : Monotone E := by
    intro n m hnm K hK p hp q hq hd
    apply hK p hp q hq
    refine hd.trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) (by norm_num))
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
  have hcov : (⋂ n, (E n)ᶜ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro K hK
    obtain ⟨ε, hε, hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (continuous_couplePerturbation h t ht K).continuousOn) η hη
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
    have hEn : K ∈ E n := by
      intro p hp q hq hd
      rw [← Real.dist_eq]
      exact hmod p hp q hq (hd.trans (by
        have hsn := (min_le_right δ₀ (1 / ((n : ℝ) + 1))).trans hn.le
        linarith only [hsn]))
    exact (mem_iInter.mp hK n) hEn
  have hlim := tendsto_measure_iInter_atTop (μ := (μ : Measure Field))
    (fun n => (hclosed n).measurableSet.compl.nullMeasurableSet)
    (fun _ _ hnm => compl_subset_compl.mpr (hmono hnm)) ⟨0, measure_ne_top _ _⟩
  rw [hcov, measure_empty] at hlim
  have hev := hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hξ))
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨s n, E n, lt_min hδ₀ (by positivity), min_le_left _ _, (hclosed n).measurableSet,
    hn.le, fun _ hK => hK⟩

private theorem couple_adjacent {Y : Finset ℝ} {y δ : ℝ}
    (hm : ∃ u ∈ Y, ∃ v ∈ Y, u ≤ y ∧ y ≤ v ∧ v - u ≤ δ) :
    ∃ u v : Y, (u : ℝ) ≤ y ∧ y ≤ v ∧ (v : ℝ) - u ≤ δ ∧
      Disjoint (↑Y : Set ℝ) (Ioo (u : ℝ) v) := by
  classical
  obtain ⟨u, hu, v, hv, huy, hyv, hd⟩ := hm
  let A := Y.filter (· ≤ y)
  let B := Y.filter (y ≤ ·)
  have hA : A.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, huy⟩⟩
  have hB : B.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, hyv⟩⟩
  have hl := Finset.mem_filter.mp (A.max'_mem hA)
  have hr := Finset.mem_filter.mp (B.min'_mem hB)
  refine ⟨⟨_, hl.1⟩, ⟨_, hr.1⟩, hl.2, hr.2, ?_, Set.disjoint_left.mpr ?_⟩
  · exact (sub_le_sub (B.min'_le v (Finset.mem_filter.mpr ⟨hv, hyv⟩))
      (A.le_max' u (Finset.mem_filter.mpr ⟨hu, huy⟩))).trans hd
  · intro x hx hx'
    rcases le_total x y with hxy | hyx
    · exact (not_lt_of_ge (A.le_max' x (Finset.mem_filter.mpr ⟨hx, hxy⟩))) hx'.1
    · exact (not_lt_of_ge (B.min'_le x (Finset.mem_filter.mpr ⟨hx, hyx⟩))) hx'.2

private theorem couple_taper_one {L y : ℝ} (hy : |y| ≤ L) :
    max 0 (min 1 (L + 1 - |y|)) = 1 := by
  rw [min_eq_left (by linarith only [hy]), max_eq_right zero_le_one]

private theorem couple_affine_error {u v g e s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hu : |u - g| ≤ e) (hv : |v - g| ≤ e) :
    |(1 - s) * u + s * v - g| ≤ e := by
  rw [show (1 - s) * u + s * v - g = (1 - s) * (u - g) + s * (v - g) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs₁), abs_of_nonneg hs₀]
  calc
    _ ≤ (1 - s) * e + s * e := by gcongr
    _ = _ := by ring

/-- Uniform central approximation on one coupling, with an exception bound
independent of the requested spatial accuracy. -/
theorem rank_exists_central_coupling (μ : FieldLaw) (hgeom : criterion_geometry μ)
    (hloc : criterion_local μ) (A γ m : ℝ) (hA : 1 ≤ A) (hγ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ C₀ > (0 : ℝ), ∀ p > (0 : ℝ), ∃ D t₀ : ℝ, 0 < D ∧ 0 < t₀ ∧
      ∀ (t : ℝ) (ht : 0 < t), t < t₀ → ∀ h ∈ rankBarrierClass A γ m,
        let L := Real.log (1 / t) ^ 2
        let r := t ^ ((1 : ℝ) / 4)
        let d := t ^ (γ / 8)
        ∀ η > (0 : ℝ), ∃ (N : ℕ) (z : Fin N → ℝ)
          (Q : ProbabilityMeasure (Field × (Fin N → ℝ)))
          (G : (Fin N → ℝ) → C(ℝ, ℝ)), let P := (Q : Measure _)
          P.map Prod.fst = (μ : Measure Field) ∧
          iIndepFun (fun i w => w.2 i) P ∧ Measurable G ∧
          (∀ w w', w ≤ w' → ∀ y, G w y ≤ G w' y) ∧ (∀ w y, |G w y - h y| ≤ d) ∧
          (∀ i w w', (∀ j, j ≠ i → w j = w' j) →
            ∀ y, C₀ * r < |y - z i| → G w y = G w' y) ∧
          P {w | ∃ y, |y| ≤ L ∧ η < |G w.2 y -
            (Single.forwardAction w.1 0 t ht (fun x => (h x : EReal)) y).toReal|} ≤
            ENNReal.ofReal (D * t ^ p) := by
  classical
  obtain ⟨c, hc, hcell⟩ := rank_exists_cell_coupling μ hloc
  refine ⟨c + 2, by positivity, fun p hp => ?_⟩
  obtain ⟨D₁, t₁, hD₁, ht₁, hcell⟩ := hcell p hp
  obtain ⟨D₂, t₂, hD₂, ht₂, hconf⟩ := rank_shortTime_confine μ hgeom A γ m hA hγ hγ₁ p hp
  refine ⟨D₁ + D₂ + 1, min t₁ t₂, by positivity, lt_min ht₁ ht₂, ?_⟩
  intro t ht htt h hh L r d η hη
  have htpos (v : ℝ) : 0 < t ^ v := Real.rpow_pos_of_pos ht _
  have hr : 0 < r := htpos _
  have hd : 0 ≤ d := (htpos _).le
  have hL : 0 ≤ L := sq_nonneg _
  let B := L + 1 + r
  let e := η / 2
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨E, hEm, hEp, hE⟩ := hconf t ht (htt.trans_le (min_le_right _ _)) h hh
  obtain ⟨δ, U, hδ, hδr, hUm, hUp, hU⟩ :=
    couple_uniform_event μ h t ht B e (t ^ p) r he (htpos _) hr
  obtain ⟨Y, hY, hYm⟩ := couple_bracketing_grid (rank_grid_bounds_order hL) hδ
  obtain ⟨R, hR, hRm⟩ := couple_bracketing_grid (show -r ≤ r by linarith only [hr]) hδ
  let X := (Y.product R).image (fun v => v.1 + v.2)
  have hX (x : X) : |(x : ℝ)| ≤ B := by
    obtain ⟨⟨u, v⟩, huv, hx⟩ := Finset.mem_image.mp x.property
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    have huB : |u| ≤ L + 1 := abs_le.mpr (hY hu)
    have hvr : |v| ≤ r := abs_le.mpr (hR hv)
    rw [← hx]
    exact (abs_add_le _ _).trans (add_le_add huB hvr)
  have hxmem (u : Y) (v : R) : (u : ℝ) + v ∈ X :=
    Finset.mem_image.mpr ⟨((u : ℝ), (v : ℝ)), Finset.mem_product.mpr ⟨u.property, v.property⟩, rfl⟩
  have hnear (u : Y) : ∃ x : X, |(x : ℝ) - u| ≤ r := by
    obtain ⟨v, hv, -⟩ := hRm 0 ⟨by linarith only [hr], hr.le⟩
    refine ⟨⟨(u : ℝ) + v, hxmem u ⟨v, hv⟩⟩, ?_⟩
    simpa only [add_sub_cancel_left] using (abs_le.mpr (hR hv) : |v| ≤ r)
  let J := Σ u : Y, {x : X // |(x : ℝ) - (u : ℝ)| ≤ r}
  let idx := Fintype.equivFin J
  let x (j : Fin (Fintype.card J)) := ((idx.symm j).2.val : ℝ)
  let y (j : Fin (Fintype.card J)) := ((idx.symm j).1 : ℝ)
  obtain ⟨N, z, Q, F, hmap, hind, hF, hFbad⟩ := hcell t ht
    (htt.trans_le (min_le_left _ _)) x y (fun j => hX (idx.symm j).2.val)
    (fun j => (idx.symm j).2.property) e he
  let P := (Q : Measure (Field × (Fin N → ℝ)))
  have hxidx (u : Y) (v : {x : X // |(x : ℝ) - (u : ℝ)| ≤ r}) :
      x (idx (⟨u, v⟩ : J)) = (v.val : ℝ) :=
    congrArg (fun j : J => (j.2.val : ℝ)) (idx.symm_apply_apply _)
  have hyidx (u : Y) (v : {x : X // |(x : ℝ) - (u : ℝ)| ≤ r}) :
      y (idx (⟨u, v⟩ : J)) = (u : ℝ) :=
    congrArg (fun j : J => (j.1 : ℝ)) (idx.symm_apply_apply _)
  let S (u : Y) (v : {x : X // |(x : ℝ) - (u : ℝ)| ≤ r})
      (w : LocalIndices z (v.val : ℝ) (c * r) → ℝ) : ℝ :=
    F (idx ⟨u, v⟩) (fun i => w ⟨i.val, by simpa only [hxidx] using i.property⟩)
  have hS (u : Y) (v : {x : X // |(x : ℝ) - (u : ℝ)| ≤ r}) :
      Measurable (S u v) ∧ Monotone (S u v) :=
    ⟨(hF _).1.comp (Measurable.of_eval fun _ => measurable_pi_apply _),
      fun _ _ hab => (hF _).2 fun i => hab ⟨i.val, by
        simpa only [hxidx] using i.property⟩⟩
  obtain ⟨G, hGm, hGmono, hGd, _, hGloc, hGnode, hGgap⟩ :=
    rank_exists_clipped_gridProfile z X Y L r d c hL hr hd hc.le hY
      (fun a ha => by
        obtain ⟨u, hu, v, hv, hu', hv', hlen⟩ := hYm a ha
        exact ⟨u, hu, v, hv, hu', hv', hlen.trans hδr⟩) hnear h S hS
  refine ⟨N, z, Q, G, hmap, hind, hGm, hGmono, hGd, hGloc, ?_⟩
  let bad : Set (Field × (Fin N → ℝ)) :=
    {w | ∃ j, e < |F j (fun i => w.2 i) - fieldAt w.1 0 t ht (x j) (y j)|}
  have hgood (w : Field × (Fin N → ℝ)) (hwE : w.1 ∈ E) (hwU : w.1 ∈ U)
      (hwF : w ∉ bad) (a : ℝ) (ha : |a| ≤ L) :
      |G w.2 a - (Single.forwardAction w.1 0 t ht (fun v => (h v : EReal)) a).toReal| ≤ η := by
    obtain ⟨b, hb, hmax, hclose⟩ := hE w.1 hwE a (ha.trans (by linarith))
    let g := h b + fieldAt w.1 0 t ht b a
    have hg : Single.forwardAction w.1 0 t ht (fun v => (h v : EReal)) a = (g : EReal) := by
      unfold Single.forwardAction
      simp only [← EReal.coe_add]
      exact le_antisymm (iSup_le fun v => EReal.coe_le_coe_iff.mpr (hmax v))
        (le_iSup (fun v => ((h v + fieldAt w.1 0 t ht v a : ℝ) : EReal)) b)
    have hb' : |b - a| ≤ r := abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2]⟩
    have hbB : |b| ≤ B := by
      have htri : |b| ≤ |b - a| + |a| := by simpa only [sub_zero] using abs_sub_le b a 0
      have hh' := htri.trans (add_le_add hb' ha)
      dsimp [B]
      linarith only [hh']
    have haB : |a| ≤ B := ha.trans (by dsimp [B]; linarith only [hr])
    have hn (u : Y) (hua : |(u : ℝ) - a| ≤ δ) :
        |rankClippedNode d h S w.2 u - (g - h a)| ≤ η := by
      have huB : |(u : ℝ)| ≤ B := (abs_le.mpr (hY u.property) : |(u : ℝ)| ≤ L + 1).trans
        (by dsimp [B]; linarith only [hr])
      let I := {v : X // |(v : ℝ) - (u : ℝ)| ≤ r}
      obtain ⟨v, hv, hvr, hwv, h₁, h₂, h₃⟩ := hRm (b - a) (abs_le.mp hb')
      let v₀ : I := ⟨⟨(u : ℝ) + v, hxmem u ⟨v, hv⟩⟩, by
        simpa only [add_sub_cancel_left] using (abs_le.mpr (hR hv) : |v| ≤ r)⟩
      let : Nonempty I := ⟨v₀⟩
      let f (v : I) := h v.val + S u v (fun i => w.2 i)
      have hs (v : I) : |S u v (fun i => w.2 i) - fieldAt w.1 0 t ht v.val u| ≤ e := by
        apply le_of_not_gt
        intro hhbad
        apply hwF
        refine ⟨idx ⟨u, v⟩, ?_⟩
        simpa only [hxidx, hyidx, S] using hhbad
      have hm (v : I) (hv : |(v.val : ℝ) - b| ≤ 2 * δ) :
          |couplePerturbation h t ht w.1 (v.val, u) -
            couplePerturbation h t ht w.1 (b, a)| ≤ e :=
        hU _ hwU _ ⟨abs_le.mp (hX v.val), abs_le.mp huB⟩ _
          ⟨abs_le.mp hbB, abs_le.mp haB⟩ (by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            exact max_le hv (hua.trans (by linarith only [hδ])))
      have hv₀b : |(v₀.val : ℝ) - b| ≤ 2 * δ := by
        have hvel : |v - (b - a)| ≤ δ := abs_le.mpr ⟨by linarith only [h₂, h₃], by linarith only [h₁, hδ]⟩
        change |(u : ℝ) + v - b| ≤ 2 * δ
        rw [show (u : ℝ) + v - b = (u - a) + (v - (b - a)) by ring]
        exact (abs_add_le _ _).trans (by linarith only [hua, hvel])
      have hlow : g - h a - η ≤ (⨆ v : I, f v) - h u := by
        have hterm := Finite.le_ciSup f v₀
        have hmod := (abs_le.mp (hm v₀ hv₀b)).1
        have hval := (abs_le.mp (hs v₀)).1
        dsimp only [couplePerturbation] at hmod
        dsimp only [f] at hterm
        dsimp only [g, e] at *
        linarith only [hterm, hmod, hval]
      have hhigh : (⨆ v : I, f v) - h u ≤ g - h a + η := by
        apply sub_le_iff_le_add.mpr
        apply ciSup_le
        intro v
        have hp := hU _ hwU (v.val, (u : ℝ)) ⟨abs_le.mp (hX v.val), abs_le.mp huB⟩
          (v.val, a) ⟨abs_le.mp (hX v.val), abs_le.mp haB⟩ (by
            rw [dist_prod_same_left, Real.dist_eq]
            exact hua.trans (by linarith only [hδ]))
        have hhmax := hmax v.val
        have hmod := (abs_le.mp hp).2
        have hval := (abs_le.mp (hs v)).2
        dsimp only [f, g, e, couplePerturbation] at *
        linarith only [hhmax, hmod, hval]
      have hglo := (abs_le.mp hclose).1
      have hghi := (abs_le.mp hclose).2
      have hcliplo : g - h a - η ≤ d := by dsimp only [g]; linarith only [hghi, hd, hη]
      have hcliphi : -d ≤ g - h a + η := by dsimp only [g]; linarith only [hglo, hd, hη]
      apply abs_le.mpr
      unfold rankClippedNode
      change -η ≤ max (-d) (min d ((⨆ v : I, f v) - h u)) - (g - h a) ∧
        max (-d) (min d ((⨆ v : I, f v) - h u)) - (g - h a) ≤ η
      exact ⟨by linarith only [(le_min hcliplo hlow).trans (le_max_right (-d) _)],
        by linarith only [max_le hcliphi ((min_le_right d _).trans hhigh)]⟩
    rw [hg, EReal.toReal_coe]
    obtain ⟨u, v, hua, hav, hvu, hgap⟩ :=
      couple_adjacent (hYm a (abs_le.mp (ha.trans (by linarith))))
    by_cases huv : (u : ℝ) < v
    · have hdu : |(u : ℝ) - a| ≤ δ := by rw [abs_of_nonpos (sub_nonpos.mpr hua)]; linarith only [hav, hvu]
      have hdv : |(v : ℝ) - a| ≤ δ := by rw [abs_of_nonneg (sub_nonneg.mpr hav)]; linarith only [hua, hvu]
      let s := (a - u) / (v - u)
      have hs₀ : 0 ≤ s := div_nonneg (sub_nonneg.mpr hua) (sub_nonneg.mpr huv.le)
      have hs₁ : s ≤ 1 := (div_le_one (sub_pos.mpr huv)).mpr (sub_le_sub_right hav _)
      have heq := hGgap w.2 u v huv hgap a ⟨hua, hav⟩
      rw [couple_taper_one ha, one_mul] at heq
      change G w.2 a - h a = (1 - s) * rankClippedNode d h S w.2 u +
        s * rankClippedNode d h S w.2 v at heq
      rw [show G w.2 a - g = (G w.2 a - h a) - (g - h a) by ring, heq]
      exact couple_affine_error hs₀ hs₁ (hn u hdu) (hn v hdv)
    · have hau : a = (u : ℝ) := hua.antisymm' (hav.trans (le_of_not_gt huv))
      subst a
      have heq := hGnode w.2 u
      rw [couple_taper_one ha, one_mul] at heq
      change G w.2 u = h u + rankClippedNode d h S w.2 u at heq
      rw [heq, show h u + rankClippedNode d h S w.2 u - g =
        rankClippedNode d h S w.2 u - (g - h u) by ring]
      exact hn u (by simpa only [sub_self, abs_zero] using hδ.le)
  have hpull (T : Set Field) (hT : MeasurableSet T) :
      P (Prod.fst ⁻¹' T) = (μ : Measure Field) T := by
    rw [← Measure.map_apply measurable_fst hT, hmap]
  have hsubset : {w | ∃ a : ℝ, |a| ≤ L ∧ η < |G w.2 a -
        (Single.forwardAction w.1 0 t ht (fun v => (h v : EReal)) a).toReal|} ⊆
      (Prod.fst ⁻¹' Eᶜ ∪ Prod.fst ⁻¹' Uᶜ) ∪ bad := by
    intro w hw
    by_contra hb
    obtain ⟨a, ha, hbad⟩ := hw
    simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hb
    exact hbad.not_ge (hgood w hb.1.1 hb.1.2 hb.2 a ha)
  calc
    _ ≤ P ((Prod.fst ⁻¹' Eᶜ ∪ Prod.fst ⁻¹' Uᶜ) ∪ bad) := measure_mono hsubset
    _ ≤ ((μ : Measure Field) Eᶜ + (μ : Measure Field) Uᶜ) + P bad := by
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      rw [← hpull Eᶜ hEm.compl, ← hpull Uᶜ hUm.compl]
      exact measure_union_le _ _
    _ ≤ (ENNReal.ofReal (D₂ * t ^ p) + ENNReal.ofReal (t ^ p)) + ENNReal.ofReal (D₁ * t ^ p) :=
      add_le_add (add_le_add hEp hUp) hFbad
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (htpos p).le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end FPPFluctuations.Landscape.Rank
