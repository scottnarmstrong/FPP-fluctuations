module

public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Landscape.Main.Lattice.Cover.Walk
import FPPFluctuations.Landscape.Main.Lattice.Nodal.Values
import FPPFluctuations.Landscape.Main.Lattice.Stationary.RoundedShift
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Lattice.StrictCmp.Passage
import KPZDirectedLandscape.FieldProbability.Moving.Mapping
import KPZDirectedLandscape.FieldProbability.Weak.Polish
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Portmanteau for finite lists of moving lattice endpoints in the linear
walk estimate of ls:940–947. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open KPZDirectedLandscape.FieldProbability
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem km4_upper_stencil_finite (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (z : R4up) : (Function.support fun i => latticeStencil n θ U i z).Finite := by
  let N := ((n : ℕ) : ℝ)
  let A := U.transverse * N ^ ((2 : ℝ) / 3)
  let T := |N * z.1.2.1| + |N * z.1.2.2.2| + 1
  let B : ℤ := ⌈T + |A * z.1.1| + |A * z.1.2.2.1| + |(θ : ℝ)| * T + 1⌉
  refine (Set.Finite.pi' fun _ : Fin 4 => finite_Icc (-B) B).subset ?_
  intro i hi j
  have hweight (k : Fin 4) :
      |(![N * z.1.2.1, A * z.1.1 + (θ : ℝ) * i 0,
        N * z.1.2.2.2, A * z.1.2.2.1 + (θ : ℝ) * i 2] : Fin 4 → ℝ) k - i k| < 1 := by
    by_contra! h
    apply hi
    unfold latticeStencil
    exact Finset.prod_eq_zero (Finset.mem_univ k) (max_eq_left (sub_nonpos.mpr h))
  have bound (p : ℤ) (r : ℝ) (h : |r - (p : ℝ)| < 1) : |(p : ℝ)| ≤ |r| + 1 := by
    have hle := abs_sub_abs_le_abs_sub (p : ℝ) r
    rw [abs_sub_comm (p : ℝ) r] at hle
    linarith only [hle, h]
  have h0 : |(i 0 : ℝ)| ≤ T := (bound _ _ (hweight 0)).trans
    (by dsimp [T]; linarith only [abs_nonneg (N * z.1.2.2.2)])
  have h2 : |(i 2 : ℝ)| ≤ T := (bound _ _ (hweight 2)).trans
    (by dsimp [T]; linarith only [abs_nonneg (N * z.1.2.1)])
  have hB := Int.le_ceil (T + |A * z.1.1| + |A * z.1.2.2.1| + |(θ : ℝ)| * T + 1)
  change _ ≤ (B : ℝ) at hB
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have cap (y : ℝ) (k l : Fin 4) (hk : |(i k : ℝ)| ≤ T)
      (hy : |A * y| ≤ |A * z.1.1| + |A * z.1.2.2.1|)
      (hl : |A * y + (θ : ℝ) * i k - i l| < 1) : |(i l : ℝ)| ≤ (B : ℝ) := by
    apply (bound _ _ hl).trans
    have hm := mul_le_mul_of_nonneg_left hk (abs_nonneg (θ : ℝ))
    have hadd := abs_add_le (A * y) ((θ : ℝ) * i k)
    rw [abs_mul (θ : ℝ)] at hadd
    linarith only [hB, hT, hy, hm, hadd]
  have hj : |(i j : ℝ)| ≤ (B : ℝ) := by
    have hTB : T ≤ (B : ℝ) := le_trans (by
      linarith only [abs_nonneg (A * z.1.1), abs_nonneg (A * z.1.2.2.1),
        mul_nonneg (abs_nonneg (θ : ℝ)) hT]) hB
    fin_cases j
    · exact h0.trans hTB
    · exact cap _ 0 1 h0 (le_add_of_nonneg_right (abs_nonneg _)) (hweight 1)
    · exact h2.trans hTB
    · exact cap _ 2 3 h2 (le_add_of_nonneg_left (abs_nonneg _)) (hweight 3)
  exact ⟨by exact_mod_cast (abs_le.mp hj).1, by exact_mod_cast (abs_le.mp hj).2⟩

local instance : LocallyCompactSpace R4up :=
  (isOpen_lt
    (f := fun z : ℝ × ℝ × ℝ × ℝ => z.2.1)
    (g := fun z => z.2.2.2) (by fun_prop) (by fun_prop)).locallyCompactSpace

private theorem km4_upper_measurable_field (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) : Measurable (latticeField n g θ U) := by
  classical
  refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
  let support := km4_upper_stencil_finite n θ U z
  let value := fun (w : Config 1) (i : Fin 4 → ℤ) =>
    latticeReward n g θ U w (vtx (i 0) (i 1)) (vtx (i 2) (i 3))
  change Measurable (fun w : Config 1 => ∑ᶠ i, latticeStencil n θ U i z * value w i)
  have heq (w : Config 1) : (∑ᶠ i, latticeStencil n θ U i z * value w i) =
      ∑ i ∈ support.toFinset, latticeStencil n θ U i z * value w i := by
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    change i ∈ support.toFinset
    rw [Set.Finite.mem_toFinset]
    exact fun h => hi (by simp [h])
  simp only [heq]
  refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
  unfold value latticeReward
  exact (measurable_const.sub (CurvatureVariance.Infra.FPP.measurable_passageTime_real _ _)).div_const _


private theorem km4_upper_exists_walk (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) (w : Config 1) (u v : Vertex 1) {B : ℝ}
    (h : B < latticeReward n g θ U w u v) :
    ∃ π : (latticeGraph 1).Walk u v, B <
      (tangentCost g θ (v - u) - (walkCost w π : ℝ)) /
        (U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) := by
  let D := U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  have hD : 0 < D := mul_pos U.height_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hb : B * D < tangentCost g θ (v - u) - (passageTime w u v : ℝ) :=
    (lt_div_iff₀ hD).1 h
  let ε := (tangentCost g θ (v - u) - (passageTime w u v : ℝ) - B * D).toNNReal
  have he : 0 < tangentCost g θ (v - u) - (passageTime w u v : ℝ) - B * D :=
    sub_pos.mpr hb
  obtain ⟨π, hπ⟩ := CurvatureVariance.Infra.FPP.exists_walkCost_lt w u v
    (ε := ε) (Real.toNNReal_pos.mpr he)
  have hπ' : (walkCost w π : ℝ) < (passageTime w u v : ℝ) + (ε : ℝ) := by
    exact_mod_cast hπ
  rw [Real.coe_toNNReal _ he.le] at hπ'
  exact ⟨π, (lt_div_iff₀ hD).2 (by linarith only [hπ'])⟩

private theorem km4_upper_moving_values {ι : Type*} [Fintype ι]
    {νn : ℕ → FieldLaw} {ν : FieldLaw} (hν : Tendsto νn atTop (𝓝 ν))
    {p : ℕ → ι → R4up} {z : ι → R4up}
    (hp : ∀ i, Tendsto (fun j => p j i) atTop (𝓝 (z i))) :
    Tendsto (fun j => (νn j).map (fun (K : Field) i => K (p j i))) atTop
      (𝓝 (ν.map (fun (K : Field) i => K (z i)))) := by
  let : PolishSpace Field := polishSpace_continuousMap_real _
  let ev (x : ι → R4up) : C(Field, ι → ℝ) :=
    ⟨fun K i => K (x i), continuous_pi fun i => continuous_eval_const (x i)⟩
  apply tendsto_map_of_locallyUniformly_tendsto hν (fun j => ev (p j)) (ev z)
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hdist : Continuous fun xf : (ι → R4up) × Field =>
      dist (ev z xf.2) (ev xf.1 xf.2) := by
    apply ((ev z).continuous.comp continuous_snd).dist
    exact continuous_pi fun i =>
      continuous_eval.comp (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst))
  refine (tendsto_pi_nhds.mpr hp).eventually
    (p := fun x => ∀ f ∈ K, dist (ev z f) (ev x f) < ε) ?_
  apply hK.eventually_forall_of_forall_eventually
  intro f _
  exact hdist.continuousAt.eventually_lt continuousAt_const (by simpa only [dist_self] using hε)

/-- The linear threshold at scale `k` in a window of duration `t`. -/
@[expose] noncomputable def km4UpperLine (c C t : ℝ) (k : ℕ) (z : R4up) : ℝ :=
  let K := (k : ℝ) ^ ((1 : ℝ) / 3)
  t ^ ((1 : ℝ) / 3) *
    (C * K ^ 2 - c * K * |z.1.1 - z.1.2.2.1| / t ^ ((2 : ℝ) / 3))

/-- The probability of a strict linear-bound violation on any finite collection
of endpoints strictly inside the initial window and duration cutoff. -/
theorem km4_upper_fixed_scale
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+)
    (hF : UsefulLaw F) (hP : IsIIDWeights P F)
    (hg : IsTimeConstant P g.1) (hs : StrictMono subseq)
    (hl : Tendsto (fun j => let v := θ (subseq j)
      latticeLaw P (subseq j) g v (latticeUnits g σ v (hσ.2.1 v) (hg₂ v))) atTop (𝓝 μ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (t a b : ℝ), 0 < t → ∀ k : ℕ, 1 ≤ k →
      ∀ (m : ℕ) (z : Fin m → R4up),
        (∀ i, (z i).1.1 ∈ Ioo a (a + t ^ ((2 : ℝ) / 3)) ∧
          (z i).1.2.1 ∈ Ioo b (b + t) ∧ (z i).1.2.2.2 - (z i).1.2.1 < t) →
        (μ : Measure Field) {K | ∃ i, km4UpperLine c (2 * C) t k (z i) < K (z i)}
          ≤ ENNReal.ofReal (C * Real.exp (-(c * k))) := by
  obtain ⟨c, C, hc, hC, hwalk⟩ := km4_linear_walk F P g ζ σ hσ hg₂ hF hP hg
  refine ⟨c, C, hc, hC, ?_⟩
  intro t a b ht k hk m z hz
  classical
  let o := OrderIso.pnatIsoNat
  let n : ℕ → ℕ+ := subseq ∘ o.symm
  let v : ℕ → Slope := θ ∘ n
  let U (j : ℕ) := latticeUnits g σ (v j) (hσ.2.1 (v j)) (hg₂ (v j))
  let μn (j : ℕ) := latticeLaw P (n j) g (v j) (U j)
  have hμn : Tendsto μn atTop (𝓝 μ) := hl.comp o.symm.tendsto_atTop
  have hn : Tendsto (fun j => (((n j : ℕ+) : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact (show StrictMono (fun j => (n j : ℕ)) from fun i j hij =>
      (PNat.coe_lt_coe _ _).2 (hs (o.symm.strictMono hij))).tendsto_atTop
  obtain ⟨d, _, hd, _, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  let u j (i : Fin m) := roundedLatticeVertex (n j) (v j) (U j) (z i).1.1 (z i).1.2.1
  let w j (i : Fin m) := roundedLatticeVertex (n j) (v j) (U j) (z i).1.2.2.1 (z i).1.2.2.2
  let xy j := latticeCoordinates (n j) (v j) (U j)
  let r j (i : Fin m) : ℝ × ℝ × ℝ × ℝ :=
    ((xy j (u j i)).1, (xy j (u j i)).2, (xy j (w j i)).1, (xy j (w j i)).2)
  have hr (i : Fin m) : Tendsto (fun j => r j i) atTop (𝓝 (z i).1) := by
    have hu := km4_rounded_shift_tendsto (θ := v) hn hd (fun j => (hbounds (v j)).1)
      (z i).1.1 (z i).1.2.1
    have hw := km4_rounded_shift_tendsto (θ := v) hn hd (fun j => (hbounds (v j)).1)
      (z i).1.2.2.1 (z i).1.2.2.2
    let regroup (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ :=
      (p.1.1, p.1.2, p.2.1, p.2.2)
    exact (show Continuous regroup by unfold regroup; fun_prop).continuousAt.tendsto.comp
      (hu.prodMk_nhds hw)
  let forward j i := (u j i).1 < (w j i).1
  have hf (i : Fin m) : ∀ᶠ j in atTop, forward j i := by
    have hstart := (show Continuous (fun x : ℝ × ℝ × ℝ × ℝ => x.2.1) by
      fun_prop).continuousAt.tendsto.comp (hr i)
    have hend := (show Continuous (fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.2) by
      fun_prop).continuousAt.tendsto.comp (hr i)
    filter_upwards [hstart.eventually_lt hend (z i).2] with j hj
    have hN : 0 < (((n j : ℕ+) : ℕ) : ℝ) := by positivity
    have hcast := (div_lt_div_iff_of_pos_right hN).mp
      (show ((u j i).1 : ℝ) / (n j : ℕ) < ((w j i).1 : ℝ) / (n j : ℕ) from hj)
    exact_mod_cast hcast
  let p j i : R4up := if h : forward j i then
    latticePairPoint (n j) (v j) (U j) (u j i) (w j i) h else z i
  have hp (i : Fin m) : Tendsto (fun j => p j i) atTop (𝓝 (z i)) := by
    apply tendsto_subtype_rng.2
    refine (hr i).congr' ?_
    filter_upwards [hf i] with j hj
    simp only [p, dite_eq_left hj, latticePairPoint, r, xy]
  let G : Set (Fin m → ℝ) := {f | ∃ i, km4UpperLine c (2 * C) t k (z i) < f i}
  have hG : IsOpen G := by
    have he : G = ⋃ i, {f | km4UpperLine c (2 * C) t k (z i) < f i} := by
      ext f
      simp only [G, mem_ofPred_eq, mem_iUnion]
    rw [he]
    exact isOpen_iUnion fun i => isOpen_lt continuous_const (continuous_apply i)
  have hZ : Measurable (fun (K : Field) i => K (z i)) :=
    (continuous_pi fun i => continuous_eval_const (z i)).measurable
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (km4_upper_moving_values hμn hp) hG
  rw [ProbabilityMeasure.map_apply' μ hZ.aemeasurable hG.measurableSet] at hlim
  refine hlim.trans (liminf_le_of_frequently_le ?_)
  apply Eventually.frequently
  have hline : Continuous (km4UpperLine c C t k) := by
    unfold km4UpperLine
    fun_prop
  have hgood (i : Fin m) : ∀ᶠ j in atTop,
      forward j i ∧ (p j i).1.1 ∈ Ioo a (a + t ^ ((2 : ℝ) / 3)) ∧
      (p j i).1.2.1 ∈ Ioo b (b + t) ∧ (p j i).1.2.2.2 - (p j i).1.2.1 < t ∧
      km4UpperLine c C t k (p j i) < km4UpperLine c (2 * C) t k (z i) := by
    have hi := hp i
    have hx := ((show Continuous (fun x : R4up => x.1.1) by fun_prop).continuousAt.tendsto.comp
      hi).eventually_mem (Ioo_mem_nhds (hz i).1.1 (hz i).1.2)
    have hy := ((show Continuous (fun x : R4up => x.1.2.1) by fun_prop).continuousAt.tendsto.comp
      hi).eventually_mem (Ioo_mem_nhds (hz i).2.1.1 (hz i).2.1.2)
    have hq := ((show Continuous (fun x : R4up => x.1.2.2.2 - x.1.2.1) by
      fun_prop).continuousAt.tendsto.comp hi).eventually_lt_const (hz i).2.2
    have hgap : km4UpperLine c C t k (z i) < km4UpperLine c (2 * C) t k (z i) := by
      have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      unfold km4UpperLine
      apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos ht _)
      apply sub_lt_sub_right
      exact mul_lt_mul_of_pos_right (by linarith only [hC])
        (sq_pos_of_pos (Real.rpow_pos_of_pos hk₀ _))
    filter_upwards [hf i, hx, hy, hq,
      (hline.continuousAt.tendsto.comp hi).eventually_lt_const hgap] with j h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  filter_upwards [eventually_all.mpr hgood,
    (hn.const_mul_atTop ht).eventually_ge_atTop (2 * (k : ℝ))] with j hj hlarge
  let ev (K : Field) (i : Fin m) := K (p j i)
  have hev : Measurable ev := (continuous_pi fun i => continuous_eval_const (p j i)).measurable
  have hW := km4_upper_measurable_field (n j) g (v j) (U j)
  rw [ProbabilityMeasure.map_apply' _ hev.aemeasurable hG.measurableSet]
  change P.map (latticeField (n j) g (v j) (U j)) (ev ⁻¹' G) ≤ _
  rw [Measure.map_apply hW (hev hG.measurableSet)]
  refine (measure_mono ?_).trans (hwalk (n j) (v j) t a b ht k hk hlarge true)
  rintro ω ⟨i, hi⟩
  obtain ⟨hfor, hx, ht₀, hlen, hthreshold⟩ := hj i
  have hnode : p j i = latticePairPoint (n j) (v j) (U j) (u j i) (w j i) hfor :=
    dite_eq_left hfor
  change _ < latticeField (n j) g (v j) (U j) ω (p j i) at hi
  rw [hnode, km4_field_at_lattice_pair] at hi
  obtain ⟨π, hπ⟩ := km4_upper_exists_walk _ _ _ _ ω _ _ (hthreshold.trans hi)
  have htpos : 0 < (p j i).1.2.2.2 - (p j i).1.2.1 := sub_pos.mpr (p j i).2
  rw [hnode] at hx ht₀ hlen htpos hπ
  exact ⟨u j i, w j i, π, ⟨hx.1.le, hx.2.le⟩, ⟨ht₀.1.le, ht₀.2.le⟩,
    htpos.le, hlen.le, hπ⟩

end FPPFluctuations.Landscape.Lattice
