module

public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import CurvatureVariance.Statements.Weights.IsIIDWeights
public import KPZDirectedLandscape.Frozen.Defs.FieldAt
import FPPFluctuations.Landscape.Main.Lattice.Lower.Window
import FPPFluctuations.Landscape.Main.Lattice.Nodal.Values
import FPPFluctuations.Landscape.Main.Lattice.Stationary.RoundedShift
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import CurvatureVariance.Infra.FPP.Model
import KPZDirectedLandscape.FieldProbability.Moving.Mapping
import KPZDirectedLandscape.FieldProbability.Weak.Polish
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The diagonal lower tail of the weak limit, from landscape.tex ls:952. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem km4_lower_stencil_finite (n : ℕ+) (θ : Slope) (U : LatticeUnits)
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

private theorem km4_lower_measurable_field (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope)
    (U : LatticeUnits) : Measurable (latticeField n g θ U) := by
  classical
  refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
  let support := km4_lower_stencil_finite n θ U z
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

private theorem km4_lower_moving_values {ι : Type*} [Fintype ι]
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

private theorem km4_lower_countable_extension
    (μ : FieldLaw) (t : ℝ) (ht : 0 < t) (a q : ℝ) (B : ℝ≥0∞)
    (hfinite : ∀ (m : ℕ) (x : Fin m → ℝ),
      (∀ i, x i ∈ Icc a (a + t ^ ((2 : ℝ) / 3))) →
        (μ : Measure Field) {K | ∃ i, fieldAt K 0 t ht (x i) (x i) < q} ≤ B) :
    (μ : Measure Field) {K | ∃ x ∈ Icc a (a + t ^ ((2 : ℝ) / 3)),
      fieldAt K 0 t ht x x < q} ≤ B := by
  let I := Icc a (a + t ^ ((2 : ℝ) / 3))
  let : Nonempty I := ⟨⟨a, le_rfl, le_add_of_nonneg_right (Real.rpow_nonneg ht.le _)⟩⟩
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq I
  let E (m : ℕ) : Set Field := {K | ∃ i : Fin m, fieldAt K 0 t ht (x i) (x i) < q}
  have hE : Monotone E := by
    intro m n hmn K
    rintro ⟨i, hi⟩
    exact ⟨Fin.castLE hmn i, hi⟩
  have heq : {K : Field | ∃ x ∈ I, fieldAt K 0 t ht x x < q} = ⋃ m, E m := by
    ext K
    rw [mem_iUnion]
    constructor
    · rintro ⟨y, hy, hlt⟩
      let p (z : I) : R4up := ⟨(z, 0, z, t), ht⟩
      have hp : Continuous p := by
        apply Continuous.subtype_mk
        fun_prop
      let G : Set I := {z | K (p z) < q}
      have hG : IsOpen G := isOpen_lt (K.continuous.comp hp) continuous_const
      obtain ⟨i, hi⟩ := hx.exists_mem_open hG ⟨⟨y, hy⟩, hlt⟩
      exact ⟨i + 1, ⟨i, Nat.lt_succ_self i⟩, hi⟩
    · rintro ⟨_, i, hi⟩
      exact ⟨x i, (x i).2, hi⟩
  change (μ : Measure Field) {K | ∃ x ∈ I, fieldAt K 0 t ht x x < q} ≤ B
  rw [heq, hE.measure_iUnion]
  exact iSup_le fun m => hfinite m (fun i => x i) fun i => (x i).2

/-- Uniform stretched-exponential lower tail over a transverse interval
of length equal to the duration raised to the two-thirds power. -/
theorem km4_limit_lower
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) (_hs : StrictMono subseq)
    (_hl : Tendsto (fun j => let v := θ (subseq j)
      latticeLaw P (subseq j) g v (latticeUnits g σ v (hσ.2.1 v) (hg₂ v))) atTop (𝓝 μ)) :
    ∃ c C β : ℝ, 0 < c ∧ 0 < C ∧ 0 < β ∧
      ∀ (t : ℝ) (ht : 0 < t) (a v : ℝ), 1 ≤ v →
      (μ : Measure Field) {K | ∃ x ∈ Icc a (a + t ^ ((2 : ℝ) / 3)),
          fieldAt K 0 t ht x x < -v * t ^ ((1 : ℝ) / 3)}
        ≤ ENNReal.ofReal (C * Real.exp (-c * v ^ β)) := by
  obtain ⟨M, A, c, C, β, _hM, hA, hc, hC, hβ, hwin⟩ :=
    km4_lower_rounded_window F P g ζ σ hσ hg₂ _hU _hP _hg
  let b := C⁻¹ * β
  let c' := c / A ^ b
  let C' := max C (Real.exp (c' * A ^ b))
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hb : 0 < b := mul_pos (inv_pos.mpr hC) hβ
  have hc' : 0 < c' := div_pos hc (Real.rpow_pos_of_pos hA₀ _)
  refine ⟨c', C', b, hc', hC.trans_le (le_max_left _ _), hb, ?_⟩
  intro t ht a v hv
  have hv₀ : 0 < v := zero_lt_one.trans_le hv
  by_cases hvA : A ≤ v
  · let z := (v / A) ^ C⁻¹
    have hz : 1 ≤ z :=
      Real.one_le_rpow ((le_div_iff₀ hA₀).mpr (by simpa only [one_mul] using hvA)) (inv_nonneg.mpr hC.le)
    have hvz : A * z ^ C = v := by
      dsimp only [z]
      rw [Real.rpow_inv_rpow (div_nonneg hv₀.le hA₀.le) hC.ne']
      exact mul_div_cancel₀ _ hA₀.ne'
    have htail : C * Real.exp (-(c * z ^ β)) ≤ C' * Real.exp (-c' * v ^ b) := by
      have harg : -(c * z ^ β) = -c' * v ^ b := by
        dsimp only [z, c']
        rw [← Real.rpow_mul (div_nonneg hv₀.le hA₀.le), ← show b = C⁻¹ * β from rfl,
          Real.div_rpow hv₀.le hA₀.le]
        ring
      rw [harg]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    apply km4_lower_countable_extension μ t ht a
    intro m x hx
    classical
    let o := OrderIso.pnatIsoNat
    let n : ℕ → ℕ+ := subseq ∘ o.symm
    let θn : ℕ → Slope := θ ∘ n
    let U j := latticeUnits g σ (θn j) (hσ.2.1 (θn j)) (hg₂ (θn j))
    let μn j := latticeLaw P (n j) g (θn j) (U j)
    have hμn : Tendsto μn atTop (𝓝 μ) := _hl.comp o.symm.tendsto_atTop
    have hn : Tendsto (fun j => (((n j : ℕ+) : ℕ) : ℝ)) atTop atTop := by
      apply tendsto_natCast_atTop_atTop.comp
      exact (show StrictMono (fun j => (n j : ℕ)) from fun i j hij =>
        (PNat.coe_lt_coe _ _).2 (_hs (o.symm.strictMono hij))).tendsto_atTop
    have hlarge : ∀ᶠ j in atTop, M ≤ ((n j : ℕ) : ℝ) * t := by
      simpa only [mul_comm] using (hn.const_mul_atTop ht).eventually_ge_atTop M
    obtain ⟨d, _, hd, _, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
    let u j (i : Fin m) := roundedLatticeVertex (n j) (θn j) (U j) (x i) 0
    let w j (i : Fin m) := roundedLatticeVertex (n j) (θn j) (U j) (x i) t
    let q (i : Fin m) : R4up := ⟨(x i, 0, x i, t), ht⟩
    let p j (i : Fin m) : R4up := if h : (u j i).1 < (w j i).1 then
      latticePairPoint (n j) (θn j) (U j) (u j i) (w j i) h else q i
    have hp (i : Fin m) : Tendsto (fun j => p j i) atTop (𝓝 (q i)) := by
      have hu := km4_rounded_shift_tendsto (θ := θn) hn hd (fun j => (hbounds (θn j)).1) (x i) 0
      have hw := km4_rounded_shift_tendsto (θ := θn) hn hd (fun j => (hbounds (θn j)).1) (x i) t
      apply tendsto_subtype_rng.2
      have hu₁ := continuous_fst.continuousAt.tendsto.comp hu
      have hu₂ := continuous_snd.continuousAt.tendsto.comp hu
      have hw₁ := continuous_fst.continuousAt.tendsto.comp hw
      have hw₂ := continuous_snd.continuousAt.tendsto.comp hw
      refine (hu₁.prodMk_nhds (hu₂.prodMk_nhds (hw₁.prodMk_nhds hw₂))).congr' ?_
      filter_upwards [hlarge] with j hj
      have hf : (u j i).1 < (w j i).1 := (hwin (n j) (θn j) t a ht hj).1 (x i)
      have hnode : p j i = latticePairPoint (n j) (θn j) (U j) (u j i) (w j i) hf :=
        dite_eq_left hf
      rw [hnode]
      rfl
    let G : Set (Fin m → ℝ) := {f | ∃ i, f i < -v * t ^ ((1 : ℝ) / 3)}
    have hG : IsOpen G := by
      have he : G = ⋃ i, {f | f i < -v * t ^ ((1 : ℝ) / 3)} := by
        ext f
        simp only [G, mem_ofPred_eq, mem_iUnion]
      rw [he]
      exact isOpen_iUnion fun i => isOpen_lt (continuous_apply i) continuous_const
    have hq : Measurable (fun (K : Field) i => K (q i)) :=
      (continuous_pi fun i => continuous_eval_const (q i)).measurable
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (km4_lower_moving_values hμn hp) hG
    rw [ProbabilityMeasure.map_apply' μ hq.aemeasurable hG.measurableSet] at hlim
    refine hlim.trans ((liminf_le_of_frequently_le ?_).trans (ENNReal.ofReal_le_ofReal htail))
    apply Eventually.frequently
    filter_upwards [hlarge] with j hj
    obtain ⟨hforward, Z, _, hZtail, hZwin⟩ := hwin (n j) (θn j) t a ht hj
    let ev (K : Field) (i : Fin m) := K (p j i)
    have hev : Measurable ev := (continuous_pi fun i => continuous_eval_const (p j i)).measurable
    have hfield := km4_lower_measurable_field (n j) g (θn j) (U j)
    rw [ProbabilityMeasure.map_apply' _ hev.aemeasurable hG.measurableSet]
    change (↑(latticeLaw P (n j) g (θn j) (U j)) : Measure Field) (ev ⁻¹' G) ≤ _
    have hmap : (latticeLaw P (n j) g (θn j) (U j) : Measure Field) =
        P.map (latticeField (n j) g (θn j) (U j)) := ProbabilityMeasure.toMeasure_map _
    rw [hmap, Measure.map_apply hfield (hev hG.measurableSet)]
    refine (measure_mono_ae ?_).trans (hZtail z hz)
    filter_upwards [hZwin] with ω hω
    rintro ⟨i, hi⟩
    have hnode : p j i = latticePairPoint (n j) (θn j) (U j) (u j i) (w j i) (hforward (x i)) :=
      dite_eq_left (hforward (x i))
    change latticeField (n j) g (θn j) (U j) ω (p j i) < -v * t ^ ((1 : ℝ) / 3) at hi
    rw [hnode, km4_field_at_lattice_pair] at hi
    exact lt_of_not_ge fun hle => by
      have hbound := hω (x i) (hx i) z hz hle
      rw [hvz] at hbound
      exact (not_lt_of_ge hbound) hi
  · have hre : 1 ≤ C' * Real.exp (-c' * v ^ b) := calc
      1 = Real.exp (c' * v ^ b) * Real.exp (-c' * v ^ b) := by
        rw [← Real.exp_add, show c' * v ^ b + -c' * v ^ b = 0 by ring, Real.exp_zero]
      _ ≤ C' * Real.exp (-c' * v ^ b) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc'.le)).trans (le_max_right _ _)
        exact Real.rpow_le_rpow hv₀.le (le_of_not_ge hvA) hb.le
    calc
      _ ≤ (μ : Measure Field) univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ _ := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hre

end FPPFluctuations.Landscape.Lattice
