module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeLaw
public import FPPFluctuations.Frozen.Landscape.Defs.LatticeUnitsFormula
public import FPPFluctuations.Landscape.Main.Lattice.Hits.Free
public import KPZDirectedLandscape.Frozen.Defs.MetricComposition
import FPPFluctuations.Landscape.Main.Lattice.Compose.Grid
import FPPFluctuations.Landscape.Main.Lattice.Compose.RealTimes
import FPPFluctuations.Landscape.Main.Lattice.Stationary.RoundedShift
import FPPFluctuations.Landscape.Main.Lattice.Units.Bounds
import FPPFluctuations.Landscape.Main.Lattice.Upper.Window
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.Rat

/-! Composition for the limiting free field (landscape.tex ls:954). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem compose_grid_forward {n : ℕ+} {θ : Slope} {U : LatticeUnits}
    {a b : Vertex 1} (h : (latticeCoordinates n θ U a).2 < (latticeCoordinates n θ U b).2) :
    a.1 < b.1 := by
  have hn : (0 : ℝ) < (n : ℕ) := by positivity
  exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp h

private theorem compose_scaled_hit_bound (n : ℕ+) (θ : Slope) (U : LatticeUnits)
    (a b c : Vertex 1) (hab : a.1 < b.1) (hbc : b.1 < c.1)
    {d T X v : ℝ} (hd : 0 < d) (hU : d ≤ U.transverse) (hv : 0 ≤ v)
    (hT : (latticeCoordinates n θ U b).2 - (latticeCoordinates n θ U a).2 ≤ T)
    (ha : |(latticeCoordinates n θ U a).1| ≤ X)
    (hc : |(latticeCoordinates n θ U c).1| ≤ X)
    (hhit : |transverseOffset (((c - a).2 0 : ℝ) / (c - a).1) (b - a)| ≤
      v * ((b.1 - a.1).toNat : ℝ) ^ ((2 : ℝ) / 3)) :
    |(latticeCoordinates n θ U b).1| ≤ X + v * T ^ ((2 : ℝ) / 3) / d := by
  let N := ((n : ℕ) : ℝ)
  let A := U.transverse * N ^ ((2 : ℝ) / 3)
  let xy := latticeCoordinates n θ U
  let l := ((b - a).1 : ℝ) / (c - a).1
  let q := ((c - a).2 0 : ℝ) / (c - a).1
  have hn : 0 < N := by dsimp [N]; positivity
  have hs : ((b.1 - a.1).toNat : ℝ) = (b.1 : ℝ) - a.1 := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ b.1 - a.1 by omega)
  have hsc : ((c - a).1 : ℝ) = (c.1 : ℝ) - a.1 := by
    simp only [Prod.fst_sub, Int.cast_sub]
  have hsb : ((b - a).1 : ℝ) = (b.1 : ℝ) - a.1 := by
    simp only [Prod.fst_sub, Int.cast_sub]
  have hab' : (a.1 : ℝ) < b.1 := by exact_mod_cast hab
  have hbc' : (b.1 : ℝ) < c.1 := by exact_mod_cast hbc
  have hl : 0 ≤ l := by
    dsimp only [l]; rw [hsc, hsb]; exact div_nonneg (by linarith) (by linarith)
  have hl' : l ≤ 1 := by
    dsimp only [l]; rw [hsc, hsb]
    exact (div_le_one (sub_pos.mpr (hab'.trans hbc'))).mpr (by linarith)
  have hA : 0 < A := mul_pos U.transverse_pos (Real.rpow_pos_of_pos hn _)
  have hscale : ((b.1 - a.1).toNat : ℝ) ≤ T * N := by
    rw [hs]
    apply (div_le_iff₀ hn).mp
    rw [sub_div]
    exact hT
  have hT₀ : 0 ≤ T := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hscale) hn
  have he : |transverseOffset q (b - a) / A| ≤ v * T ^ ((2 : ℝ) / 3) / d := by
    rw [abs_div, abs_of_pos hA]
    apply (div_le_div_of_nonneg_right hhit hA.le).trans
    have hr := Real.rpow_le_rpow (Nat.cast_nonneg _) hscale (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow hT₀ hn.le] at hr
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hv) hA.le).trans ?_
    have heq : v * (T ^ ((2 : ℝ) / 3) * N ^ ((2 : ℝ) / 3)) / A =
        v * T ^ ((2 : ℝ) / 3) / U.transverse := by
      dsimp only [A]
      field_simp [U.transverse_pos.ne', (Real.rpow_pos_of_pos hn _).ne']
    rw [heq]
    exact div_le_div_of_nonneg_left (mul_nonneg hv (Real.rpow_nonneg hT₀ _)) hd hU
  have hchord := km4_compose_hit_coordinate n θ U hab hbc
  change (xy b).1 = (1 - l) * (xy a).1 + l * (xy c).1 + transverseOffset q (b - a) / A at hchord
  rw [hchord]
  refine (abs_add_le _ _).trans ?_
  have hlin : |(1 - l) * (xy a).1 + l * (xy c).1| ≤ X := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hl'), abs_of_nonneg hl]
    calc
      _ ≤ (1 - l) * X + l * X :=
        add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hl'))
          (mul_le_mul_of_nonneg_left hc hl)
      _ = _ := by ring
  exact add_le_add hlin he

private theorem compose_at_fixed_point
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (hF : UsefulLaw F) (hP : IsIIDWeights P F)
    (hg : IsTimeConstant P g.1) {n : ℕ → ℕ+} {θ : ℕ → Slope} {U : ℕ → LatticeUnits}
    (hn : Tendsto (fun j => (((n j : ℕ+) : ℕ) : ℝ)) atTop atTop)
    {d D : ℝ} (hd : 0 < d) (hU : ∀ j, d ≤ (U j).transverse ∧ (U j).transverse ≤ D)
    {μ : FieldLaw} (hμ : Tendsto (fun j => latticeLaw P (n j) g (θ j) (U j)) atTop (𝓝 μ))
    (p : ComposePoint) :
    ∀ᵐ K ∂(μ : Measure Field), (∀ z, composeThrough K p z ≤ composeWhole K p) ∧
      ∃ z, composeWhole K p ≤ composeThrough K p z := by
  let w j x s := roundedLatticeVertex (n j) (θ j) (U j) x s
  let xy j := latticeCoordinates (n j) (θ j) (U j)
  let a j := w j p.1.1 p.1.2.1
  let b j z := w j z p.1.2.2.1
  let c j := w j p.1.2.2.2.1 p.1.2.2.2.2
  have hbcol (j : ℕ) (z : ℝ) : (b j z).1 = (b j 0).1 := rfl
  have hround (x s : ℝ) : Tendsto (fun j => xy j (w j x s)) atTop (𝓝 (x, s)) :=
    km4_rounded_shift_tendsto (θ := θ) hn hd (fun j => (hU j).1) x s
  have hxyA := hround p.1.1 p.1.2.1
  have hxyB := hround 0 p.1.2.2.1
  have hxyC := hround p.1.2.2.2.1 p.1.2.2.2.2
  let ordered j := (a j).1 < (b j 0).1 ∧ (b j 0).1 < (c j).1
  have htA := continuous_snd.continuousAt.tendsto.comp hxyA
  have htB := continuous_snd.continuousAt.tendsto.comp hxyB
  have htC := continuous_snd.continuousAt.tendsto.comp hxyC
  have hord : ∀ᶠ j in atTop, ordered j := by
    filter_upwards [htA.eventually_lt htB p.2.1, htB.eventually_lt htC p.2.2] with j h₁ h₂
    exact ⟨compose_grid_forward h₁, compose_grid_forward h₂⟩
  let pn j : ComposePoint := if h : ordered j then
    ⟨((xy j (a j)).1, (xy j (a j)).2, (xy j (b j 0)).2,
        (xy j (c j)).1, (xy j (c j)).2), by
      have hN : 0 < ((n j : ℕ) : ℝ) := by positivity
      exact ⟨div_lt_div_of_pos_right (by exact_mod_cast h.1) hN,
        div_lt_div_of_pos_right (by exact_mod_cast h.2) hN⟩⟩ else p
  have hpn : Tendsto pn atTop (𝓝 p) := by
    apply tendsto_subtype_rng.2
    have hxA := continuous_fst.continuousAt.tendsto.comp hxyA
    refine (hxA.prodMk_nhds (htA.prodMk_nhds (htB.prodMk_nhds hxyC))).congr' ?_
    filter_upwards [hord] with j hj
    rw [show pn j = _ from dite_eq_left hj]
    rfl
  have hwhole (j : ℕ) (hj : ordered j) (ω : Config 1) :
      composeWhole (latticeField (n j) g (θ j) (U j) ω) (pn j) =
        latticeReward (n j) g (θ j) (U j) ω (a j) (c j) := by
    rw [show pn j = _ from dite_eq_left hj]
    exact km4_field_at_lattice_pair _ _ _ _ _ _ _ (hj.1.trans hj.2)
  have hthrough (j : ℕ) (hj : ordered j) (ω : Config 1) (B : Vertex 1)
      (hB : B.1 = (b j 0).1) :
      composeThrough (latticeField (n j) g (θ j) (U j) ω) (pn j) (xy j B).1 =
        latticeReward (n j) g (θ j) (U j) ω (a j) B +
        latticeReward (n j) g (θ j) (U j) ω B (c j) := by
    have h₁ : (a j).1 < B.1 := by rw [hB]; exact hj.1
    have h₂ : B.1 < (c j).1 := by rw [hB]; exact hj.2
    have ht : (xy j B).2 = (xy j (b j 0)).2 := by
      change ((B.1 : ℝ) / (n j : ℕ)) = ((b j 0).1 : ℝ) / (n j : ℕ)
      rw [hB]
    have ht' := ht
    dsimp only [xy] at ht'
    rw [show pn j = _ from dite_eq_left hj]
    unfold composeThrough fieldAt
    rw [← km4_field_at_lattice_pair _ _ _ _ _ _ _ h₁,
      ← km4_field_at_lattice_pair _ _ _ _ _ _ _ h₂]
    apply congrArg₂ (· + ·)
    all_goals
      apply congrArg (latticeField (n j) g (θ j) (U j) ω)
      apply Subtype.ext
      simp only [latticePairPoint, xy, ht']
  have hlower : ∀ᵐ K ∂(μ : Measure Field), ∀ z, composeThrough K p z ≤ composeWhole K p := by
    have hrat (z : ℚ) : ∀ᵐ K ∂(μ : Measure Field), composeThrough K p z ≤ composeWhole K p := by
      rw [ae_iff]
      simp only [not_le]
      apply nonpos_iff_eq_zero.mp
      let f (q : (ComposePoint × ℝ) × Field) :=
        composeThrough q.2 q.1.1 q.1.2 - composeWhole q.2 q.1.1
      have hf : Continuous f := by
        apply Continuous.sub
        · exact km4_continuous_compose_through.comp
            (show Continuous (fun q : (ComposePoint × ℝ) × Field => ((q.1.1, q.2), q.1.2))
              by fun_prop)
        · exact km4_continuous_compose_whole.comp
            (show Continuous (fun q : (ComposePoint × ℝ) × Field => (q.1.1, q.2)) by fun_prop)
      have hz : Tendsto (fun j => (xy j (b j z)).1) atTop (𝓝 (z : ℝ)) :=
        continuous_fst.continuousAt.tendsto.comp (hround z p.1.2.2.1)
      have h := km4_compose_moving_violation hμ (hpn.prodMk_nhds hz) hf (B := 0) ?_
      · simpa only [f, sub_pos] using h
      filter_upwards [hord] with j hj
      have hopen : IsOpen {K : Field | 0 < f ((pn j, (xy j (b j z)).1), K)} :=
        isOpen_lt continuous_const (hf.comp (.prodMk_right _))
      rw [km4_compose_measure_latticeLaw P _ _ _ _ hopen.measurableSet]
      have hEmpty : latticeField (n j) g (θ j) (U j) ⁻¹'
          {K : Field | 0 < f ((pn j, (xy j (b j z)).1), K)} = (∅ : Set (Config 1)) := by
        ext ω
        change (0 < f ((pn j, (xy j (b j z)).1), latticeField (n j) g (θ j) (U j) ω)) ↔ False
        simp only [f, sub_pos, hwhole j hj, hthrough j hj _ _ (hbcol j z), iff_false]
        exact not_lt_of_ge (km4_compose_reward_le _ _ _ _ _ _ _ _)
      rw [hEmpty, measure_empty]
    filter_upwards [ae_all_iff.mpr hrat] with K hK
    intro z
    have hcont : Continuous fun y => composeThrough K p y :=
      km4_continuous_compose_through.comp (.prodMk_right (p, K))
    exact Rat.denseRange_cast.induction_on z (isClosed_le hcont continuous_const)
      (fun z => hK z)
  have hupper : ∀ᵐ K ∂(μ : Measure Field), ∃ z, composeWhole K p ≤ composeThrough K p z := by
    obtain ⟨ch, Ch, β, hch, _, hβ, hhit⟩ := km4_geodesic_hit F P hF hP g.1 hg
    let T := 1 + (p.1.2.2.1 - p.1.2.1)
    let X := 1 + |p.1.1| + |p.1.2.2.2.1|
    have htime := (htB.sub htA).eventually_lt_const (show p.1.2.2.1 - p.1.2.1 < T by dsimp [T]; linarith)
    have hxA := continuous_fst.continuousAt.tendsto.comp hxyA
    have hxC := continuous_fst.continuousAt.tendsto.comp hxyC
    have hxa := hxA.abs.eventually_lt_const (show |p.1.1| < X by dsimp [X]; linarith [abs_nonneg p.1.2.2.2.1])
    have hxc := hxC.abs.eventually_lt_const (show |p.1.2.2.2.1| < X by dsimp [X]; linarith [abs_nonneg p.1.1])
    let N j := ((n j : ℕ) : ℝ)
    have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hn
    have hdiv : Tendsto (fun j => (U j).transverse / N j ^ ((1 : ℝ) / 3)) atTop (𝓝 0) := by
      apply squeeze_zero (g := fun j => D / N j ^ ((1 : ℝ) / 3))
      · intro j
        exact div_nonneg (U j).transverse_pos.le (Real.rpow_nonneg (by dsimp [N]; positivity) _)
      · intro j
        exact div_le_div_of_nonneg_right (hU j).2 (Real.rpow_nonneg (by dsimp [N]; positivity) _)
      · simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
          (tendsto_inv_atTop_zero.comp hpow).const_mul D
    have hrel := hdiv.mul ((hxC.sub hxA).div (htC.sub htA) (sub_ne_zero.mpr (p.2.1.trans p.2.2).ne'))
    rw [zero_mul] at hrel
    have hsmall := hrel.abs.eventually_lt_const (by norm_num : |(0 : ℝ)| < 1 / 4)
    have hchord : ∀ᶠ j in atTop, |((c j - a j).2 0 : ℝ) / (c j - a j).1| ≤ 5 / 4 := by
      filter_upwards [hord, hsmall] with j hj hs
      have hθ : |(θ j : ℝ)| ≤ 1 := abs_le.mpr (θ j).2
      have he := km4_compose_chord (n j) (θ j) (U j) (hj.1.trans hj.2)
      change |(U j).transverse / N j ^ ((1 : ℝ) / 3) *
        (((xy j (c j)).1 - (xy j (a j)).1) / ((xy j (c j)).2 - (xy j (a j)).2))| < 1 / 4 at hs
      rw [← he] at hs
      have h := abs_add_le (((c j - a j).2 0 : ℝ) / (c j - a j).1 - (θ j : ℝ)) (θ j : ℝ)
      rw [sub_add_cancel] at h
      linarith only [h, hs, hθ]
    rw [ae_iff]
    apply km4_compose_null_of_tendsto (B := fun k =>
      ENNReal.ofReal (Ch * Real.exp (-(ch * ((k + 1 : ℕ) : ℝ) ^ β))))
    · have hbase : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop := by
        exact tendsto_atTop_mono (fun k => by exact_mod_cast Nat.le_succ k) tendsto_natCast_atTop_atTop
      have harg := tendsto_neg_atTop_atBot.comp (((tendsto_rpow_atTop hβ).comp hbase).const_mul_atTop hch)
      rw [← ENNReal.ofReal_zero]
      apply ENNReal.tendsto_ofReal
      simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul Ch
    apply Eventually.of_forall
    intro k
    let v := ((k + 1 : ℕ) : ℝ)
    have hv : 1 ≤ v := by dsimp [v]; exact_mod_cast (show 1 ≤ k + 1 by omega)
    obtain ⟨R, hR⟩ := exists_nat_gt (X + v * T ^ ((2 : ℝ) / 3) / d)
    let f (q : ComposePoint × Field) := composeWhole q.2 q.1 - composeMaximum R q.2 q.1
    have hf : Continuous f :=
      km4_continuous_compose_whole.sub (km4_continuous_compose_maximum R)
    refine (measure_mono (t := {K | 0 < f (p, K)}) ?_).trans
      (km4_compose_moving_violation hμ hpn hf ?_)
    · intro K hK
      obtain ⟨z, _, hmax, _⟩ := km4_compose_maximum_attained K p (by positivity : 0 ≤ (R : ℝ))
      exact sub_pos.mpr (lt_of_not_ge (fun h => hK ⟨z, h.trans_eq hmax⟩))
    filter_upwards [hord, hchord, htime, hxa, hxc] with j hj hq ht ha hc
    let s := ((b j 0).1 - (a j).1).toNat
    have hs' : (s : ℤ) = (b j 0).1 - (a j).1 := Int.toNat_of_nonneg (by dsimp [ordered] at hj; omega)
    have hs : 1 ≤ s := by dsimp [ordered] at hj; omega
    have hsc : (s : ℤ) ≤ (c j - a j).1 := by
      change (s : ℤ) ≤ (c j).1 - (a j).1
      dsimp [ordered] at hj
      omega
    have hopen : IsOpen {K : Field | 0 < f (pn j, K)} :=
      isOpen_lt continuous_const (hf.comp (.prodMk_right _))
    rw [km4_compose_measure_latticeLaw P _ _ _ _ hopen.measurableSet]
    refine (measure_mono_ae ?_).trans (hhit (a j) (c j) s hs hsc hq v hv)
    filter_upwards [km4_compose_ae_attainment F P hF hP] with ω hω
    intro hbad
    obtain ⟨π, hπ⟩ := hω (a j) (c j)
    obtain ⟨B, hB, hcol, heq⟩ :=
      km4_compose_reward_cut (n j) g (θ j) (U j) π hπ hj.1.le hj.2.le
    refine ⟨π, hπ, B, hB, by omega, ?_⟩
    let q := ((c j - a j).2 0 : ℝ) / (c j - a j).1
    by_contra! hsmall
    have hcut : (B.1 - (a j).1).toNat = s := by rw [hcol]
    have hAb : (a j).1 < B.1 := by rw [hcol]; exact hj.1
    have hBc : B.1 < (c j).1 := by rw [hcol]; exact hj.2
    have hBt : (xy j B).2 = (xy j (b j 0)).2 := by
      change ((B.1 : ℝ) / (n j : ℕ)) = ((b j 0).1 : ℝ) / (n j : ℕ)
      rw [hcol]
    have hcoord := compose_scaled_hit_bound (n j) (θ j) (U j) (a j) B (c j)
      hAb hBc hd (hU j).1 (T := T) (zero_le_one.trans hv) (by rw [hBt]; exact ht.le)
      ha.le hc.le (by rw [hcut]; exact hsmall)
    have hmem : (xy j B).1 ∈ Icc (-(R : ℝ)) R := abs_le.mp (hcoord.trans hR.le)
    let K := latticeField (n j) g (θ j) (U j) ω
    obtain ⟨_, _, hmax, hle⟩ := km4_compose_maximum_attained K (pn j)
      (by positivity : 0 ≤ (R : ℝ))
    have hval := hle _ hmem
    rw [← hmax, hthrough j hj ω B hcol, ← heq, ← hwhole j hj ω] at hval
    exact (not_lt_of_ge hval) (sub_pos.mp hbad)
  exact hlower.and hupper

private def composeRatCoords : ℚ × ℚ × ℚ × ℚ × ℚ → ℝ × ℝ × ℝ × ℝ × ℝ :=
  Prod.map (↑) (Prod.map (↑) (Prod.map (↑) (Prod.map (↑) (↑))))

private def composeRatPoint
    (p : {r // (composeRatCoords r).2.1 < (composeRatCoords r).2.2.1 ∧
      (composeRatCoords r).2.2.1 < (composeRatCoords r).2.2.2.2}) : ComposePoint :=
  ⟨composeRatCoords p.1, p.2⟩

private theorem compose_dense_rat : DenseRange composeRatPoint := by
  have hRat : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  have h : DenseRange composeRatCoords := hRat.prodMap (hRat.prodMap (hRat.prodMap (hRat.prodMap hRat)))
  let O : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    {r | r.2.1 < r.2.2.1 ∧ r.2.2.1 < r.2.2.2.2}
  have hO : IsOpen O :=
    (isOpen_lt (f := fun r : ℝ × ℝ × ℝ × ℝ × ℝ => r.2.1) (g := fun r => r.2.2.1)
      (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun r : ℝ × ℝ × ℝ × ℝ × ℝ => r.2.2.1) (g := fun r => r.2.2.2.2)
        (by fun_prop) (by fun_prop))
  have heq : Subtype.val '' range composeRatPoint = composeRatCoords '' (composeRatCoords ⁻¹' O) := by
    ext x
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨r.1, r.2, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨composeRatPoint ⟨r, hr⟩, mem_range_self _, rfl⟩
  intro p
  rw [closure_subtype, heq]
  exact h.subset_closure_image_preimage_of_isOpen hO p.2

/-- Every weak subsequential limit of the lattice rewards has metric composition. -/
theorem km4_limit_composition
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+)
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (_hg : IsTimeConstant P g.1) (_hs : StrictMono subseq)
    (_hl : Tendsto (fun j => let v := θ (subseq j)
      latticeLaw P (subseq j) g v (latticeUnits g σ v (hσ.2.1 v) (hg₂ v))) atTop (𝓝 μ)) :
    metric_composition μ := by
  obtain ⟨c, C, hc, hC, hwin⟩ :=
    km4_limit_upper_window F P g ζ σ hσ hg₂ θ μ subseq _hU _hP _hg _hs _hl
  obtain ⟨d, D, hd, _, hbounds⟩ := km4_unit_bounds P g ζ σ hσ hg₂
  let o := OrderIso.pnatIsoNat
  let n : ℕ → ℕ+ := subseq ∘ o.symm
  let θn : ℕ → Slope := θ ∘ n
  let U j := latticeUnits g σ (θn j) (hσ.2.1 (θn j)) (hg₂ (θn j))
  have hμ : Tendsto (fun j => latticeLaw P (n j) g (θn j) (U j)) atTop (𝓝 μ) :=
    _hl.comp o.symm.tendsto_atTop
  have hn : Tendsto (fun j => (((n j : ℕ+) : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact (show StrictMono (fun j => (n j : ℕ)) from fun i j hij =>
      (PNat.coe_lt_coe _ _).2 (_hs (o.symm.strictMono hij))).tendsto_atTop
  have hcomp (p : _) := compose_at_fixed_point F P g _hU _hP _hg hn hd
    (fun j => ⟨(hbounds (θn j)).1, (hbounds (θn j)).2.1⟩) hμ (composeRatPoint p)
  have henv (m : ℕ) (hm : 0 < m) := km4_compose_ae_envelope μ hc hC
    (by positivity : 0 < 2 * (m : ℝ)) (-(m : ℝ))
    (fun a v hv => hwin (2 * m) (by positivity) a (-m) v hv)
  have henvAll (m : ℕ) : ∀ᵐ K ∂(μ : Measure Field), 0 < m → ∃ A B : ℝ, 0 ≤ B ∧
      ∀ (s r : ℝ) (hsr : s < r), s ∈ Icc (-(m : ℝ)) m → r - s ≤ 2 * m →
        ∀ x y, fieldAt K s r hsr x y ≤ A + B * |x| - c / (2 * m) * (x - y) ^ 2 := by
    by_cases hm : 0 < m
    · filter_upwards [henv m hm] with K h _
      obtain ⟨A, B, hB, h⟩ := h
      refine ⟨A, B, hB, fun s r hsr hs => h s r hsr ?_⟩
      simpa only [show -(m : ℝ) + 2 * m = (m : ℝ) by ring] using hs
    · exact Eventually.of_forall (fun _ hm' => (hm hm').elim)
  unfold metric_composition
  filter_upwards [ae_all_iff.mpr hcomp, ae_all_iff.mpr henvAll] with K hK hE
  intro s u t x y hsu hut
  exact km4_compose_extend compose_dense_rat K hc hE hK
    (⟨(x, s, u, y, t), hsu, hut⟩ : ComposePoint)

end FPPFluctuations.Landscape.Lattice
