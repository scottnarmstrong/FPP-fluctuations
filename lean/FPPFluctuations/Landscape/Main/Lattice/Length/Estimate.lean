module

public import FPPFluctuations.Landscape.Main.Lattice.Length.Domain
import FPPFluctuations.Landscape.Main.Lattice.Length.Crossings
import FPPFluctuations.Landscape.Main.Lattice.Length.Exceptions
import Mathlib.Logic.Equiv.Nat
import Mathlib.Probability.Moments.Variance

/-! The neighboring-length profile estimate of landscape.tex lines 851–856. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP (translate)
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

private abbrev LengthField := Vertex 1 × Vertex 1 → ℝ≥0∞

private noncomputable def length_field_cost
    (a : ℤ) (N : ℕ+) (q : ℝ) (i j : ℤ) (B : LengthField) : EReal :=
  (B (vtx a i, vtx (a + (N : ℕ)) j) : EReal) + ((-(q * ((j : ℝ) - i)) : ℝ) : EReal)

private theorem length_measurable_field_cost (a : ℤ) (N : ℕ+) (q : ℝ) (i j : ℤ) :
    Measurable (length_field_cost a N q i j) :=
  (measurable_pi_apply _).coe_ereal_ennreal.add_const _

private theorem length_field_cost_eq (a : ℤ) (N : ℕ+) (q : ℝ) (i j : ℤ) (w : Config 1) :
    length_field_cost a N q i j (fun uv => stripTime a (a + (N : ℕ)) w uv.1 uv.2) =
      tiltedStripCost N q i j (translate (vtx a 0) w) := by
  have hadd (b k : ℤ) : vtx b k + vtx a 0 = vtx (a + b) k :=
    Prod.ext (add_comm _ _) (funext fun _ => add_zero k)
  simp only [length_field_cost, km4_length_tiltedStripCost, stripTime_translate, hadd,
    show (vtx a 0).1 = a from rfl, zero_add, add_comm a]

private theorem length_upper_tail
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1)
    (θ : Slope) (s d : ℕ+) (i : ℤ) (t : ℝ)
    (c : ℝ≥0∞) (htail : ∀ y : ℤ, P {w | t < |km4LengthCentered g (slopeTilt g θ) d y w|} ≤ c) :
    P {w | t < km4LengthCentered g (slopeTilt g θ) (s + d) i w -
      km4LengthCentered g (slopeTilt g θ) s i w} ≤ c := by
  let q := slopeTilt g θ
  let a : Bool → ℤ := fun b => if b then (s : ℕ) else 0
  let b : Bool → ℤ := fun side => if side then ((s + d : ℕ+) : ℕ) else (s : ℕ)
  let field (side : Bool) (w : Config 1) : LengthField :=
    fun uv => stripTime (a side) (b side) w uv.1 uv.2
  have hdis : Pairwise fun t u => b t ≤ a u ∨ b u ≤ a t := by
    intro x y hxy
    cases x <;> cases y <;> simp_all [a, b]
  have hindep : IndepFun (field false) (field true) P :=
    (iIndepFun_stripTime F P hP a b hdis).indepFun Bool.false_ne_true
  have hleft (y : ℤ) (w : Config 1) :
      length_field_cost 0 s q i y (field false w) = tiltedStripCost s q i y w := by
    simpa only [field, a, b, Bool.false_eq_true, ite_false, zero_add,
      show vtx 0 0 = (0 : Vertex 1) from rfl, CurvatureVariance.Infra.FPP.translate_zero]
      using length_field_cost_eq 0 s q i y w
  have hright (y j : ℤ) (w : Config 1) :
      length_field_cost (s : ℕ) d q y j (field true w) =
        tiltedStripCost d q y j (translate (vtx (s : ℕ) 0) w) := by
    simpa only [field, a, b, ite_true, PNat.add_coe, Nat.cast_add] using
      length_field_cost_eq (s : ℕ) d q y j w
  let site : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  let E (n : ℕ) : Set LengthField := {B | length_field_cost 0 s q i (site n) B =
    ⨅ j : ℤ, length_field_cost 0 s q i j B}
  let T (n : ℕ) : Set LengthField := {B | t <
    |(⨅ j : ℤ, length_field_cost (s : ℕ) d q (site n) j B).toReal -
      (d : ℕ) * dualSlopeCost g.1 q|}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_eq_fun (length_measurable_field_cost _ _ _ _ _)
      (Measurable.iInf fun _ => length_measurable_field_cost _ _ _ _ _)
  have hT (n : ℕ) : MeasurableSet (T n) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((Measurable.iInf fun _ => length_measurable_field_cost _ _ _ _ _).ereal_toReal.sub_const _))
  have hTprob (n : ℕ) : P (field true ⁻¹' T n) ≤ c := by
    let V : Set (Config 1) := {w | t < |km4LengthCentered g q d (site n) w|}
    have hV : MeasurableSet V := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (km4_measurable_lengthCentered g q d (site n)))
    have hEq : field true ⁻¹' T n = translate (vtx (s : ℕ) 0) ⁻¹' V := by
      ext w
      simp only [mem_preimage, T, V, mem_ofPred_eq, hright, km4LengthCentered,
        km4_iInf_tiltedStripCost_eq_corLinearExit]
    rw [hEq, (km4_length_translate_preserving hP
      (vtx (s : ℕ) 0)).measure_preimage hV.nullMeasurableSet]
    exact htail _
  have hAE := km4_ae_flatProfilePairLocus F P hU hP g hg θ s (s + d)
  have hθ : |(θ : ℝ)| ≤ 5 / 4 := (abs_le.mpr θ.property).trans (by norm_num)
  have hShift : ∀ᵐ w ∂P, translate (vtx (s : ℕ) 0) w ∈ flatProfileLocus d q :=
    (km4_length_translate_preserving hP
      (vtx (s : ℕ) 0)).quasiMeasurePreserving.tendsto_ae.eventually
      (km4_flat_profile_domain F P hU hP g hg θ hθ d).2.1
  let A (n : ℕ) := field false ⁻¹' disjointed E n
  let D (n : ℕ) := A n ∩ field true ⁻¹' T n
  refine (measure_mono_ae (t := ⋃ n, D n) ?_).trans ((measure_iUnion_le D).trans ?_)
  · filter_upwards [hAE, hShift] with w hw hshift
    intro hlarge
    have hex : field false w ∈ ⋃ n, E n := by
      obtain ⟨j, _, r, _, _, hj, hmin⟩ := hw.1 i
      refine mem_iUnion.mpr ⟨site.symm j, ?_⟩
      change length_field_cost 0 s q i (site (site.symm j)) (field false w) = _
      simp only [Equiv.apply_symm_apply, hleft]
      exact le_antisymm (hj ▸ le_iInf hmin) (iInf_le _ j)
    rw [← iUnion_disjointed] at hex
    obtain ⟨n, hn⟩ := mem_iUnion.mp hex
    have hterm : tiltedStripCost s q i (site n) w = corLinearExit 0 (s : ℕ) q i w := by
      have hh := disjointed_subset E n hn
      change length_field_cost 0 s q i (site n) (field false w) = _ at hh
      simpa only [hleft, km4_iInf_tiltedStripCost_eq_corLinearExit] using hh
    have hcross := km4_length_upper_crossing s d q i (site n) ⟨w, hw⟩ hterm hshift
    simp only [km4_length_profile_node, PNat.add_coe, Nat.cast_add] at hcross
    have hlarge' : t < km4LengthCentered g q d (site n) (translate (vtx (s : ℕ) 0) w) := by
      change t < km4LengthCentered g q (s + d) i w - km4LengthCentered g q s i w at hlarge
      simp only [km4LengthCentered, PNat.add_coe, Nat.cast_add] at hlarge ⊢
      linarith only [hcross, hlarge]
    refine mem_iUnion.mpr ⟨n, hn, ?_⟩
    change t < |(⨅ j : ℤ, length_field_cost (s : ℕ) d q (site n) j (field true w)).toReal - _|
    simp only [hright, km4_iInf_tiltedStripCost_eq_corLinearExit]
    exact hlarge'.trans_le (le_abs_self _)
  · have hA (n : ℕ) : MeasurableSet (A n) :=
      (MeasurableSet.disjointed hE n).preimage (measurable_pi_iff.mpr fun uv => measurable_stripTime _ _ _ _)
    have hAsum : (∑' n, P (A n)) ≤ 1 := by
      rw [← measure_univ (μ := P)]
      apply tsum_measure_le_measure_univ (fun _ => (hA _).nullMeasurableSet)
      intro n j hnj
      exact ((disjoint_disjointed E hnj).preimage (field false)).aedisjoint
    have hD (n : ℕ) : P (D n) ≤ P (A n) * c := by
      dsimp only [D, A]
      rw [hindep.measure_inter_preimage_eq_mul _ _ (MeasurableSet.disjointed hE n) (hT n)]
      exact mul_le_mul' le_rfl (hTprob n)
    calc
      _ ≤ ∑' n, P (A n) * c := ENNReal.tsum_le_tsum hD
      _ = (∑' n, P (A n)) * c := ENNReal.tsum_mul_right
      _ ≤ c := by simpa only [one_mul] using mul_le_mul' hAsum (le_refl c)

/-- Cauchy–Schwarz bounds the integral on a measurable exceptional event. -/
private theorem length_exception_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    {A : Set Ω} (hA : MeasurableSet A) :
    (∫ w in A, |X w| ∂P) ≤ Real.sqrt (∫ w, X w ^ 2 ∂P) * Real.sqrt (P A).toReal := by
  let I := A.indicator (fun _ : Ω => (1 : ℝ))
  have hI : MemLp I 2 P := memLp_indicator_const _ hA _ (Or.inr (measure_ne_top P A))
  have hI₀ (w : Ω) : 0 ≤ I w := indicator_nonneg (fun _ _ => zero_le_one) w
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (f := fun w => |X w|) (g := I)
    (p := 2) (q := 2) Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ hI₀)
    (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hX.norm)
    (by simpa only [ENNReal.ofReal_ofNat] using hI)
  have hmul (w : Ω) : |X w| * I w = A.indicator (fun w => |X w|) w := by
    by_cases hw : w ∈ A <;> simp [I, hw]
  have hsq (w : Ω) : I w ^ (2 : ℝ) = I w := by
    by_cases hw : w ∈ A <;> simp [I, hw]
  simp_rw [hmul, hsq, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  rw [integral_indicator hA, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one] at h
  exact h

private theorem length_sqrt_second_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : (∫ w, X w ^ 2 ∂P) ≤ M ^ 2) :
    Real.sqrt (∫ w, X w ^ 2 ∂P) ≤ M := by
  simpa only [Real.sqrt_sq hM] using Real.sqrt_le_sqrt h

private theorem length_negative_mean
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {X Y : Config 1 → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXp : MemLp X 2 P) (hYp : MemLp Y 2 P)
    {t AX AY b : ℝ} (ht : 0 ≤ t) (hAX : 0 ≤ AX) (hAY : 0 ≤ AY) (hb : 0 ≤ b)
    (hX₂ : (∫ w, X w ^ 2 ∂P) ≤ AX ^ 2) (hY₂ : (∫ w, Y w ^ 2 ∂P) ≤ AY ^ 2)
    (hprob : P {w | t < X w - Y w} ≤ ENNReal.ofReal b) :
    (∫ w, max (X w - Y w) 0 ∂P) ≤ t + (AX + AY) * Real.sqrt b := by
  let E : Set (Config 1) := {w | t < X w - Y w}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (hX.sub hY)
  have hreal : (P E).toReal ≤ b := by
    simpa only [ENNReal.toReal_ofReal hb] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
  have hXs := length_sqrt_second_le hAX hX₂
  have hYs := length_sqrt_second_le hAY hY₂
  have hXi := hXp.integrable (by norm_num)
  have hYi := hYp.integrable (by norm_num)
  have hNX : Integrable (fun w => |X w|) P := hXi.abs
  have hNY : Integrable (fun w => |Y w|) P := hYi.abs
  have hSum : Integrable (fun w => |X w| + |Y w|) P := hNX.add hNY
  have hneg : Integrable (fun w => max (X w - Y w) 0) P := (hXi.sub hYi).sup (integrable_const 0)
  have hle (w : Config 1) : max (X w - Y w) 0 ≤
      t + (E.indicator (fun w => |X w| + |Y w|)) w := by
    by_cases hw : w ∈ E
    · rw [indicator_of_mem hw]
      have h := abs_sub (X w) (Y w)
      exact (max_le (by linarith only [h, le_abs_self (X w - Y w)]) (by positivity)).trans
        (le_add_of_nonneg_left ht)
    · rw [indicator_of_notMem hw, add_zero]
      exact max_le (le_of_not_gt hw) ht
  calc
    _ ≤ ∫ w, t + (E.indicator (fun w => |X w| + |Y w|)) w ∂P :=
      integral_mono hneg ((integrable_const t).add (hSum.indicator hE)) hle
    _ = t + (∫ w in E, |X w| ∂P) + (∫ w in E, |Y w| ∂P) := by
      rw [integral_add (integrable_const t) (hSum.indicator hE),
        integral_indicator hE, integral_add hNX.integrableOn hNY.integrableOn, ← add_assoc]
      simp
    _ ≤ _ := by
      rw [add_mul, ← add_assoc]
      gcongr
      · exact (length_exception_integral P hXp hE).trans
          (mul_le_mul hXs (Real.sqrt_le_sqrt hreal) (Real.sqrt_nonneg _) hAX)
      · exact (length_exception_integral P hYp hE).trans
          (mul_le_mul hYs (Real.sqrt_le_sqrt hreal) (Real.sqrt_nonneg _) hAY)

private theorem length_ambient_estimate
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F) (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s d : ℕ+) (θ : Slope) (i : ℤ), d ≤ s →
      let q := slopeTilt g θ
      let f := fun w => |km4LengthCentered g q (s + d) i w - km4LengthCentered g q s i w|
      Integrable f P ∧
        (∫ w, f w ∂P) ≤ C * ((d : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 + (s : ℕ)) ^ 2 := by
  obtain ⟨c, C₀, β, hc, hC₀, hβ, htail⟩ := km4_length_centered_tails F P hU hP g hg
  obtain ⟨K, hK, hmoment⟩ := km4_length_second_moment (Ω := Config 1) hc hC₀ hβ
  obtain ⟨A, B, hA, hB, hnegative⟩ := km4_length_negative_tail F P hU hP g hg
  let l₀ := Real.log 3
  have hl₀ : 0 < l₀ := Real.log_pos (by norm_num)
  let C := A + (K + (4 * K) * Real.sqrt B) / l₀ ^ 2
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun s d θ i hds => ?_⟩
  let q := slopeTilt g θ
  let L : ℝ := 2 + (s : ℕ)
  let r (n : ℕ+) : ℝ := ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  let X := km4LengthCentered g q s i
  let Y := km4LengthCentered g q (s + d) i
  let U := fun w => max (Y w - X w) 0
  let V := fun w => max (X w - Y w) 0
  have hr₀ (n : ℕ+) : 1 ≤ ((n : ℕ) : ℝ) := by
    have hn : 1 ≤ (n : ℕ) := n.pos
    exact_mod_cast hn
  have hr₁ (n : ℕ+) : 1 ≤ r n := Real.one_le_rpow (hr₀ n) (by norm_num)
  have hpos (n : ℕ+) : 0 < r n := zero_lt_one.trans_le (hr₁ n)
  have hL : 3 ≤ L := by dsimp only [L]; linarith only [hr₀ s]
  have hL₀ : 0 < L := (by norm_num : (0 : ℝ) < 3).trans_le hL
  have hlog : l₀ ≤ Real.log L := Real.log_le_log (by norm_num) hL
  have hlog₂ : l₀ ^ 2 ≤ Real.log L ^ 2 := pow_le_pow_left₀ hl₀.le hlog 2
  have hX := km4_measurable_lengthCentered g q s i
  have hY := km4_measurable_lengthCentered g q (s + d) i
  have hU₀ (w : Config 1) : 0 ≤ U w := le_max_right _ _
  have hUtail (z : ℝ) (hz : 1 ≤ z) :
      P {w | z * r d < |U w|} ≤ ENNReal.ofReal (C₀ * Real.exp (-(c * z ^ β))) := by
    have heq : {w | z * r d < |U w|} = {w | z * r d < Y w - X w} := by
      ext w
      simp only [mem_ofPred_eq, abs_of_nonneg (hU₀ w), U, lt_max_iff]
      exact or_iff_left (not_lt_of_ge (mul_nonneg (zero_le_one.trans hz) (hpos d).le))
    rw [heq]
    exact length_upper_tail F P hU hP g hg θ s d i _ _
      (fun y => htail θ d y z hz)
  obtain ⟨hUp, hU₂⟩ := hmoment P U ((hY.sub hX).max measurable_const) (r d) (hpos d) hUtail
  obtain ⟨hXp, hX₂⟩ := hmoment P X hX (r s) (hpos s) (fun z hz => htail θ s i z hz)
  obtain ⟨hYp, hY₂⟩ := hmoment P Y hY (r (s + d)) (hpos (s + d))
    (fun z hz => htail θ (s + d) i z hz)
  have hUi : Integrable U P := hUp.integrable (by norm_num)
  have hVi : Integrable V P :=
    ((hXp.integrable (by norm_num)).sub (hYp.integrable (by norm_num))).sup (integrable_const 0)
  have hUmean : (∫ w, U w ∂P) ≤ K * r d := by
    have h := length_exception_integral P hUp MeasurableSet.univ
    simp only [setIntegral_univ, abs_of_nonneg (hU₀ _), measure_univ, ENNReal.toReal_one,
      Real.sqrt_one, mul_one] at h
    exact h.trans (length_sqrt_second_le (by positivity) hU₂)
  let t := A * r d * Real.log L ^ 2
  have hVmean : (∫ w, V w ∂P) ≤ t + (K * r s + K * r (s + d)) * Real.sqrt (B / L ^ 2) :=
    length_negative_mean P hX hY hXp hYp (by dsimp only [t]; positivity)
      (by positivity) (by positivity) (by positivity) hX₂ hY₂ (hnegative θ s d i)
  have hds' : ((d : ℕ) : ℝ) ≤ (s : ℕ) := by exact_mod_cast hds
  have hsum : r s + r (s + d) ≤ 4 * L := by
    have hrle (n : ℕ+) : r n ≤ ((n : ℕ) : ℝ) := by
      simpa only [r, Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (hr₀ n) (by norm_num : (1 : ℝ) / 3 ≤ 1)
    have hS := hrle (s + d)
    rw [PNat.add_coe, Nat.cast_add] at hS
    dsimp only [L]
    linarith only [hrle s, hS, hds', hr₀ s]
  have hsmall : (K * r s + K * r (s + d)) * Real.sqrt (B / L ^ 2) ≤ (4 * K) * Real.sqrt B := by
    rw [Real.sqrt_div hB.le, Real.sqrt_sq hL₀.le, ← mul_add]
    calc
      _ ≤ (K * (4 * L)) * (Real.sqrt B / L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hK.le) (by positivity)
      _ = _ := by field_simp
  have habs : (fun w => |Y w - X w|) = fun w => U w + V w := by
    funext w
    by_cases hw : X w ≤ Y w
    · simp [U, V, max_eq_left (sub_nonneg.mpr hw), max_eq_right (sub_nonpos.mpr hw),
        abs_of_nonneg (sub_nonneg.mpr hw)]
    · simp [U, V, max_eq_right (sub_nonpos.mpr (le_of_not_ge hw)),
        max_eq_left (sub_nonneg.mpr (le_of_not_ge hw)), abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hw))]
  change Integrable (fun w => |Y w - X w|) P ∧
    (∫ w, |Y w - X w| ∂P) ≤ C * r d * Real.log L ^ 2
  rw [habs, integral_add hUi hVi]
  refine ⟨hUi.add hVi, ?_⟩
  have hVbound := hVmean.trans (add_le_add_right hsmall t)
  have hlogfactor : 1 ≤ Real.log L ^ 2 / l₀ ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hl₀)).mpr (by simpa only [one_mul] using hlog₂)
  have hcoef : K * r d + (4 * K) * Real.sqrt B ≤
      ((K + (4 * K) * Real.sqrt B) / l₀ ^ 2) * r d * Real.log L ^ 2 := by
    calc
      _ ≤ (K + (4 * K) * Real.sqrt B) * r d := by
        rw [add_mul]
        exact add_le_add_right (le_mul_of_one_le_right (by positivity) (hr₁ d)) _
      _ ≤ ((K + (4 * K) * Real.sqrt B) * r d) * (Real.log L ^ 2 / l₀ ^ 2) :=
        le_mul_of_one_le_right (by positivity) hlogfactor
      _ = _ := by ring
  dsimp only [C, t] at hVbound ⊢
  linarith only [hUmean, hVbound, hcoef, show
    (A + (K + (4 * K) * Real.sqrt B) / l₀ ^ 2) * r d * Real.log L ^ 2 =
      A * r d * Real.log L ^ 2 +
        (K + (4 * K) * Real.sqrt B) / l₀ ^ 2 * r d * Real.log L ^ 2 by ring]

private theorem length_transfer_pair
    (P : Measure (Config 1)) (s S : ℕ+) (q : ℝ) (g : SmoothSlopeCost) (i : ℤ)
    (hfull : ∀ᵐ w ∂P, w ∈ flatProfilePairLocus s S q) :
    let f := fun w => |km4LengthCentered g q S i w - km4LengthCentered g q s i w|
    let Q := P.comap (Subtype.val : flatProfilePairLocus s S q → Config 1)
    Integrable f P → Integrable (f ∘ Subtype.val) Q ∧
      (∫ w, (f ∘ Subtype.val) w ∂Q) = ∫ w, f w ∂P := by
  intro f Q hf
  have hmap := km4_map_flatProfilePairLocus P s S q hfull
  have hm : Measurable f := continuous_abs.measurable.comp
    ((km4_measurable_lengthCentered g q S i).sub (km4_measurable_lengthCentered g q s i))
  refine ⟨?_, ?_⟩
  · apply (integrable_map_measure hm.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp
    change Integrable f ((P.comap Subtype.val).map
      (Subtype.val : flatProfilePairLocus s S q → Config 1))
    rwa [hmap]
  · change (∫ w, f w.1 ∂Q) = _
    rw [← integral_map measurable_subtype_coe.aemeasurable (hm.aestronglyMeasurable), hmap]

/-- Comparison of two flat profiles in the same environment at neighboring lengths
(landscape.tex lines 851–856). -/
theorem km4_compare_profile_lengths
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ+) (Δ : ℕ) (θ : Slope) (i : ℤ),
      Δ ≤ (s : ℕ) →
      let q := slopeTilt g θ
      let S : ℕ+ := ⟨(s : ℕ) + Δ, Nat.add_pos_left s.2 _⟩
      let f := fun w : flatProfilePairLocus s S q =>
        |flatProfilePath S q ⟨w.1, w.2.2⟩ i - flatProfilePath s q ⟨w.1, w.2.1⟩ i -
          Δ * dualSlopeCost g.1 q|
      Integrable f (P.comap Subtype.val) ∧
        (∫ w, f w ∂P.comap Subtype.val) ≤
          C * (1 + (Δ : ℝ)) ^ ((1 : ℝ) / 3) * Real.log (2 + (s : ℕ)) ^ 2 := by
  obtain ⟨C, hC, hest⟩ := length_ambient_estimate F P _hU _hP g _hg
  refine ⟨C, hC, fun s Δ θ i hΔ => ?_⟩
  let q := slopeTilt g θ
  by_cases hzero : Δ = 0
  · subst Δ
    let f₀ := fun w : flatProfilePairLocus s s (slopeTilt g θ) =>
      |flatProfilePath s (slopeTilt g θ) ⟨w.1, w.2.2⟩ i -
        flatProfilePath s (slopeTilt g θ) ⟨w.1, w.2.1⟩ i - (0 : ℕ) * dualSlopeCost g.1 (slopeTilt g θ)|
    change Integrable f₀ (P.comap Subtype.val) ∧ (∫ w, f₀ w ∂P.comap Subtype.val) ≤ _
    have heq : f₀ = 0 := by
      funext w
      simp only [f₀, Nat.cast_zero, zero_mul, sub_self, abs_zero, Pi.zero_apply]
    rw [heq]
    simp only [Pi.zero_apply, integral_zero]
    exact ⟨integrable_zero _ ℝ _, by positivity⟩
  let d : ℕ+ := ⟨Δ, Nat.pos_of_ne_zero hzero⟩
  have hds : d ≤ s := hΔ
  have hpos : Integrable (fun w => |km4LengthCentered g q (s + d) i w -
        km4LengthCentered g q s i w|) P ∧
      (∫ w, |km4LengthCentered g q (s + d) i w - km4LengthCentered g q s i w| ∂P) ≤
        C * (Δ : ℝ) ^ ((1 : ℝ) / 3) * Real.log (2 + (s : ℕ)) ^ 2 := by
    by_cases hone : Δ = 1
    · have hd : d = 1 := PNat.eq hone
      simpa only [hd, hone, Nat.cast_one, PNat.val_ofNat] using hest s 1 θ i (hd ▸ hds)
    · exact hest s d θ i hds
  have hfull := km4_ae_flatProfilePairLocus F P _hU _hP g _hg θ s (s + d)
  obtain ⟨hint, hEq⟩ := length_transfer_pair P s (s + d) q g i hfull hpos.1
  let S : ℕ+ := s + d
  let f := fun w : flatProfilePairLocus s S q =>
    |flatProfilePath S q ⟨w.1, w.2.2⟩ i - flatProfilePath s q ⟨w.1, w.2.1⟩ i -
      Δ * dualSlopeCost g.1 q|
  have hfun : f = (fun w : flatProfilePairLocus s S q =>
      |km4LengthCentered g q S i w.1 - km4LengthCentered g q s i w.1|) := by
    funext w
    simp only [f, km4_length_profile_node, km4LengthCentered, S, PNat.add_coe, Nat.cast_add]
    change |(corLinearExit 0 ((s : ℕ) + Δ : ℕ) q i w.1).toReal -
      (corLinearExit 0 (s : ℕ) q i w.1).toReal - Δ * dualSlopeCost g.1 q| = _
    congr 1
    change _ = (corLinearExit 0 ((s : ℕ) + Δ : ℕ) q i w.1).toReal -
      (((s : ℕ) : ℝ) + Δ) * dualSlopeCost g.1 q -
      ((corLinearExit 0 (s : ℕ) q i w.1).toReal - (s : ℕ) * dualSlopeCost g.1 q)
    ring
  change Integrable f (P.comap Subtype.val) ∧ (∫ w, f w ∂P.comap Subtype.val) ≤ _
  rw [hfun]
  refine ⟨hint, hEq.trans_le (hpos.2.trans ?_)⟩
  gcongr
  exact le_add_of_nonneg_left zero_le_one

end FPPFluctuations.Landscape.Lattice
