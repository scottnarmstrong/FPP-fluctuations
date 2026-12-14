module

public import FPPFluctuations.Landscape.Main.Lattice.Upper.Window
public import KPZDirectedLandscape.Brownian.Glue.Law
import KPZDirectedLandscape.Brownian.Tail.Sublinear
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod

/-! Coercivity for the unrestricted join objective of landscape.tex, lines 1046–1057. -/

public section

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape
open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

private theorem growth_abs_le_add_abs {x y : ℝ} : |y| ≤ |x| + |x - y| := by
  calc
    |y| = |(y - x) + x| := by rw [sub_add_cancel]
    _ ≤ |y - x| + |x| := abs_add_le _ _
    _ = _ := by rw [abs_sub_comm y x, add_comm]

private theorem growth_weight_le {s Z : ℝ} (hs : 0 < s) (hZ : 0 ≤ Z) :
    Z * s ^ ((3 : ℝ) / 4) ≤ s + Z ^ 4 := by
  have he : (s ^ ((1 : ℝ) / 4)) ^ 3 = s ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_mul_natCast hs.le]
    norm_num
  by_cases h : Z ≤ s ^ ((1 : ℝ) / 4)
  · calc
      _ ≤ s ^ ((1 : ℝ) / 4) * s ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hs.le _)
      _ = s := by rw [← Real.rpow_add hs, show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · rw [← he]
    calc
      _ ≤ Z * Z ^ 3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.rpow_nonneg hs.le _) (le_of_not_ge h) 3) hZ
      _ = Z ^ 4 := by ring
      _ ≤ _ := le_add_of_nonneg_left hs.le

/-- The two lattice envelopes bound the objective from below by a linear function of
the absolute endpoint, with additive cost at most quartic in the profile envelope. -/
theorem km4_lattice_objective_lower {X K d x y Z Z' : ℝ} (hZ' : 0 ≤ Z')
    (hX : |X| ≤ Z' * (1 + |y|) ^ ((3 : ℝ) / 4))
    (hK : K ≤ Z - (|d| + 2) * |x - y|) :
    |y| - (2 * |x| + 1 + Z + (Z') ^ 4) ≤ X + d * (y - x) - K := by
  have hweight := (growth_weight_le (show 0 < 1 + |y| by positivity) hZ')
  have hlinear := neg_abs_le (d * (y - x))
  rw [abs_mul, abs_sub_comm y x, ← neg_mul] at hlinear
  linarith only [hX, hweight, neg_abs_le X, hlinear, hK, growth_abs_le_add_abs (x := x) (y := y)]

private theorem growth_brownian_abs_le (B : C(ℝ, ℝ))
    (hTop : Tendsto (fun z : ℝ => B z / |z|) atTop (𝓝 0))
    (hBot : Tendsto (fun z : ℝ => B z / |z|) atBot (𝓝 0)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℝ, |B z| ≤ A + |z| := by
  obtain ⟨p, hp⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hTop 1 zero_lt_one)
  obtain ⟨q, hq⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hBot 1 zero_lt_one)
  let l := min q (-1)
  let u := max p 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := l) (b := u)).bddAbove_image
    (B.continuous.abs.continuousOn)
  refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
  have hbound (hz : z ≠ 0) (hh : dist (B z / |z|) 0 < 1) : |B z| ≤ max M 0 + |z| := by
    rw [Real.dist_eq, sub_zero, abs_div, abs_abs] at hh
    have hlin : |B z| ≤ |z| := by
      simpa only [one_mul] using ((div_lt_iff₀ (abs_pos.mpr hz)).mp hh).le
    exact hlin.trans (le_add_of_nonneg_left (le_max_right M 0))
  rcases lt_or_ge z l with hz | hz
  · have hzneg : z < 0 := hz.trans_le ((min_le_right q (-1)).trans (by norm_num))
    exact hbound hzneg.ne (hq z (hz.le.trans (min_le_left _ _)))
  rcases le_or_gt z u with hz' | hz'
  · exact ((hM (mem_image_of_mem _ ⟨hz, hz'⟩)).trans
      (le_max_left M 0)).trans (le_add_of_nonneg_right (abs_nonneg z))
  · have hzpos : 0 < z := (by norm_num : (0 : ℝ) ≤ 1).trans_lt
      ((le_max_right p 1).trans_lt hz')
    exact hbound hzpos.ne' (hp z ((le_max_left _ _).trans hz'.le))

private theorem growth_ae_prod {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure Q]
    {A : Ω → Prop} {B : Ω' → Prop} (hA : ∀ᵐ w ∂P, A w) (hB : ∀ᵐ w ∂Q, B w) :
    ∀ᵐ w ∂P.prod Q, A w.1 ∧ B w.2 := by
  obtain ⟨s, hs, hsm, hs0⟩ := exists_measurable_superset_of_null (ae_iff.mp hA)
  obtain ⟨u, hu, hum, hu0⟩ := exists_measurable_superset_of_null (ae_iff.mp hB)
  have h₁ : sᶜ ∈ ae P := compl_mem_ae_iff.mpr hs0
  have h₂ : uᶜ ∈ ae Q := compl_mem_ae_iff.mpr hu0
  have hprod : ∀ᵐ w ∂P.prod Q, w ∈ sᶜ ×ˢ uᶜ := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (hsm.compl.prod hum.compl)).mpr ?_
    filter_upwards [h₁] with w hw
    exact Filter.Eventually.mono (show ∀ᵐ z ∂Q, z ∈ uᶜ from h₂) fun z hz => ⟨hw, hz⟩
  filter_upwards [hprod] with w hw
  exact ⟨not_not.mp (fun h => hw.1 (hs h)), not_not.mp (fun h => hw.2 (hu h))⟩

/-- At fixed time, the limit objective has a common almost-sure linear lower bound
for all starts in a window of width `t ^ (2/3)`. -/
theorem km4_limit_objective_lower
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (g : SmoothSlopeCost) (ζ : ProbeExponent) (σ : Slope → ℝ)
    (hσ : is_sigma P g ζ σ) (hg₂ : ∀ θ : Slope, 0 < slopeCurvature g θ)
    (θ : ℕ+ → Slope) (μ : FieldLaw) (subseq : ℕ+ → ℕ+)
    (hF : UsefulLaw F) (hP : IsIIDWeights P F)
    (hg : IsTimeConstant P g.1) (hs : StrictMono subseq)
    (hl : Tendsto (fun j => let v := θ (subseq j)
      latticeLaw P (subseq j) g v (latticeUnits g σ v (hσ.2.1 v) (hg₂ v))) atTop (𝓝 μ))
    (t : ℝ) (ht : 0 < t) (d x₀ : ℝ) :
    ∀ᵐ w ∂(μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)),
      ∃ M : ℝ, ∀ x ∈ Icc x₀ (x₀ + t ^ ((2 : ℝ) / 3)), ∀ y : ℝ,
        |y| - M ≤ w.2 y + d * (y - x) - fieldAt w.1 0 t ht x y := by
  obtain ⟨c, C, hc, _, htail⟩ := km4_limit_upper F P g ζ σ hσ hg₂ θ μ subseq hF hP hg hs hl
  let W := t ^ ((2 : ℝ) / 3)
  have hfield : ∀ᵐ K ∂(μ : Measure Field), ∃ M : ℝ,
      ∀ x ∈ Icc x₀ (x₀ + W), ∀ y : ℝ, fieldAt K 0 t ht x y ≤ M - c * |x - y| ^ 2 / t := by
    rw [ae_iff]
    have hlim : Tendsto (fun v : ℝ => ENNReal.ofReal (C * Real.exp (-c * v ^ ((3 : ℝ) / 2))))
        atTop (𝓝 0) := by
      have hpow := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
        (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 2 by norm_num))
      simpa only [Function.comp_apply, mul_zero, ENNReal.ofReal_zero, neg_mul] using
        ENNReal.tendsto_ofReal ((Real.tendsto_exp_atBot.comp hpow).const_mul C)
    apply le_antisymm ?_ bot_le
    refine ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun v hv => ?_)
    refine (measure_mono ?_).trans (htail t ht x₀ v hv)
    intro K hK
    change ¬ ∃ M : ℝ, ∀ x ∈ Icc x₀ (x₀ + W), ∀ y : ℝ,
      fieldAt K 0 t ht x y ≤ M - c * |x - y| ^ 2 / t at hK
    have hbad : ¬ ∀ x ∈ Icc x₀ (x₀ + W), ∀ y : ℝ, fieldAt K 0 t ht x y ≤
        v * t ^ ((1 : ℝ) / 3) - c * |x - y| ^ 2 / t :=
      fun h => hK ⟨_, h⟩
    push Not at hbad
    obtain ⟨x, hx, y, hy⟩ := hbad
    exact ⟨t, ht, le_rfl, x, hx, y, sub_lt_iff_lt_add.mp hy⟩
  have hB := Brownian.ae_tendsto_sublinear (Brownian.is_two_sided_brownian_brownianLaw 2 0)
  have hpath : ∀ᵐ B ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)),
      ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, |B y| ≤ A + |y| := by
    filter_upwards [hB] with B h
    exact growth_brownian_abs_le B
      (by simpa only [zero_mul, sub_zero] using h.1)
      (by simpa only [zero_mul, sub_zero] using h.2)
  filter_upwards [growth_ae_prod _ _ hfield hpath] with w hw
  obtain ⟨⟨M, hM⟩, ⟨A, _, hA⟩⟩ := hw
  let a := c / t
  let D := |d| + 2
  have ha : 0 < a := div_pos hc ht
  let E := D ^ 2 / (4 * a)
  refine ⟨A + M + 2 * (|x₀| + W) + E, fun x hx y => ?_⟩
  have hxW : |x - x₀| ≤ W := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith only [hx.2]
  have hxabs : |x| ≤ |x₀| + W :=
    (growth_abs_le_add_abs (x := x₀) (y := x)).trans
      (by rw [abs_sub_comm]; exact add_le_add le_rfl hxW)
  have hquad : D * |x - y| ≤ a * |x - y| ^ 2 + E := by
    have he : a * (D / (2 * a)) ^ 2 = E := by
      dsimp [E]
      field_simp
      ring
    have hd : 2 * a * (D / (2 * a)) = D := by field_simp
    have h := mul_nonneg ha.le (sq_nonneg (|x - y| - D / (2 * a)))
    rw [sub_sq, mul_add, mul_sub, he,
      show a * (2 * |x - y| * (D / (2 * a))) = (2 * a * (D / (2 * a))) * |x - y| by ring,
      hd] at h
    linarith only [h]
  have hlinear := neg_abs_le (d * (y - x))
  rw [abs_mul, abs_sub_comm y x, ← neg_mul] at hlinear
  have hfield' : fieldAt w.1 0 t ht x y ≤ M - a * |x - y| ^ 2 := by
    simpa only [a, div_mul_eq_mul_div] using hM x hx y
  dsimp only [D] at hquad
  have htri := growth_abs_le_add_abs (x := x) (y := y)
  linarith only [hquad, hfield', hlinear, hA y, neg_abs_le (w.2 y), htri, hxabs]

end FPPFluctuations.Landscape.Lattice
