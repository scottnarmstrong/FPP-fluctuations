module

public import FPPFluctuations.Landscape.Main.Single.Backward.Height
public import KPZDirectedLandscape.Brownian.Glue.Law
import FPPFluctuations.Landscape.Main.Single.Envelope.Tail
import KPZDirectedLandscape.Brownian.Tail.Sublinear
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Compact

/-! The real backward value of a drifted Brownian input (landscape.tex eq. (eq:V), lines
976–1083): it is read off the height-change supremum, is measurable at each point, and is
almost surely a continuous function of the starting point. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape

/-- The real backward readout: the input at `x` minus the real part of the height change, so that
`backReadout + d * x` is the backward infimum of `B y + d * y - L(x, 0; y, t)`. -/
@[expose] noncomputable def backReadout (t : ℝ) (ht : 0 < t) (d x : ℝ)
    (w : Field × C(ℝ, ℝ)) : ℝ :=
  w.2 x - (Single.heightChange t ht univ d x w).toReal

theorem km4_measurable_backReadout (t : ℝ) (ht : 0 < t) (d x : ℝ) :
    Measurable (backReadout t ht d x) :=
  ((ContinuousMap.measurable_eval x).comp measurable_snd).sub
    (Single.measurable_heightChange t ht univ d x).ereal_toReal

/-- A real height change is the drifted input at the start minus the backward value. -/
theorem km4_backward_value_of_heightChange (t : ℝ) (ht : 0 < t) (d x : ℝ)
    (w : Field × C(ℝ, ℝ)) (r : ℝ) (h : Single.heightChange t ht univ d x w = (r : EReal)) :
    is_backward_value w.1 w.2 t ht d x (w.2 x + d * x - r) := by
  unfold is_backward_value
  constructor
  · rintro _ ⟨y, rfl⟩
    have hy : ((fieldAt w.1 0 t ht x y - w.2 y + w.2 x - d * (y - x) : ℝ) : EReal) ≤
        (r : EReal) := by
      rw [← h]
      exact le_iSup (fun z : (univ : Set ℝ) => ((fieldAt w.1 0 t ht x z - w.2 z + w.2 x -
        d * ((z : ℝ) - x) : ℝ) : EReal)) ⟨y, mem_univ y⟩
    have hy' := EReal.coe_le_coe_iff.mp hy
    linarith only [hy']
  · intro b hb
    have hle : Single.heightChange t ht univ d x w ≤ ((w.2 x + d * x - b : ℝ) : EReal) := by
      refine iSup_le fun z => EReal.coe_le_coe ?_
      have hz := hb (mem_range_self (z : ℝ))
      linarith only [hz]
    rw [h] at hle
    linarith only [EReal.coe_le_coe_iff.mp hle]

/-- Almost surely the field lies below one parabola with linearly growing height. -/
private theorem backvalue_ae_field_bound (μ : FieldLaw) (hμ : criterion_geometry μ)
    (t : ℝ) (ht : 0 < t) :
    ∃ k : ℝ, 0 < k ∧ ∀ᵐ K ∂(μ : Measure Field), ∃ α β : ℝ, ∀ x z : ℝ,
      fieldAt K 0 t ht x z ≤ α + β * |x| - k * (z - x) ^ 2 := by
  obtain ⟨c, C, κ, hc, hC, hκ, htail⟩ := Single.measure_single_envelope μ hμ
  let bound (v x : ℝ) := C * t ^ ((1 : ℝ) / 3) *
    (v + Real.log (2 + |x| / t ^ ((2 : ℝ) / 3)))
  have hevent : ∀ᵐ K ∂(μ : Measure Field), ∃ v : ℝ, ∀ x z : ℝ,
      fieldAt K 0 t ht x z ≤ bound v x - c * |x - z| ^ 2 / t := by
    rw [ae_iff]
    have hlim : Tendsto (fun v : ℝ => ENNReal.ofReal (C * Real.exp (-c * v ^ κ)))
        atTop (𝓝 0) := by
      have hpow := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
        (tendsto_rpow_atTop (show 0 < κ by linarith only [hκ]))
      simpa only [Function.comp_apply, mul_zero, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal ((Real.tendsto_exp_atBot.comp hpow).const_mul C)
    apply le_antisymm ?_ bot_le
    refine ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun v hv => ?_)
    refine (measure_mono ?_).trans (htail t ht v hv)
    intro K hK
    change ¬ ∃ v : ℝ, ∀ x z : ℝ,
      fieldAt K 0 t ht x z ≤ bound v x - c * |x - z| ^ 2 / t at hK
    have hvbad : ¬ ∀ x z : ℝ, fieldAt K 0 t ht x z ≤
        bound v x - c * |x - z| ^ 2 / t := fun h => hK ⟨v, h⟩
    push Not at hvbad
    obtain ⟨x, z, hz⟩ := hvbad
    exact ⟨t, ht, le_rfl, x, z, hz⟩
  refine ⟨c / t, div_pos hc ht, hevent.mono ?_⟩
  rintro K ⟨v, hK⟩
  set a := C * t ^ ((1 : ℝ) / 3) with ha_def
  set s := t ^ ((2 : ℝ) / 3) with hs_def
  have ha : 0 < a := mul_pos hC (Real.rpow_pos_of_pos ht _)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  refine ⟨a * (v + 1), a / s, fun x z => ?_⟩
  have hlog : Real.log (2 + |x| / s) ≤ 1 + |x| / s := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + |x| / s by positivity)
    linarith only [this]
  have h1 := mul_le_mul_of_nonneg_left hlog ha.le
  have hq : c * |x - z| ^ 2 / t = c / t * (z - x) ^ 2 := by
    rw [sq_abs]
    ring
  have h2 := hK x z
  simp only [bound, hq] at h2
  have h3 : a / s * |x| = a * (|x| / s) := by ring
  rw [h3]
  linarith only [h1, h2]

/-- A path with sublinear growth at both ends is below a translate of the absolute value. -/
private theorem backvalue_abs_path_le (B : C(ℝ, ℝ))
    (hTop : Tendsto (fun z : ℝ => B z / |z|) atTop (𝓝 0))
    (hBot : Tendsto (fun z : ℝ => B z / |z|) atBot (𝓝 0)) :
    ∃ A : ℝ, ∀ z : ℝ, |B z| ≤ A + |z| := by
  obtain ⟨p, hp⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hTop 1 zero_lt_one)
  obtain ⟨q, hq⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hBot 1 zero_lt_one)
  let l := min q (-1)
  let u := max p 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := l) (b := u)).bddAbove_image
    (B.continuous.abs.continuousOn)
  refine ⟨max M 0, fun z => ?_⟩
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

/-- Far from a unit window of starts, the drifted objective stays below its diagonal value. -/
private theorem backvalue_far_le_diag (w : Field × C(ℝ, ℝ)) (t : ℝ) (ht : 0 < t) (d : ℝ)
    {k α β A : ℝ} (hk : 0 < k)
    (hK : ∀ x z : ℝ, fieldAt w.1 0 t ht x z ≤ α + β * |x| - k * (z - x) ^ 2)
    (hB : ∀ z : ℝ, |w.2 z| ≤ A + |z|) (x₀ : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ x ∈ Icc (x₀ - 1) (x₀ + 1), ∀ z : ℝ, z ∉ Icc (x₀ - R) (x₀ + R) →
      fieldAt w.1 0 t ht x z - w.2 z - d * z ≤ fieldAt w.1 0 t ht x x - w.2 x - d * x := by
  let g : ℝ → ℝ := fun x => fieldAt w.1 0 t ht x x - w.2 x - d * x
  have hg : Continuous g := by
    have hdiag : Continuous fun x : ℝ => fieldAt w.1 0 t ht x x :=
      w.1.continuous.comp ((by fun_prop : Continuous fun x : ℝ => (x, (0 : ℝ), x, t)).subtype_mk
        fun _ => ht)
    exact (hdiag.sub w.2.continuous).sub (continuous_const.mul continuous_id)
  obtain ⟨xm, -, hxm⟩ := (isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith only)) hg.continuousOn
  let m := g xm
  let b := 1 + |d|
  let c₀ := α + |β| * (|x₀| + 1) + A + b * (|x₀| + 1)
  let R₀ := (b + |c₀ - m|) / k + 1
  have hb : 0 ≤ b := by positivity
  have hR₀ : 1 ≤ R₀ := le_add_of_nonneg_left (by positivity)
  refine ⟨R₀ + 1, by linarith only [hR₀], fun x hx z hz => ?_⟩
  have hxx : |x - x₀| ≤ 1 := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have hxabs : |x| ≤ |x₀| + 1 := by
    have := abs_add_le (x - x₀) x₀
    rw [sub_add_cancel] at this
    linarith only [this, hxx]
  have hzfar : R₀ + 1 < |z - x₀| := by
    by_contra hcon
    push Not at hcon
    exact hz (mem_Icc.mpr ⟨by linarith only [(abs_le.mp hcon).1],
      by linarith only [(abs_le.mp hcon).2]⟩)
  set u := |z - x| with hu
  have hzu : |z - x₀| ≤ u + |x - x₀| := by
    have := abs_add_le (z - x) (x - x₀)
    rwa [sub_add_sub_cancel] at this
  have huR : R₀ ≤ u := by linarith only [hzfar, hzu, hxx]
  have hzabs : |z| ≤ u + |x| := by
    have := abs_add_le (z - x) x
    rwa [sub_add_cancel] at this
  have hku : b + |c₀ - m| ≤ k * u := by
    have h1 : (b + |c₀ - m|) / k ≤ u := by linarith only [huR]
    have h2 := (div_le_iff₀ hk).mp h1
    linarith only [h2]
  have hu1 : 1 ≤ u := hR₀.trans huR
  have hquad : b * u + |c₀ - m| ≤ k * u ^ 2 := by
    have h1 : (b + |c₀ - m|) * u ≤ k * u * u :=
      mul_le_mul_of_nonneg_right hku (by linarith only [hu1])
    have h2 : |c₀ - m| ≤ |c₀ - m| * u := le_mul_of_one_le_right (abs_nonneg _) hu1
    nlinarith only [h1, h2]
  have hsq : (z - x) ^ 2 = u ^ 2 := (sq_abs (z - x)).symm
  have hfield := hK x z
  rw [hsq] at hfield
  have hβ : β * |x| ≤ |β| * (|x₀| + 1) := (le_abs_self _).trans (by
    rw [abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_left hxabs (abs_nonneg β))
  have hBz : -w.2 z ≤ A + |z| := (neg_le_abs (w.2 z)).trans (hB z)
  have hdz : -(d * z) ≤ |d| * |z| := by
    rw [← abs_mul]
    exact neg_le_abs (d * z)
  have hzb : |z| + |d| * |z| ≤ b * (u + |x₀| + 1) := by
    have : |z| ≤ u + |x₀| + 1 := by linarith only [hzabs, hxabs]
    have h := mul_le_mul_of_nonneg_left this hb
    linarith only [h]
  have hmin : m ≤ g x := hxm hx
  have hcm : c₀ - |c₀ - m| ≤ m := by linarith only [le_abs_self (c₀ - m)]
  change _ ≤ g x
  linarith only [hfield, hβ, hBz, hdz, hzb, hquad, hcm, hmin]

/-- Near any start, the height change equals a continuous compact maximum plus the drifted
input at the start. -/
private theorem backvalue_local_formula (w : Field × C(ℝ, ℝ)) (t : ℝ) (ht : 0 < t) (d : ℝ)
    {k α β A : ℝ} (hk : 0 < k)
    (hK : ∀ x z : ℝ, fieldAt w.1 0 t ht x z ≤ α + β * |x| - k * (z - x) ^ 2)
    (hB : ∀ z : ℝ, |w.2 z| ≤ A + |z|) (x₀ : ℝ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x ∈ Icc (x₀ - 1) (x₀ + 1),
      Single.heightChange t ht univ d x w = ((g x + w.2 x + d * x : ℝ) : EReal) := by
  obtain ⟨R, hR, hfar⟩ := backvalue_far_le_diag w t ht d hk hK hB x₀
  let f : ℝ → ℝ → ℝ := fun x z => fieldAt w.1 0 t ht x z - w.2 z - d * z
  have hf : Continuous ↿f := by
    have hL : Continuous fun p : ℝ × ℝ => fieldAt w.1 0 t ht p.1 p.2 :=
      w.1.continuous.comp ((by fun_prop :
        Continuous fun p : ℝ × ℝ => (p.1, (0 : ℝ), p.2, t)).subtype_mk fun _ => ht)
    exact (hL.sub (w.2.continuous.comp continuous_snd)).sub
      (continuous_const.mul continuous_snd)
  let Z := Icc (x₀ - R) (x₀ + R)
  refine ⟨fun x => sSup (f x '' Z), isCompact_Icc.continuous_sSup hf, fun x hx => ?_⟩
  have hxZ : x ∈ Z := ⟨by linarith only [hx.1, hR], by linarith only [hx.2, hR]⟩
  obtain ⟨zm, hzm, hmax⟩ := (isCompact_Icc (a := x₀ - R) (b := x₀ + R)).exists_isMaxOn
    ⟨x, hxZ⟩ (hf.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
  have hsup : sSup (f x '' Z) = f x zm :=
    IsGreatest.csSup_eq ⟨mem_image_of_mem _ hzm, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  have hle (z : ℝ) : f x z ≤ f x zm := by
    by_cases hz : z ∈ Z
    · exact hmax hz
    · exact (hfar x hx z hz).trans (hmax hxZ)
  change Single.heightChange t ht univ d x w = ((sSup (f x '' Z) + w.2 x + d * x : ℝ) : EReal)
  rw [hsup]
  have hterm (z : ℝ) : fieldAt w.1 0 t ht x z - w.2 z + w.2 x - d * (z - x) =
      f x z + w.2 x + d * x := by
    simp only [f]
    ring
  apply le_antisymm
  · refine iSup_le fun z => ?_
    rw [hterm]
    exact EReal.coe_le_coe (by linarith only [hle z])
  · have := le_iSup (fun z : (univ : Set ℝ) => ((fieldAt w.1 0 t ht x z - w.2 z + w.2 x -
      d * ((z : ℝ) - x) : ℝ) : EReal)) ⟨zm, mem_univ zm⟩
    rw [hterm] at this
    exact this

/-- Almost surely the backward readout is continuous in the start and gives the backward value
at every start. -/
theorem km4_ae_backReadout (μ : FieldLaw) (hμ : criterion_geometry μ) (t : ℝ) (ht : 0 < t)
    (d : ℝ) :
    ∀ᵐ w ∂(μ : Measure Field).prod (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)),
      Continuous (fun x => backReadout t ht d x w) ∧
      ∀ x, is_backward_value w.1 w.2 t ht d x (backReadout t ht d x w + d * x) := by
  obtain ⟨k, hk, hfield⟩ := backvalue_ae_field_bound μ hμ t ht
  have hpath : ∀ᵐ B ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)),
      ∃ A : ℝ, ∀ z, |B z| ≤ A + |z| := by
    filter_upwards [Brownian.ae_tendsto_sublinear
      (Brownian.is_two_sided_brownian_brownianLaw 2 0)] with B hB
    simp only [zero_mul, sub_zero] at hB
    exact backvalue_abs_path_le B hB.1 hB.2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfield,
    Measure.quasiMeasurePreserving_snd.ae hpath] with w hK hB
  obtain ⟨α, β, hK⟩ := hK
  obtain ⟨A, hB⟩ := hB
  have hloc := backvalue_local_formula w t ht d hk hK hB
  refine ⟨continuous_iff_continuousAt.mpr fun x₀ => ?_, fun x => ?_⟩
  · obtain ⟨g, hg, hx⟩ := hloc x₀
    have hcont : Continuous fun x => -g x - d * x := by fun_prop
    refine hcont.continuousAt.congr (Filter.eventually_of_mem
      (Icc_mem_nhds (a := x₀ - 1) (b := x₀ + 1) (by linarith only) (by linarith only))
      fun x hx' => ?_)
    change -g x - d * x = backReadout t ht d x w
    rw [backReadout, hx x hx', EReal.toReal_coe]
    ring
  · obtain ⟨g, -, hx⟩ := hloc x
    have hmem : x ∈ Icc (x - 1) (x + 1) := ⟨by linarith only, by linarith only⟩
    have h := km4_backward_value_of_heightChange t ht d x w _ (hx x hmem)
    convert h using 1
    rw [backReadout, hx x hmem, EReal.toReal_coe]
    ring

end FPPFluctuations.Landscape.Lattice
