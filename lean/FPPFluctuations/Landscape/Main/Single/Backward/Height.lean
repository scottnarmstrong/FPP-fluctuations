module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionBrownian
public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import FPPFluctuations.Landscape.Main.Single.Envelope.Tail
import FPPFluctuations.Landscape.Main.Single.Wiener.Bridge
import KPZDirectedLandscape.Brownian.Tail.Sublinear
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! The height-change supremum from ls:279–281 has measurable readouts and is almost surely
finite simultaneously at every spatial point and drift at a fixed positive time. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

abbrev BrownianField := Field × C(ℝ, ℝ)

/-- The independent product law in the root Brownian criterion (ls:214–219). -/
noncomputable def singleProductLaw (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ)) :
    Measure BrownianField :=
  (μ : Measure Field).prod (W : Measure C(ℝ, ℝ))

/-- The restricted height-change objective, including full space when S is univ (ls:279–281). -/
noncomputable def heightChange (t : ℝ) (ht : 0 < t) (S : Set ℝ) (d x : ℝ)
    (w : BrownianField) : EReal :=
  ⨆ z : S, ((fieldAt w.1 0 t ht x z - w.2 z + w.2 x - d * ((z : ℝ) - x) : ℝ) : EReal)

/-- A dense sequence in a nonempty restriction computes the height-change supremum. -/
theorem heightChange_eq_iSup_dense (t : ℝ) (ht : 0 < t) (S : Set ℝ) (d x : ℝ)
    (w : BrownianField) (zs : ℕ → S) (hzs : DenseRange zs) :
    heightChange t ht S d x w =
      ⨆ n, ((fieldAt w.1 0 t ht x (zs n) - w.2 (zs n) + w.2 x -
        d * ((zs n : ℝ) - x) : ℝ) : EReal) := by
  let value (z : S) : ℝ := fieldAt w.1 0 t ht x z - w.2 z + w.2 x - d * ((z : ℝ) - x)
  have heval : Continuous (fun z : S => fieldAt w.1 0 t ht x z) := by
    have htuple : Continuous (fun z : S => (x, (0 : ℝ), (z : ℝ), t)) := by fun_prop
    exact w.1.continuous.comp (htuple.subtype_mk fun _ => ht)
  have hvalue : Continuous value :=
    ((heval.sub (w.2.continuous.comp continuous_subtype_val)).add continuous_const).sub
      (continuous_const.mul (continuous_subtype_val.sub continuous_const))
  change (⨆ z : S, (value z : EReal)) = ⨆ n, (value (zs n) : EReal)
  apply le_antisymm
  · apply iSup_le
    intro z
    exact hzs.induction_on z
      (isClosed_le (continuous_coe_real_ereal.comp hvalue) continuous_const)
      (fun n => le_iSup (fun n => (value (zs n) : EReal)) n)
  · exact iSup_le fun n => le_iSup (fun z : S => (value z : EReal)) (zs n)

/-- In particular, full-space and closed-window height changes are measurable. -/
theorem measurable_heightChange (t : ℝ) (ht : 0 < t) (S : Set ℝ) (d x : ℝ) :
    Measurable (heightChange t ht S d x) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · let _ : IsEmpty S := hS
    change Measurable (fun w => heightChange t ht S d x w)
    simpa only [heightChange, iSup_of_empty] using
      (measurable_const : Measurable (fun _ : BrownianField => (⊥ : EReal)))
  · let _ : Nonempty S := hS
    obtain ⟨zs, hzs⟩ := TopologicalSpace.exists_dense_seq S
    change Measurable (fun w => heightChange t ht S d x w)
    simp_rw [heightChange_eq_iSup_dense t ht S d x _ zs hzs]
    apply Measurable.iSup
    intro n
    have hfield : Measurable (fun w : BrownianField => fieldAt w.1 0 t ht x (zs n)) :=
      (ContinuousMap.measurable_eval _).comp measurable_fst
    have hpath (z : ℝ) : Measurable (fun w : BrownianField => w.2 z) :=
      (ContinuousMap.measurable_eval z).comp measurable_snd
    exact measurable_coe_real_ereal.comp
      (((hfield.sub (hpath (zs n))).add (hpath x)).sub_const _)

private theorem ae_single_field_parabola (μ : FieldLaw) (hμ : criterion_geometry μ)
    (t : ℝ) (ht : 0 < t) :
    ∃ k : ℝ, 0 < k ∧ ∀ᵐ K ∂(μ : Measure Field), ∀ x : ℝ,
      ∃ M : ℝ, ∀ z : ℝ, fieldAt K 0 t ht x z ≤ M - k * |z - x| ^ 2 := by
  obtain ⟨c, C, κ, hc, _, hκ, htail⟩ := measure_single_envelope μ hμ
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
  rintro K ⟨v, hK⟩ x
  refine ⟨bound v x, fun z => ?_⟩
  simpa only [abs_sub_comm z x, div_mul_eq_mul_div] using hK x z

private theorem abs_path_le_of_sublinear (B : C(ℝ, ℝ))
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

private theorem ae_single_prod_pair {P : Field → Prop} {Q : C(ℝ, ℝ) → Prop}
    (μ : FieldLaw) (W : ProbabilityMeasure C(ℝ, ℝ))
    (hP : ∀ᵐ K ∂(μ : Measure Field), P K)
    (hQ : ∀ᵐ B ∂(W : Measure C(ℝ, ℝ)), Q B) :
    ∀ᵐ w ∂singleProductLaw μ W, P w.1 ∧ Q w.2 := by
  classical
  obtain ⟨s, hs, hsm, hs0⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  obtain ⟨u, hu, hum, hu0⟩ := exists_measurable_superset_of_null (ae_iff.mp hQ)
  have h₁ : sᶜ ∈ ae (μ : Measure Field) := compl_mem_ae_iff.mpr hs0
  have h₂ : uᶜ ∈ ae (W : Measure C(ℝ, ℝ)) := compl_mem_ae_iff.mpr hu0
  have hprod : ∀ᵐ w ∂singleProductLaw μ W, w ∈ sᶜ ×ˢ uᶜ := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (hsm.compl.prod hum.compl)).mpr ?_
    filter_upwards [h₁] with K hK
    filter_upwards [h₂] with B hB
    exact ⟨hK, hB⟩
  exact hprod.mono fun w hw => ⟨by by_contra h; exact hw.1 (hs h), by by_contra h; exact hw.2 (hu h)⟩

theorem ae_heightChange_finite (μ : FieldLaw) (hμ : criterion_geometry μ)
    (W : ProbabilityMeasure C(ℝ, ℝ)) (hW : isTwoSidedWienerVar2 W)
    (t : ℝ) (ht : 0 < t) :
    ∀ᵐ w ∂singleProductLaw μ W, ∀ d x : ℝ,
      ∃ r : ℝ, heightChange t ht univ d x w = (r : EReal) := by
  obtain ⟨k, hk, hfield⟩ := ae_single_field_parabola μ hμ t ht
  have hpath : ∀ᵐ B ∂(W : Measure C(ℝ, ℝ)), ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |B z| ≤ A + |z| := by
    filter_upwards [Brownian.ae_tendsto_sublinear ((isTwoSidedWienerVar2_iff_kp2 W).mp hW)]
      with B hB
    simp only [zero_mul, sub_zero] at hB
    exact abs_path_le_of_sublinear B hB.1 hB.2
  filter_upwards [ae_single_prod_pair μ W hfield hpath] with w hw
  obtain ⟨A, _, hA⟩ := hw.2
  intro d x
  obtain ⟨M, hM⟩ := hw.1 x
  let upper := M + A + |x| + w.2 x + (1 + |d|) ^ 2 / (4 * k)
  have hupper : heightChange t ht univ d x w ≤ (upper : EReal) := by
    apply iSup_le
    intro z
    apply EReal.coe_le_coe
    let r := |(z : ℝ) - x|
    have hz : |(z : ℝ)| ≤ r + |x| := by
      simpa only [sub_add_cancel, r] using abs_add_le ((z : ℝ) - x) x
    have hd : -(d * ((z : ℝ) - x)) ≤ |d| * r := by
      simpa only [abs_mul, r] using neg_le_abs (d * ((z : ℝ) - x))
    have hquad : (1 + |d|) * r - k * r ^ 2 ≤ (1 + |d|) ^ 2 / (4 * k) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * k)).mpr
      nlinarith only [sq_nonneg (2 * k * r - (1 + |d|))]
    change _ ≤ upper
    dsimp only [upper]
    linarith only [hM z, (neg_le_abs (w.2 z)).trans (hA z), hz, hd, hquad]
  have hlower : (fieldAt w.1 0 t ht x x : EReal) ≤ heightChange t ht univ d x w := by
    unfold heightChange
    simpa only [sub_self, mul_zero, sub_zero, sub_add_cancel] using
      (le_iSup (fun z : (univ : Set ℝ) =>
        ((fieldAt w.1 0 t ht x z - w.2 z + w.2 x - d * ((z : ℝ) - x) : ℝ) : EReal))
        ⟨x, mem_univ x⟩)
  exact ⟨_, (EReal.coe_toReal (hupper.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le hlower).ne').symm⟩

end FPPFluctuations.Landscape.Single

end
