module

public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import FPPFluctuations.Landscape.Main.Single.Action.Actions
import FPPFluctuations.Landscape.Main.Single.Output.Output
import Mathlib.Topology.Order.Compact

/-! Compact spatial confinement for the forward action on positive-time windows (ls:242). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

/-- The kernel from time zero, with the time and output location paired. -/
noncomputable def singleProfileKernel (K : Field) (p : Ioi (0 : ℝ) × ℝ) (x : ℝ) : ℝ :=
  fieldAt K 0 p.1 p.1.property x p.2

theorem continuous_singleProfileKernel (K : Field) :
    Continuous (fun z : (Ioi (0 : ℝ) × ℝ) × ℝ => singleProfileKernel K z.1 z.2) := by
  have hc : Continuous (fun z : (Ioi (0 : ℝ) × ℝ) × ℝ =>
      (z.2, (0 : ℝ), z.1.2, (z.1.1 : ℝ))) := by fun_prop
  exact K.continuous.comp (hc.subtype_mk fun z => z.1.1.property)

private theorem ae_single_profile_quadratic (μ : FieldLaw) (hμ : criterion_geometry μ)
    (h : Barrier) (M b : ℝ) (hb : 0 < b)
    (hupper : ∀ x : ℝ, h x ≤ ((M - b * x ^ 2 : ℝ) : EReal)) :
    ∀ᵐ K ∂(μ : Measure Field), ∀ n : ℕ, ∃ U : ℝ,
      ∀ p : Ioi (0 : ℝ) × ℝ, (p.1 : ℝ) ≤ (n : ℝ) + 1 → ∀ x : ℝ,
        h x + (singleProfileKernel K p x : EReal) ≤ ((U - (b / 2) * x ^ 2 : ℝ) : EReal) := by
  apply ae_all_iff.mpr
  intro n
  let T : ℝ := (n : ℝ) + 1
  have hhalf : 0 < b / 2 := by positivity
  obtain ⟨b', C, hb', _, V, _, _, _, hwindow⟩ :=
    exists_single_output_envelope μ hμ (b / 2) T hhalf (by dsimp only [T]; positivity)
  -- Add half the input curvature before applying the output estimate.
  let penalty (x : ℝ) := (b / 2) * x ^ 2
  let tilted : Barrier := fun x => h x + (penalty x : EReal)
  have htilted (x : ℝ) : tilted x ≤ ((M - (b / 2) * x ^ 2 : ℝ) : EReal) := by
    refine (add_le_add_left (hupper x) (penalty x : EReal)).trans_eq ?_
    rw [← EReal.coe_add]
    congr 1
    dsimp only [penalty]
    ring
  filter_upwards [hwindow] with K hK
  let U := M + C * (1 + V K)
  refine ⟨U, fun p hp x => ?_⟩
  have hpoint : tilted x + (singleProfileKernel K p x : EReal) ≤
      forwardAction K 0 p.1 p.1.property tilted p.2 :=
    le_iSup (fun z => tilted z + (singleProfileKernel K p z : EReal)) x
  have hbound : forwardAction K 0 p.1 p.1.property tilted p.2 ≤ (U : EReal) :=
    (hK p.1 p.1.property hp tilted M htilted p.2).trans
      (EReal.coe_le_coe (sub_le_self U (mul_nonneg hb'.le (sq_nonneg _))))
  have hshift := hpoint.trans hbound
  dsimp only [tilted] at hshift
  rw [add_right_comm] at hshift
  have hsubtract := EReal.sub_le_sub hshift (le_refl (penalty x : EReal))
  rwa [EReal.add_sub_cancel_right, ← EReal.coe_sub] at hsubtract

/-- On one full-measure event, each compact positive-time window admits a common upper
bound and a spatial interval outside which the objective is strictly below the anchor. -/
theorem ae_single_profile_window_bounds (μ : FieldLaw) (hμ : criterion_geometry μ)
    (h : Barrier) (hh : parabolic_barrier h) (x₀ r : ℝ) (hanchor : h x₀ = (r : EReal)) :
    ∀ᵐ K ∂(μ : Measure Field), ∀ W : Set (Ioi (0 : ℝ) × ℝ), IsCompact W → W.Nonempty →
      ∃ R U : ℝ, x₀ ∈ Icc (-R) R ∧
        ∀ p ∈ W, (∀ x : ℝ, h x + (singleProfileKernel K p x : EReal) ≤ (U : EReal)) ∧
          ∀ x ∉ Icc (-R) R,
            h x + (singleProfileKernel K p x : EReal) <
              h x₀ + (singleProfileKernel K p x₀ : EReal) := by
  obtain ⟨_, _, M, b, hb, hupper⟩ := hh
  filter_upwards [ae_single_profile_quadratic μ hμ h M b hb hupper] with K hK
  intro W hW hne
  have htime : Continuous (fun p : Ioi (0 : ℝ) × ℝ => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  obtain ⟨pmax, hpmax, hmax⟩ := hW.exists_isMaxOn hne htime.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (pmax.1 : ℝ)
  obtain ⟨U, hU⟩ := hK n
  have hq (p : Ioi (0 : ℝ) × ℝ) (hp : p ∈ W) : (p.1 : ℝ) ≤ (n : ℝ) + 1 :=
    (isMaxOn_iff.mp hmax p hp).trans (hn.le.trans (le_add_of_nonneg_right zero_le_one))
  have hcont : Continuous (fun p => r + singleProfileKernel K p x₀) :=
    continuous_const.add ((continuous_singleProfileKernel K).comp
      (continuous_id.prodMk continuous_const))
  obtain ⟨pmin, hpmin, hmin⟩ := hW.exists_isMinOn hne hcont.continuousOn
  let L := r + singleProfileKernel K pmin x₀
  let R := max |x₀| (1 + |U - L| / (b / 2))
  have hhalf : 0 < b / 2 := by positivity
  refine ⟨R, U, abs_le.mp (le_max_left _ _), fun p hp => ⟨?_, ?_⟩⟩
  · intro x
    exact (hU p (hq p hp) x).trans
      (EReal.coe_le_coe (sub_le_self U (mul_nonneg hhalf.le (sq_nonneg _))))
  · intro x hx
    have hxR : R < |x| := lt_of_not_ge (fun hxR => hx (abs_le.mp hxR))
    have hxone : 1 ≤ |x| :=
      (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hhalf.le)).trans
        ((le_max_right _ _).trans hxR.le)
    have hsq := mul_le_mul_of_nonneg_right hxone (abs_nonneg x)
    rw [one_mul, ← pow_two, sq_abs] at hsq
    have hlarge : |U - L| / (b / 2) < |x| :=
      (le_add_of_nonneg_left zero_le_one).trans_lt ((le_max_right _ _).trans_lt hxR)
    have hdecay : U - L < (b / 2) * x ^ 2 := calc
      U - L ≤ |U - L| := le_abs_self _
      _ < |x| * (b / 2) := (div_lt_iff₀ hhalf).mp hlarge
      _ ≤ _ := by rw [mul_comm |x|]; exact mul_le_mul_of_nonneg_left hsq hhalf.le
    rw [hanchor, ← EReal.coe_add]
    exact (hU p (hq p hp) x).trans_lt (EReal.coe_lt_coe_iff.mpr
      ((sub_lt_comm.mp hdecay).trans_le (isMinOn_iff.mp hmin p hp)))

end FPPFluctuations.Landscape.Single

end
