module

public import FPPFluctuations.Landscape.Main.Single.Class.Defs
public import FPPFluctuations.Frozen.Landscape.Defs.CriterionGeometry
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedgeProfile
import FPPFluctuations.Landscape.Main.Single.Output.Output

/-! Common spatial Hölder classes for a finite wedge on a positive-time window (ls:244–248). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

open KPZDirectedLandscape

private theorem abs_finiteSup_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {u : ι → ℝ} {a : ℝ} (hu : ∀ i ∈ s, |u i| ≤ a) : |s.sup' hs u| ≤ a := by
  refine abs_le.mpr ⟨?_, Finset.sup'_le hs u fun i hi => (abs_le.mp (hu i hi)).2⟩
  obtain ⟨i, hi⟩ := hs
  exact ((abs_le.mp (hu i hi)).1).trans (Finset.le_sup' u hi)

private theorem abs_sub_finiteSup_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {u v : ι → ℝ} {a : ℝ} (h : ∀ i ∈ s, |u i - v i| ≤ a) :
    |s.sup' hs u - s.sup' hs v| ≤ a := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hv : s.sup' hs v ≤ s.sup' hs u + a := by
      apply Finset.sup'_le hs v
      intro i hi
      have hi' := (abs_le.mp (h i hi)).1
      have hu := Finset.le_sup' u hi
      linarith only [hi', hu]
    linarith only [hv]
  · have hu : s.sup' hs u ≤ s.sup' hs v + a := by
      apply Finset.sup'_le hs u
      intro i hi
      have hi' := (abs_le.mp (h i hi)).2
      have hv := Finset.le_sup' v hi
      linarith only [hi', hv]
    linarith only [hu]

private theorem wedge_class_holderNorm (f : FiniteWedge) (K : Field) (t : ℝ) (ht : 0 < t)
    (γ : ℝ) (k : ℤ) {R H : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hrow : ∀ i : f.sites, holderNorm γ k (fieldAt K 0 t ht i) ≤ ENNReal.ofReal R)
    (hheight : ∀ i : f.sites, |f.height i| ≤ H) :
    holderNorm γ k (evolveWedgeProfile f 0 t ht K) ≤ ENNReal.ofReal (H + 2 * R) := by
  apply (single_holderNorm_le_iff γ k _ _ (by positivity)).mpr
  intro z x y
  let I := Icc (k : ℝ) (k + 1)
  let u (z : I) (i : f.sites) := f.height i + fieldAt K 0 t ht i z
  let hs := Finset.attach_nonempty_iff.mpr f.nonempty
  have hpoint (i : f.sites) := (single_holderNorm_le_iff γ k _ R hR).mp (hrow i)
  have hz : |evolveWedgeProfile f 0 t ht K z| ≤ H + R := by
    change |f.sites.attach.sup' hs (u z)| ≤ H + R
    apply abs_finiteSup_le hs
    intro i _
    have hi : |fieldAt K 0 t ht i z| ≤ R := by
      simpa only [sub_self, abs_zero, zero_div, add_zero] using hpoint i z z z
    exact (abs_add_le _ _).trans (add_le_add (hheight i) hi)
  have hxy : |evolveWedgeProfile f 0 t ht K x - evolveWedgeProfile f 0 t ht K y| /
      |(x : ℝ) - y| ^ γ ≤ R := by
    by_cases h : x = y
    · subst y
      simpa only [sub_self, abs_zero, zero_div] using hR
    · have hpos : 0 < |(x : ℝ) - y| ^ γ :=
        Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr h))) _
      apply (div_le_iff₀ hpos).mpr
      change |f.sites.attach.sup' hs (u x) - f.sites.attach.sup' hs (u y)| ≤ _
      apply abs_sub_finiteSup_le hs
      intro i _
      have hi := (le_add_of_nonneg_left (abs_nonneg (fieldAt K 0 t ht i z))).trans
        (hpoint i z x y)
      dsimp only [u]
      rw [add_sub_add_left_eq_sub]
      exact (div_le_iff₀ hpos).mp hi
  linarith only [hz, hxy]

/-- A common class for the entire positive-time compact window of the root evolution. -/
theorem ae_evolveWedgeProfile_mem_holderClass (μ : FieldLaw) (hμ : criterion_geometry μ) :
    ∃ γ m : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ (f : FiniteWedge) (δ T : ℝ), 0 < δ → δ < T →
      ∀ᵐ K ∂(μ : Measure Field), ∃ A : Set.Ici (1 : ℝ),
        ∀ (t : ℝ) (ht : 0 < t), δ ≤ t → t ≤ T → evolveWedgeProfile f 0 t ht K ∈ holderClass A γ m := by
  classical
  obtain ⟨γ, m, hγ, hγ₁, hregular⟩ := hμ.2
  refine ⟨γ, max m 0, hγ, hγ₁, ?_⟩
  intro f δ T hδ hδT
  obtain ⟨M, b, hb, hbarrier⟩ := (wedgeBarrier_parabolic f).2.2
  obtain ⟨b', C, hb', _, V, _, _, _, henvelope⟩ :=
    exists_single_output_envelope μ hμ b T hb (hδ.trans hδT)
  have hrows : ∀ᵐ K ∂(μ : Measure Field), ∀ i : f.sites, ∃ a : ℝ, 0 ≤ a ∧
      ∀ (t : ℝ) (ht : 0 < t), δ ≤ t → t ≤ T → ∀ k : ℤ,
        holderNorm γ k (fieldAt K 0 t ht i) ≤ ENNReal.ofReal (a * (1 + |(k : ℝ)|) ^ m) :=
    ae_all_iff.mpr fun i => hregular i δ T hδ hδT
  filter_upwards [hrows, henvelope] with K hK henv
  choose a ha hrow using hK
  let hs := Finset.attach_nonempty_iff.mpr f.nonempty
  let R := f.sites.attach.sup' hs a
  let H := f.sites.attach.sup' hs (fun i => |f.height i|)
  have hR (i : f.sites) : a i ≤ R := Finset.le_sup' a (Finset.mem_attach _ i)
  have hH (i : f.sites) : |f.height i| ≤ H :=
    Finset.le_sup' (fun j => |f.height j|) (Finset.mem_attach _ i)
  obtain ⟨i, _⟩ := hs
  have hR₀ : 0 ≤ R := (ha i).trans (hR i)
  have hH₀ : 0 ≤ H := (abs_nonneg _).trans (hH i)
  let intercept := M + C * (1 + V K)
  let A := max 1 (max intercept (max (1 / b') (H + 2 * R)))
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hintercept : intercept ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hcurv : 1 / b' ≤ A :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hnormA : H + 2 * R ≤ A :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hrecip : 1 / A ≤ b' := by
    apply (div_le_iff₀ hApos).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hb').mp hcurv
  refine ⟨⟨A, hA⟩, ?_⟩
  intro t ht hδt htT
  constructor
  · intro y
    have hy := henv t ht htT (wedgeBarrier f) M hbarrier y
    rw [forwardAction_wedgeBarrier, EReal.coe_le_coe_iff] at hy
    change evolveWedge K f 0 t ht y ≤ A - y ^ 2 / A
    have hquad : y ^ 2 / A ≤ b' * y ^ 2 := by
      rw [← mul_one_div, mul_comm b']
      exact mul_le_mul_of_nonneg_left hrecip (sq_nonneg _)
    exact hy.trans (sub_le_sub hintercept hquad)
  · intro k
    let W := (1 + |(k : ℝ)|) ^ max m 0
    have hbase : 1 ≤ 1 + |(k : ℝ)| := le_add_of_nonneg_right (abs_nonneg _)
    have hW : 1 ≤ W := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hbase (le_max_right m 0)
    have hW₀ : 0 ≤ W := zero_le_one.trans hW
    have hrows' (i : f.sites) :
        holderNorm γ k (fieldAt K 0 t ht i) ≤ ENNReal.ofReal (R * W) := by
      refine (hrow i t ht hδt htT k).trans (ENNReal.ofReal_le_ofReal ?_)
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hbase (le_max_left m 0)) (ha i)).trans
        (mul_le_mul_of_nonneg_right (hR i) hW₀)
    refine (wedge_class_holderNorm f K t ht γ k (mul_nonneg hR₀ hW₀) hH₀ hrows' hH).trans
      (ENNReal.ofReal_le_ofReal ?_)
    change H + 2 * (R * W) ≤ A * W
    calc
      H + 2 * (R * W) ≤ H * W + 2 * (R * W) :=
        add_le_add (le_mul_of_one_le_right hH₀ hW) le_rfl
      _ = (H + 2 * R) * W := by ring
      _ ≤ A * W := mul_le_mul_of_nonneg_right hnormA hW₀

end FPPFluctuations.Landscape.Single
