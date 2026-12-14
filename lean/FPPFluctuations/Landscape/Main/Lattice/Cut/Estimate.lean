module

public import FPPFluctuations.Landscape.Main.Lattice.Cut.Finiteness
public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeTilt
import FPPFluctuations.Landscape.Main.Lattice.Cut.Comparison
import FPPFluctuations.Landscape.Main.Lattice.Chart.Scales
import FPPFluctuations.Landscape.Main.Lattice.Taylor.Remainder
import FPPFluctuations.Curvature.Brownian.Join.Finw08
import FPPFluctuations.Curvature.Brownian.Join.Tail
import CurvatureVariance.Infra.FPP.Model

/-! The expected cost of imposing one cut at any deterministic start (ls:835 and ls:1025–1033). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP (translate)
open scoped ENNReal NNReal Topology

private theorem cut_gap_at_origin
    (P : Measure (Config 1)) (L M : ℕ) (q : ℝ) (Y : ℤ) (hY : 0 ≤ Y) (A : ℝ)
    (G : Config 1 → ℤ → ℝ)
    (hG : G = fun w y => |(layeredProfile L M q w y).toReal -
      (corLinearExit 0 ((M * L : ℕ) : ℤ) q y w).toReal|)
    (hMeas : Measurable (G · 0))
    (hInt : Integrable (fun w => ⨆ y : Finset.Icc (-Y) Y, G w y) P)
    (hMean : (∫ w, (⨆ y : Finset.Icc (-Y) Y, G w y) ∂P) ≤ A) :
    Integrable (G · 0) P ∧ (∫ w, G w 0 ∂P) ≤ A := by
  let z : Finset.Icc (-Y) Y := ⟨0, Finset.mem_Icc.mpr ⟨by omega, hY⟩⟩
  have hle (w : Config 1) : G w 0 ≤ ⨆ y : Finset.Icc (-Y) Y, G w y :=
    le_ciSup (Set.finite_range (fun y : Finset.Icc (-Y) Y => G w y)).bddAbove z
  have hi : Integrable (G · 0) P := hInt.mono' hMeas.aestronglyMeasurable <|
    Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs, hG, abs_abs] using hle w
  exact ⟨hi, (integral_mono hi hInt hle).trans hMean⟩

private theorem cut_gap_at_height
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {L M : ℕ} (hL : 1 ≤ L) (q : ℝ) (i : ℤ) (A : ℝ)
    (G : Config 1 → ℤ → ℝ)
    (hG : G = fun w y => |(layeredProfile L M q w y).toReal -
      (corLinearExit 0 ((M * L : ℕ) : ℤ) q y w).toReal|)
    (h : Integrable (G · 0) P ∧ (∫ w, G w 0 ∂P) ≤ A) :
    Integrable (G · i) P ∧ (∫ w, G w i ∂P) ≤ A := by
  have hT := CurvatureVariance.Infra.FPP.IsIIDWeights.measurePreserving_translate hP (vtx 0 i)
  have heq : (G · i) = (G · 0) ∘ translate (vtx 0 i) := by
    funext w
    rw [hG]
    exact join_profileGap_translate hL q i w
  rw [heq]
  refine ⟨?_, ?_⟩
  · have hi : Integrable (G · 0) (P.map (translate (vtx 0 i))) := hT.map_eq.symm ▸ h.1
    exact hi.comp_measurable hT.measurable
  · have hmap : AEStronglyMeasurable (G · 0) (P.map (translate (vtx 0 i))) :=
      hT.map_eq.symm ▸ h.1.aestronglyMeasurable
    have he := integral_map hT.measurable.aemeasurable hmap
    rw [hT.map_eq] at he
    exact he.ge.trans h.2

private theorem cut_real_sandwich (k m j : ℕ+) (q : ℝ) (i : ℤ)
    (w : km4OneCutLocus (layerLength k j) (layerLength k m) q i) :
    let L := (k : ℕ) ^ 19
    let M := (m : ℕ) + (j : ℕ)
    let r := layerLength k j
    let N := layerLength k m
    let D : ℕ+ := ⟨(r : ℕ) + (N : ℕ), Nat.add_pos_left r.2 _⟩
    let f := (oneCutProfile r N q i w.1).toReal - flatProfilePath D q ⟨w.1, w.2.2⟩ i
    0 ≤ f ∧ f ≤ |(layeredProfile L M q w.1 i).toReal -
      (corLinearExit 0 ((M * L : ℕ) : ℤ) q i w.1).toReal| := by
  dsimp only
  let r := layerLength k j
  let N := layerLength k m
  let D : ℕ+ := ⟨(r : ℕ) + (N : ℕ), Nat.add_pos_left r.2 _⟩
  let L := (k : ℕ) ^ 19
  let M := (m : ℕ) + (j : ℕ)
  have hD : ((D : ℕ) : ℤ) = ((M * L : ℕ) : ℤ) := by
    congr 1
    change (j : ℕ) * L + (m : ℕ) * L = ((m : ℕ) + (j : ℕ)) * L
    rw [add_mul, add_comm]
  have hnode : flatProfilePath D q ⟨w.1, w.2.2⟩ i =
      (corLinearExit 0 ((D : ℕ) : ℤ) q i w.1).toReal := by
    change linInterp (fun a => tiltedStripProfile D q a ⟨w.1, w.2.2 a⟩) i = _
    rw [linInterp_intCast, ← km4_tiltedStripProfile_eq_corLinearExit D q i ⟨w.1, w.2.2 i⟩,
      EReal.toReal_coe]
  have hordinary := km4_tiltedStripProfile_eq_corLinearExit D q i ⟨w.1, w.2.2 i⟩
  have hlow := km4_corLinearExit_le_oneCutProfile r N q i w.1
  obtain ⟨a, ha⟩ := w.2.1
  have hlo := EReal.toReal_le_toReal hlow (hordinary ▸ EReal.coe_ne_bot _)
    (ha.symm ▸ EReal.coe_ne_top a)
  have hhigh := km4_oneCutProfile_le_layeredProfile (L := L) (pow_pos k.2 _) m j q i w.1
  have htop := layeredProfile_lt_top (L := L) (m := M) (pow_pos k.2 _) (by have := m.pos; dsimp [M]; omega) q w.1 i
  have hbot : (layeredProfile L M q w.1 i) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (ha.symm ▸ EReal.coe_ne_bot a) hhigh
  have hhi : a ≤ (layeredProfile L M q w.1 i).toReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_toReal htop.ne hbot]
    exact ha ▸ hhigh
  have hhi' : (oneCutProfile r N q i w.1).toReal ≤ (layeredProfile L M q w.1 i).toReal := by
    rw [ha, EReal.toReal_coe]
    exact hhi
  change 0 ≤ (oneCutProfile r N q i w.1).toReal - flatProfilePath D q ⟨w.1, w.2.2⟩ i ∧ _
  rw [hnode]
  refine ⟨sub_nonneg.mpr hlo, ?_⟩
  rw [hD]
  exact (sub_le_sub_right hhi' _).trans (le_abs_self _)

/-- Inserting a single cut increases the mean flat cost by at most the layered excess. -/
theorem km4_one_cut_bound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) (ζ : ProbeExponent) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ᶠ k : ℕ+ in atTop,
      ∀ (θ : Slope) (m j : ℕ+), admissibleLayers ζ k (m + j) →
        ∀ q : ℝ, |q - slopeTilt g θ| ≤ c₀ * (((k : ℕ) : ℝ) ^ 20) ^ (-(1 : ℝ) / 3) →
        ∀ i : ℤ,
          let r := layerLength k j
          let N := layerLength k m
          let S := km4OneCutLocus r N q i
          let Q := P.comap (Subtype.val : S → Config 1)
          let f := fun w : S => (oneCutProfile r N q i w.1).toReal -
            flatProfilePath ⟨(r : ℕ) + (N : ℕ), Nat.add_pos_left r.2 _⟩ q ⟨w.1, w.2.2⟩ i
          MeasurableSet S ∧ (∀ᵐ w ∂P, w ∈ S) ∧
          (∀ᵐ w ∂Q, 0 ≤ f w) ∧ Integrable f Q ∧
          (∫ w, f w ∂Q) ≤ C * (((k : ℕ) : ℝ) ^ 20) ^ ((1 : ℝ) / 12) := by
  obtain ⟨C, hC, k₀, hnative⟩ := layeredProfile_sub_linearExit_of_useful F _hU P _hP
    g.1 _hg ζ ζ.2.1 ζ.2.2 1 1 zero_lt_one le_rfl
  obtain ⟨cR, CR, hcR, hCR, hchart⟩ := (km4_chart_bounds F P _hU _hP g.1 _hg).2 1 zero_le_one
  obtain ⟨h, hh, hinverse⟩ := (km4_dual_taylor F P _hU _hP g _hg).1
  let c₀ := min (h / 2) CR⁻¹
  refine ⟨c₀, C, lt_min (half_pos hh) (inv_pos.mpr hCR), hC, ?_⟩
  filter_upwards [eventually_ge_atTop (⟨k₀ + 1, Nat.succ_pos k₀⟩ : ℕ+)] with k hk
  intro θ m j hmj q hq i
  let n : ℝ := ((k : ℕ) : ℝ) ^ 20
  let L := (k : ℕ) ^ 19
  let M := (m : ℕ) + (j : ℕ)
  have hL : 1 ≤ L := pow_pos k.2 _
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast k.pos)
  have hθ : |(θ : ℝ)| ≤ 1 := abs_le.mpr θ.2
  obtain ⟨hRlow, hRhigh, _, _⟩ := (hchart θ hθ).2.2 n hn
  let R := scaleR g.1 n θ
  have hR : 0 < R := (mul_pos hcR (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _)).trans_le hRlow
  have hsmall : n ^ (-(1 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hclose : |q - slopeTilt g θ| < h := by
    calc
      _ ≤ c₀ * n ^ (-(1 : ℝ) / 3) := hq
      _ ≤ (h / 2) * 1 := mul_le_mul (min_le_left _ _) hsmall
        (Real.rpow_nonneg (zero_le_one.trans hn) _) (half_pos hh).le
      _ < h := by rw [mul_one]; exact half_lt_self hh
  obtain ⟨v, hv, _⟩ := hinverse θ q hclose
  have hvabs : |(v : ℝ)| ≤ 5 / 4 := abs_le.mpr ⟨by simpa only [neg_div] using v.2.1.le, v.2.2.le⟩
  let x := (q - slopeTilt g θ) * R
  have hx : |x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hR]
    have hq' : |q - slopeTilt g θ| ≤ CR⁻¹ * n ^ (-(1 : ℝ) / 3) :=
      hq.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (zero_le_one.trans hn) _))
    calc
      _ ≤ (CR⁻¹ * n ^ (-(1 : ℝ) / 3)) * (CR * n ^ ((1 : ℝ) / 3)) :=
        mul_le_mul hq' hRhigh hR.le (mul_nonneg (inv_nonneg.mpr hCR.le)
          (Real.rpow_nonneg (zero_le_one.trans hn) _))
      _ = 1 := by
        rw [mul_mul_mul_comm, inv_mul_cancel₀ hCR.ne', one_mul, ← Real.rpow_add (zero_lt_one.trans_le hn)]
        norm_num
  have htilt : respTilt g.1 k θ x = q := by
    change slopeTilt g θ + (q - slopeTilt g θ) * R / R = q
    rw [mul_div_cancel_right₀ _ hR.ne']
    ring
  have hk₀ : k₀ ≤ (k : ℕ) := by
    have hk' : k₀ + 1 ≤ (k : ℕ) := hk
    omega
  have hmj' : respLayers ζ k ≤ M ∧ M < 2 * respLayers ζ k := hmj
  have hest := hnative k hk₀ θ hθ M hmj'.1 hmj'.2 x hx
  dsimp only at hest
  simp only [htilt, Real.rpow_one] at hest
  let G (w : Config 1) (y : ℤ) :=
    |(layeredProfile L M q w y).toReal - (corLinearExit 0 ((M * L : ℕ) : ℤ) q y w).toReal|
  have hm : 1 ≤ M * L := Nat.mul_pos (Nat.add_pos_left m.2 _) hL
  have hG := cut_gap_at_height F P _hP hL q i (C * n ^ ((1 : ℝ) / 12)) G rfl
    (cut_gap_at_origin P L M q _ (Int.floor_nonneg.mpr (Real.rpow_nonneg (zero_le_one.trans hn) 1))
      _ G rfl (join_measurable_profileGap hm g.1 θ q 0) hest.1 hest.2)
  let r := layerLength k j
  let N := layerLength k m
  let S := km4OneCutLocus r N q i
  let Q := P.comap (Subtype.val : S → Config 1)
  let D : ℕ+ := ⟨(r : ℕ) + (N : ℕ), Nat.add_pos_left r.2 _⟩
  let f (w : S) := (oneCutProfile r N q i w.1).toReal - flatProfilePath D q ⟨w.1, w.2.2⟩ i
  obtain ⟨hS, hfull⟩ : MeasurableSet S ∧ (∀ᵐ w ∂P, w ∈ S) := by
    dsimp only [S]
    rw [← hv]
    exact km4_one_cut_profile_real F P _hU _hP g _hg v hvabs r N i
  have hmap : Q.map Subtype.val = P := by
    rw [map_comap_subtype_coe hS, Measure.restrict_eq_self_of_ae_mem hfull]
  have hdom : Integrable (fun w : S => G w.1 i) Q := by
    have hGi : Integrable (G · i) (Q.map Subtype.val) := hmap.symm ▸ hG.1
    exact hGi.comp_measurable measurable_subtype_coe
  have hf : Measurable f := by
    apply Measurable.sub
    · exact (km4_measurable_oneCutProfile r N q i).ereal_toReal.comp measurable_subtype_coe
    · exact ((continuous_eval_const (i : ℝ)).measurable.comp
        (km4_measurable_flatProfilePath D q)).comp
          (Measurable.subtype_mk measurable_subtype_coe (h := fun w : S => w.2.2))
  have hsand (w : S) : 0 ≤ f w ∧ f w ≤ G w.1 i := cut_real_sandwich k m j q i w
  have hi : Integrable f Q := hdom.mono' hf.aestronglyMeasurable <|
    Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hsand w).1]
      exact (hsand w).2
  refine ⟨hS, hfull, Eventually.of_forall (fun w => (hsand w).1), hi, ?_⟩
  calc
    _ ≤ ∫ w : S, G w.1 i ∂Q := integral_mono hi hdom fun w => (hsand w).2
    _ = ∫ w, G w i ∂P := by
      have hGa : AEStronglyMeasurable (G · i) (Q.map Subtype.val) := hmap.symm ▸ hG.1.aestronglyMeasurable
      rw [← integral_map measurable_subtype_coe.aemeasurable hGa, hmap]
    _ ≤ _ := hG.2

end FPPFluctuations.Landscape.Lattice
