module

public import FPPFluctuations.Landscape.Main.Lattice.Join.Mixture
public import FPPFluctuations.Curvature.Profile.Defs.Basic
import FPPFluctuations.Landscape.Main.Lattice.Height.Telescoping
import FPPFluctuations.Landscape.Main.Lattice.Bpath.Rounding
import FPPFluctuations.Landscape.Main.Lattice.Flattail.Interpolation
import FPPFluctuations.Landscape.Main.Lattice.Cut.Estimate
import FPPFluctuations.Lattice.CorIncrement.Isometry
import FPPFluctuations.Lattice.CorChart.PassageTime
import CurvatureVariance.Infra.FPP.Model

/-! The finite-length mean estimate on the exact current mixture (ls:1062–1073). -/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open CurvatureVariance.Infra.FPP (translate)
open scoped ENNReal NNReal Topology

private theorem height_full_locus_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set Ω} (hs : MeasurableSet s) (hfull : ∀ᵐ w ∂P, w ∈ s) :
    (P.comap (Subtype.val : s → Ω)).map Subtype.val = P := by
  rw [map_comap_subtype_coe hs, Measure.restrict_eq_self_of_ae_mem hfull]

private theorem height_locus_preserving {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s u : Set Ω} (hs : MeasurableSet s) (hu : MeasurableSet u)
    (hs' : ∀ᵐ w ∂P, w ∈ s) (hu' : ∀ᵐ w ∂P, w ∈ u) {T : Ω → Ω}
    (hT : MeasurePreserving T P P) (h : ∀ w : s, T w.1 ∈ u) :
    MeasurePreserving (fun w : s => (⟨T w.1, h w⟩ : u))
      (P.comap Subtype.val) (P.comap Subtype.val) := by
  let f (w : s) : u := ⟨T w.1, h w⟩
  have hf : Measurable f := (hT.measurable.comp measurable_subtype_coe).subtype_mk
  refine ⟨hf, (MeasurableEmbedding.subtype_coe hu).map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe hf, height_full_locus_map hu hu']
  change (P.comap (Subtype.val : s → Ω)).map (T ∘ Subtype.val) = P
  rw [← Measure.map_map hT.measurable measurable_subtype_coe, height_full_locus_map hs hs',
    hT.map_eq]

private theorem height_preserving_integral {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {T : Ω → Ω'}
    (hT : MeasurePreserving T P Q) {f : Ω' → ℝ} (hf : Measurable f) :
    (∫ w, f (T w) ∂P) = ∫ w, f w ∂Q := by
  have h := integral_map hT.measurable.aemeasurable
    (hf.aestronglyMeasurable : AEStronglyMeasurable f (P.map T))
  rw [hT.map_eq] at h
  exact h.symm

private theorem height_profile_eval_measurable (N : ℕ+) (q : ℝ) (i : ℤ) :
    Measurable fun w : flatProfileLocus N q => flatProfilePath N q w i :=
  (ContinuousMap.measurable_eval _).comp (km4_measurable_flatProfilePath N q)

private noncomputable def heightProfileMean (P : Measure (Config 1)) (q : ℝ) (N : ℕ+) : ℝ :=
  ∫ w : flatProfileLocus N q, flatProfilePath N q w 0 ∂(P.comap Subtype.val)

private theorem height_profile_mean_bound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : ℝ), |v| ≤ 5 / 4 → ∀ (N : ℕ+),
      let q := deriv (slopeCost g.1) v
      (∀ i : ℤ, Integrable (fun w : flatProfileLocus N q => flatProfilePath N q w i)
        (P.comap Subtype.val)) ∧
      |heightProfileMean P q N - (N : ℕ) * dualSlopeCost g.1 q| ≤
        B * ((N : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨c, C, β, hc, hC, hβ, ht⟩ := km4_flat_profile_tails F P hU hP g hg
  obtain ⟨B, hB⟩ := km4_bpath_moment_of_tail hc hC hβ (p := 1) zero_lt_one
  refine ⟨B, B.2, ?_⟩
  intro v hv N
  let q := deriv (slopeCost g.1) v
  let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
  let a := (N : ℕ) * dualSlopeCost g.1 q
  let s := ((N : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  obtain ⟨hs, hfull, _⟩ := km4_flat_profile_domain F P hU hP g hg v hv N
  have hmap : Q.map Subtype.val = P := height_full_locus_map hs hfull
  have : IsProbabilityMeasure Q := ⟨by
    calc
      Q univ = (Q.map Subtype.val) univ := by rw [Measure.map_apply measurable_subtype_coe
        MeasurableSet.univ, preimage_univ]
      _ = 1 := by rw [hmap, measure_univ]⟩
  have h (i : ℤ) :
      let y := fun w : flatProfileLocus N q => flatProfilePath N q w i - a
      Integrable y Q ∧ (∫ w, |y w| ∂Q) ≤ (B : ℝ) * s := by
    let y := fun w : flatProfileLocus N q => flatProfilePath N q w i - a
    have hym : Measurable y := (height_profile_eval_measurable N q i).sub_const a
    have hlin := hB Q y s (Real.rpow_pos_of_pos (Nat.cast_pos.mpr N.2) _) hym
      (fun z hz => (ht v hv N z hz).1 i)
    simp only [Real.rpow_one] at hlin
    have hnorm : Integrable (fun w => |y w|) Q := by
      refine ⟨(continuous_abs.measurable.comp hym).aestronglyMeasurable, ?_⟩
      apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => abs_nonneg (y w))).2
      exact hlin.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
        ENNReal.coe_ne_top ENNReal.ofReal_ne_top))
    refine ⟨(integrable_norm_iff hym.aestronglyMeasurable).mp ?_, ?_⟩
    · simpa only [Real.norm_eq_abs] using hnorm
    · have he := ofReal_integral_eq_lintegral_ofReal hnorm (ae_of_all _ fun w => abs_nonneg (y w))
      rw [← he, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (show 0 ≤ (B : ℝ) from B.2)] at hlin
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg B.2 (by positivity))).mp hlin
  have hi (i : ℤ) : Integrable (fun w : flatProfileLocus N q => flatProfilePath N q w i) Q := by
    have hi' := (h i).1.add (integrable_const a)
    convert hi' using 1
    funext w
    change _ = _ - a + a
    rw [sub_add_cancel]
  refine ⟨hi, ?_⟩
  have hzero : (fun w : flatProfileLocus N q => flatProfilePath N q w (0 : ℤ)) =
      (fun w : flatProfileLocus N q => flatProfilePath N q w 0) := by simp
  have hInt := integral_sub (hi 0) (integrable_const a : Integrable (fun _ => a) Q)
  rw [hzero, integral_const, probReal_univ, one_smul] at hInt
  rw [heightProfileMean, ← hInt]
  have hh : |∫ w, flatProfilePath N q w (0 : ℤ) - a ∂Q| ≤
      ∫ w, |flatProfilePath N q w (0 : ℤ) - a| ∂Q := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := Q) (fun w => flatProfilePath N q w (0 : ℤ) - a))
  exact hh.trans (h 0).2

private theorem height_one_length
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (n : ℕ+) (g : SmoothSlopeCost) (θ : Slope) (U : LatticeUnits)
    (r N : ℕ+) (q : ℝ) (j₀ : ℤ) (K : ℝ)
    (hN : ∀ᵐ w ∂P, w ∈ flatProfileLocus N q)
    (hNi : ∀ i : ℤ, Integrable (fun w : flatProfileLocus N q => flatProfilePath N q w i)
      (P.comap Subtype.val))
    (hDi : Integrable
      (fun w : flatProfileLocus ⟨(r : ℕ) + (N : ℕ), Nat.add_pos_left r.2 _⟩ q =>
        flatProfilePath _ q w 0) (P.comap Subtype.val))
    (hS : MeasurableSet (km4OneCutLocus r N q 0))
    (hS' : ∀ᵐ w ∂P, w ∈ km4OneCutLocus r N q 0)
    (hW : MeasurableSet (km4CurrentLocus r N q (fun _ : Fin 1 => 0)))
    (hW' : ∀ᵐ w ∂P, w ∈ km4CurrentLocus r N q (fun _ : Fin 1 => 0)) :
    let D : ℕ+ := ⟨(r : ℕ) + (N : ℕ), Nat.add_pos_left r.2 _⟩
    let f := fun w : km4OneCutLocus r N q 0 => (oneCutProfile r N q 0 w.1).toReal -
      flatProfilePath D q ⟨w.1, w.2.2⟩ (0 : ℤ)
    let QS := P.comap (Subtype.val : km4OneCutLocus r N q 0 → Config 1)
    (0 ≤ᵐ[QS] f) → Integrable f QS → (∫ w, f w ∂QS) ≤ K →
    let b := U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    let V := km4CurrentVector n g θ U r N q (fun _ : Fin 1 => 0) j₀
    let μ := (P.comap Subtype.val).map V
    Integrable (fun y => y 0) μ ∧ ∃ e : ℝ, 0 ≤ e ∧ e ≤ K ∧
      (∫ y, y 0 ∂μ) = (heightProfileMean P q D - heightProfileMean P q N -
        (r : ℕ) * (slopeCost g.1 θ - q * θ) + e) / b := by
  dsimp only
  intro hfn hfi hfK
  let D : ℕ+ := ⟨(r : ℕ) + (N : ℕ), Nat.add_pos_left r.2 _⟩
  let W := km4CurrentLocus r N q (fun _ : Fin 1 => 0)
  let Q := P.comap (Subtype.val : W → Config 1)
  let b := U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  let c := (r : ℕ) * (slopeCost g.1 θ - q * θ)
  let V := km4CurrentVector n g θ U r N q (fun _ : Fin 1 => 0) j₀
  let fs (w : W) : km4OneCutLocus r N q 0 := ⟨w.1, w.2.1 0⟩
  let fd (w : W) : flatProfileLocus D q := ⟨w.1, (w.2.1 0).2⟩
  let fn (w : W) : flatProfileLocus N q := ⟨translate (vtx (r : ℕ) 0) w.1, w.2.2⟩
  let G (w : km4OneCutLocus r N q 0) :=
    (oneCutProfile r N q 0 w.1).toReal - flatProfilePath D q ⟨w.1, w.2.2⟩ (0 : ℤ)
  let A (w : flatProfileLocus D q) := flatProfilePath D q w (0 : ℤ)
  let H (w : flatProfileLocus N q) := flatProfilePath N q w (j₀ : ℝ)
  let QS := P.comap (Subtype.val : km4OneCutLocus r N q 0 → Config 1)
  let QN := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
  have hevalD := height_profile_eval_measurable D q 0
  have hevalN := height_profile_eval_measurable N q j₀
  have hpresS : MeasurePreserving fs Q QS :=
    height_locus_preserving hW hS hW' hS' (MeasurePreserving.id P) (fun w => w.2.1 0)
  have hpresD : MeasurePreserving fd Q (P.comap Subtype.val) :=
    height_locus_preserving hW (km4_measurableSet_flatProfileLocus D q) hW'
      (hS'.mono fun _ h => h.2) (MeasurePreserving.id P) (fun w => (w.2.1 0).2)
  have hpresN : MeasurePreserving fn Q QN :=
    height_locus_preserving hW (km4_measurableSet_flatProfileLocus N q) hW' hN
      (CurvatureVariance.Infra.FPP.IsIIDWeights.measurePreserving_translate hP _) (fun w => w.2.2)
  have hmap : Q.map Subtype.val = P := height_full_locus_map hW hW'
  have : IsProbabilityMeasure Q := ⟨by
    calc
      Q univ = (Q.map Subtype.val) univ := by rw [Measure.map_apply measurable_subtype_coe
        MeasurableSet.univ, preimage_univ]
      _ = 1 := by rw [hmap, measure_univ]⟩
  have hGm : Measurable G :=
    ((km4_measurable_oneCutProfile r N q 0).ereal_toReal.comp measurable_subtype_coe).sub
      (hevalD.comp (measurable_subtype_coe.subtype_mk (h := fun w => w.2.2)))
  have hgi : Integrable (G ∘ fs) Q := hpresS.integrable_comp_of_integrable hfi
  have hai : Integrable (A ∘ fd) Q :=
    hpresD.integrable_comp_of_integrable (by simpa only [A, Int.cast_zero] using hDi)
  have hhi : Integrable (H ∘ fn) Q := hpresN.integrable_comp_of_integrable (hNi j₀)
  have hV : Measurable V := km4_current_vector_measurable n g θ U r N q _ j₀
  have hm : Measurable (fun y : Fin 1 → ℝ => y 0) := measurable_pi_apply 0
  have hpoint (w : W) : V w 0 = (A (fd w) - H (fn w) - c + G (fs w)) / b := by
    dsimp [V, km4CurrentVector, A, fd, H, fn, c, G, fs, b]
    ring
  have hi : Integrable (fun w => V w 0) Q := by
    simp_rw [hpoint]
    exact (((hai.sub hhi).sub (integrable_const c)).add hgi).div_const b
  change Integrable (fun y => y 0) (Q.map V) ∧ _
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hV.aemeasurable).2 hi,
    ∫ w, G w ∂QS, integral_nonneg_of_ae hfn, hfK, ?_⟩
  have hanch : (∫ w, H w ∂QN) = heightProfileMean P q N := by
    have hstat := (km4_flatProfilePath_stationary F P hP N q hN j₀).comp
      (measurable_pi_apply (0 : ℤ))
    simpa only [Function.comp_apply, zero_add, Int.cast_zero, H, QN, heightProfileMean] using hstat.integral_eq
  rw [integral_map hV.aemeasurable hm.aestronglyMeasurable]
  simp_rw [hpoint]
  have hlin : (∫ w : W, A (fd w) - H (fn w) - c + G (fs w) ∂Q) =
      (∫ w : W, A (fd w) ∂Q) - (∫ w : W, H (fn w) ∂Q) - (∫ _ : W, c ∂Q) +
        (∫ w : W, G (fs w) ∂Q) := by
    have hc : Integrable (fun _ : W => c) Q := integrable_const c
    have hadd := integral_add ((hai.sub hhi).sub hc) hgi
    have hsub := integral_sub (hai.sub hhi) hc
    have hdiff := integral_sub hai hhi
    simp only [Pi.sub_apply, Function.comp_apply] at hadd hsub hdiff
    rw [hadd, hsub, hdiff]
  change (∫ w : W, (A (fd w) - H (fn w) - c + G (fs w)) / b ∂Q) =
    (heightProfileMean P q D - heightProfileMean P q N - c + ∫ w, G w ∂QS) / b
  rw [integral_div, hlin, height_preserving_integral hpresD hevalD,
    height_preserving_integral hpresN hevalN, height_preserving_integral hpresS hGm,
    integral_const, probReal_univ, one_smul]
  change ((∫ w, A w ∂(P.comap Subtype.val)) - (∫ w, H w ∂QN) - c + _) / b = _
  rw [hanch]
  simp only [A, Int.cast_zero, heightProfileMean]

/-- Uniform error of the current mean after subtracting the dual-cost center. -/
theorem km4_height_length_average
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) (ζ : ProbeExponent) :
    ∃ c₀ C B : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 ≤ B ∧ ∀ᶠ k : ℕ+ in atTop,
      ∀ (n : ℕ+), nearestPowerBase n = k →
      ∀ (θ : Slope) (U : LatticeUnits) (j : ℕ+) (d : ℝ),
        let L := (k : ℕ) ^ 19
        let M := respLayers ζ k
        let R := ((k : ℕ) : ℝ) ^ 20
        let b := U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
        let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
        let q := slopeTilt g θ - d * b / a
        (j : ℕ) < M →
        |q - slopeTilt g θ| ≤ c₀ * R ^ (-(1 : ℝ) / 3) →
        (∃ v : ℝ, |v| ≤ 5 / 4 ∧ q = deriv (slopeCost g.1) v) →
        let μ := km4CurrentMixture P n g θ U ζ j d (fun _ : Fin 1 => 0)
        Integrable (fun y => y 0) μ ∧
        |(∫ y, y 0 ∂μ) - ((j : ℕ) * L : ℕ) / b *
          (dualSlopeCost g.1 q - slopeCost g.1 θ + q * θ)| ≤
          (C * R ^ ((1 : ℝ) / 12) +
            2 * (j : ℕ) * (B * (((2 * M * L : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) /
              (M - (j : ℕ) : ℕ)) / b := by
  obtain ⟨B, hB, hprofile⟩ := height_profile_mean_bound F P hU hP g hg
  obtain ⟨c₀, C, hc₀, hC, hcut⟩ := km4_one_cut_bound F P hU hP g hg ζ
  refine ⟨c₀, C, B, hc₀, hC, hB, ?_⟩
  filter_upwards [hcut] with k hk
  intro n hn θ U j d
  dsimp only
  let L := (k : ℕ) ^ 19
  let M := respLayers ζ k
  let J := (j : ℕ)
  let R := ((k : ℕ) : ℝ) ^ 20
  let b := U.height * ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  let a := U.transverse * ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
  let q := slopeTilt g θ - d * b / a
  intro hj hq hv
  obtain ⟨v, hv, hvq⟩ := hv
  have hqv : q = deriv (slopeCost g.1) v := hvq
  let r := layerLength k j
  let j₀ := round ((θ : ℝ) * (r : ℕ))
  let K := C * R ^ ((1 : ℝ) / 12)
  let ψ := dualSlopeCost g.1 q
  let E := B * (((2 * M * L : ℕ) : ℝ) ^ ((1 : ℝ) / 3))
  let s := Finset.Ico (M - 1) (2 * M - J - 1)
  let w (m : ℕ) : ℕ+ := layerLength k m.succPNat
  let μ (m : ℕ) : Measure (Fin 1 → ℝ) := (P.comap Subtype.val).map
    (km4CurrentVector n g θ U r (w m) q (fun _ : Fin 1 => 0) j₀)
  let f (z : ℕ) : ℝ := heightProfileMean P q ⟨max z 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
  have hb : 0 < b := mul_pos U.height_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.2) _)
  have hj' : J < M := hj
  have hJ : 0 < J := j.2
  have hL : 0 < L := pow_pos k.2 _
  have hs : s.card = M - J := by
    rw [show s = Finset.Ico (M - 1) (2 * M - J - 1) from rfl, Nat.card_Ico]
    omega
  have hden : 0 < ((M - J : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf (D : ℕ+) : f D = heightProfileMean P q D := by
    have hh : max (D : ℕ) 1 = D := max_eq_left (show 1 ≤ (D : ℕ) from D.2)
    exact congrArg (heightProfileMean P q) (Subtype.ext hh)
  have hprofile' (D : ℕ+) :
      (∀ i : ℤ, Integrable (fun w : flatProfileLocus D q => flatProfilePath D q w i)
        (P.comap Subtype.val)) ∧
      |heightProfileMean P q D - (D : ℕ) * ψ| ≤ B * ((D : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
    dsimp only [ψ]
    rw [hqv]
    exact hprofile v hv D
  have hm (m : ℕ) (hm : m ∈ s) :
      Integrable (fun y => y 0) (μ m) ∧ ∃ e : ℝ, 0 ≤ e ∧ e ≤ K ∧
        (∫ y, y 0 ∂μ m) = (f (((m + 1) + J) * L) - f ((m + 1) * L) -
          (J * L : ℕ) * (slopeCost g.1 θ - q * θ) + e) / b := by
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ico.mp hm
    have hmj : admissibleLayers ζ k (m.succPNat + j) := by
      change M ≤ m + 1 + J ∧ m + 1 + J < 2 * M
      omega
    obtain ⟨hS, hS', hnn, hi, hK⟩ := hk θ m.succPNat j hmj q hq 0
    have hw := km4_current_locus F P hU hP g hg v hv r (w m) (fun _ : Fin 1 => 0)
    have hN := km4_flat_profile_domain F P hU hP g hg v hv (w m)
    dsimp only at hw hN
    rw [← hqv] at hw hN
    let D : ℕ+ := ⟨(r : ℕ) + (w m : ℕ), Nat.add_pos_left r.2 _⟩
    have hDi := (hprofile' D).1 0
    simp only [Int.cast_zero] at hDi
    obtain ⟨hi', e, he₁, he₂, he⟩ :=
      height_one_length F P hP n g θ U r (w m) q j₀ K hN.2.1
        (hprofile' (w m)).1 hDi hS hS' hw.1 hw.2 hnn hi hK
    refine ⟨hi', e, he₁, he₂, ?_⟩
    change (∫ y, y 0 ∂μ m) =
      (heightProfileMean P q D - heightProfileMean P q (w m) -
        (r : ℕ) * (slopeCost g.1 θ - q * θ) + e) / b at he
    rw [← hf D, ← hf (w m)] at he
    have hD : (D : ℕ) = ((m + 1) + J) * L := by
      change J * L + (m + 1) * L = _
      rw [add_comm (J * L), ← Nat.add_mul]
    have hr : (r : ℕ) = J * L := rfl
    have hw' : (w m : ℕ) = (m + 1) * L := rfl
    simpa only [hD, hr, hw'] using he
  classical
  have hi (m : ℕ) (hm' : m ∈ s) := (hm m hm').1
  let Δ (m : ℕ) := f (((m + 1) + J) * L) - f ((m + 1) * L)
  let c := (J * L : ℕ) * (slopeCost g.1 θ - q * θ)
  let err (m : ℕ) := b * (∫ y, y 0 ∂μ m) - Δ m + c
  have herr (m : ℕ) (hm' : m ∈ s) : 0 ≤ err m ∧ err m ≤ K := by
    obtain ⟨e, he₁, he₂, he⟩ := (hm m hm').2
    have heq : err m = e := by
      dsimp only [err, Δ, c]
      rw [he, mul_div_cancel₀ _ hb.ne']
      ring
    exact heq ▸ ⟨he₁, he₂⟩
  let η := (∑ m ∈ s, err m) / ((M - J : ℕ) : ℝ)
  have hη : 0 ≤ η ∧ η ≤ K := by
    refine ⟨div_nonneg (Finset.sum_nonneg fun m hm' => (herr m hm').1) hden.le,
      (div_le_iff₀ hden).2 ?_⟩
    calc
      _ ≤ ∑ _m ∈ s, K := Finset.sum_le_sum fun m hm' => (herr m hm').2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hs, mul_comm]
  have hΔ : (∑ m ∈ s, Δ m) = ∑ m ∈ Finset.Ico M (2 * M - J),
      (f ((m + J) * L) - f (m * L)) := by
    dsimp only [s, Δ]
    rw [Finset.sum_Ico_add' (fun m => f ((m + J) * L) - f (m * L))
      (M - 1) (2 * M - J - 1) 1]
    rw [show M - 1 + 1 = M by omega, show 2 * M - J - 1 + 1 = 2 * M - J by omega]
  have hflat (i : ℕ) (hi' : i ∈ Finset.Ico M (2 * M)) :
      |f (i * L) - (i * L : ℕ) * ψ| ≤ E := by
    obtain ⟨hil, hiu⟩ := Finset.mem_Ico.mp hi'
    have hip : 0 < i := by omega
    let D : ℕ+ := ⟨i * L, Nat.mul_pos hip hL⟩
    change |f D - (D : ℕ) * ψ| ≤ E
    rw [hf]
    refine (hprofile' D).2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Nat.cast_nonneg _) (by exact_mod_cast Nat.mul_le_mul_right L hiu.le) (by norm_num)) hB)
  have htel := km4_mean_telescoping M J L hJ hj' f ψ E (by positivity) hflat
  rw [← hΔ] at htel
  let A := (∑ m ∈ s, Δ m) / ((M - J : ℕ) : ℝ)
  let mix := km4CurrentMixture P n g θ U ζ j d (fun _ : Fin 1 => 0)
  have hmix : mix = ((s.card : ℝ≥0∞)⁻¹) • (∑ m ∈ s, μ m) := by
    unfold mix km4CurrentMixture
    dsimp only
    rw [hn]
    have hzero : (fun _ : Fin 1 => round (a * 0)) = (fun _ => (0 : ℤ)) := by
      funext i
      exact (by rw [mul_zero, round_zero] : round (a * 0) = (0 : ℤ))
    change (_ • ∑ m ∈ s, (P.comap Subtype.val).map
      (km4CurrentVector n g θ U r (w m) q (fun _ : Fin 1 => round (a * 0)) j₀)) = _
    rw [hzero]
  have hid : (∫ y, y 0 ∂mix) = (A - c + η) / b := by
    rw [hmix, integral_smul_measure, integral_finsetSum_measure hi, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hs, smul_eq_mul]
    have hterm (m : ℕ) : (∫ y, y 0 ∂μ m) = (Δ m - c + err m) / b := by
      dsimp only [err]
      rw [show Δ m - c + (b * (∫ y, y 0 ∂μ m) - Δ m + c) =
        (∫ y, y 0 ∂μ m) * b by ring, mul_div_cancel_right₀ _ hb.ne']
    simp only [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, hs, A, η]
    field_simp
  change Integrable (fun y => y 0) mix ∧ _
  have hcard : s.card ≠ 0 := by rw [hs]; omega
  refine ⟨by
    rw [hmix]
    exact (integrable_finsetSum_measure.2 hi).smul_measure
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast hcard)), ?_⟩
  rw [hid]
  change |(A - c + η) / b - ((J * L : ℕ) : ℝ) / b *
    (ψ - slopeCost g.1 θ + q * θ)| ≤ (K + 2 * J * E / (M - J : ℕ)) / b
  rw [show (A - c + η) / b - ((J * L : ℕ) : ℝ) / b *
    (ψ - slopeCost g.1 θ + q * θ) = (A - (J * L : ℕ) * ψ + η) / b by
      dsimp only [c]
      ring,
    abs_div, abs_of_pos hb]
  apply div_le_div_of_nonneg_right _ hb.le
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hη.1]; linarith only [htel, hη.2])

end FPPFluctuations.Landscape.Lattice
