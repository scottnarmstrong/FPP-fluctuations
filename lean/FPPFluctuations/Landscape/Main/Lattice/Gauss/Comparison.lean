module

public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid
public import FPPFluctuations.Landscape.Main.Lattice.Profile.Paths
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeTilt
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import KPZDirectedLandscape.Brownian.Glue.Law
import FPPFluctuations.Landscape.Main.Lattice.Positivity.Comparison
import FPPFluctuations.Landscape.Main.Lattice.Profile.Domain
import FPPFluctuations.Landscape.Main.Lattice.Taylor.Remainder
import FPPFluctuations.Landscape.Main.Lattice.Chart.Scales
import FPPFluctuations.Landscape.Main.Lattice.Gauss.Increments
import FPPFluctuations.Landscape.Main.Lattice.Gauss.Windows

/-! The quantitative price-test comparison for the ordinary strip profile, with one
variance family across all lengths, tilts and price lists (ls:827–833). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape

private theorem gauss_transport_price {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S T : Set Ω} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hfullS : ∀ᵐ w ∂P, w ∈ S) (hfullT : ∀ᵐ w ∂P, w ∈ T)
    (A : Ω → ℝ) (B : T → ℝ) (hB : ∀ w : T, B w = A w.1)
    (hA : Integrable (fun w : S => A w.1) (P.comap Subtype.val)) :
    Integrable B (P.comap Subtype.val) ∧
      (∫ w : T, B w ∂P.comap Subtype.val) = ∫ w : S, A w.1 ∂P.comap Subtype.val := by
  have heq : B = fun w : T => A w.1 := funext hB
  have hrS := Measure.restrict_eq_self_of_ae_mem hfullS
  have hrT := Measure.restrict_eq_self_of_ae_mem hfullT
  have hAS := (integrableOn_iff_comap_subtypeVal hS).mpr hA
  rw [IntegrableOn, hrS] at hAS
  have hAT : IntegrableOn A T P := by
    rwa [IntegrableOn, hrT]
  rw [heq]
  refine ⟨(integrableOn_iff_comap_subtypeVal hT).mp hAT, ?_⟩
  rw [integral_subtype_comap hS A, integral_subtype_comap hT A, hrS, hrT]

/-- The Brownian comparison in ls:828–833, on the full-measure attained profile locus. -/
theorem km4_strip_brownian_comparison
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) :
    ∃ (ζ : ProbeExponent) (σk : ℕ+ → Slope → ℝ) (c₀ : ℝ),
      (0 < c₀ ∧ ∃ c C a₀ β : ℝ, 0 < c ∧ 0 < C ∧ 0 < a₀ ∧ 0 < β ∧
    (∀ᶠ k in atTop, ∀ θ : Slope, c ≤ σk k θ ∧ σk k θ ≤ C) ∧
    ∀ (j : ℕ+) (R : ℝ), 0 < R → ∃ D : ℝ, 0 < D ∧
      ∀ᶠ k in atTop, ∀ (θ : Slope) (m : ℕ+), admissibleLayers ζ k m →
        ∀ (q : ℝ), let n : ℝ := ((k : ℕ) : ℝ) ^ 20
          |q - slopeTilt g θ| ≤ c₀ * n ^ (-(1 : ℝ) / 3) →
          ∀ (y : Fin (j : ℕ) → ℤ),
            (∀ i, |(y i : ℝ)| ≤ R * n ^ ((2 : ℝ) / 3)) →
            (∀ i i', i < i' → n ^ ((2 : ℝ) / 3 - a₀) ≤ (y i' : ℝ) - y i) →
            ∀ u : Fin (j : ℕ) → ℝ,
              let N := layerLength k m
              let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
              let f := flatProfilePath N q
              let A := fun w => ⨅ i, u i + f w (y i) - f w 0
              MeasurableSet (flatProfileLocus N q) ∧ (∀ᵐ w ∂P, w ∈ flatProfileLocus N q) ∧
              Integrable A Q ∧
              |(∫ w, A w ∂Q) -
                ∫ B : C(ℝ, ℝ), ⨅ i, u i + σk k θ * B (y i)
                  ∂(Brownian.brownianLaw 1 0 : Measure C(ℝ, ℝ))| ≤
                D * n ^ ((1 : ℝ) / 3 - β)) := by
  classical
  obtain ⟨ζ, a, c, C, ha, _, hc, hC, hnative⟩ :=
    km4_positive_grid_comparison F P _hU _hP g _hg
  obtain ⟨k₀, hnative⟩ := eventually_atTop.mp hnative
  choose κ hκlo hκhi hκtest using hnative
  let σk (k : ℕ+) (θ : Slope) :=
    Real.sqrt (2 * κ (max k₀ k) (le_max_left _ _) θ)
  have hσ (k : ℕ+) (hk : k₀ ≤ k) (θ : Slope) : σk k θ = Real.sqrt (2 * κ k hk θ) := by
    dsimp only [σk]
    congr 2
    have heq : (⟨max k₀ k, le_max_left _ _⟩ : {l : ℕ+ // k₀ ≤ l}) = ⟨k, hk⟩ :=
      Subtype.ext (max_eq_right hk)
    exact congrArg (fun l : {l : ℕ+ // k₀ ≤ l} => κ l.1 l.2 θ) heq
  obtain ⟨b, B, hb, hB, hchart⟩ :=
    (km4_chart_bounds F P _hU _hP g.1 _hg).2 1 zero_le_one
  obtain ⟨h, hh, hinverse⟩ := (km4_dual_taylor F P _hU _hP g _hg).1
  let c₀ := min (h / 2) B⁻¹
  have hc₀ : 0 < c₀ := lt_min (by positivity) (inv_pos.mpr hB)
  refine ⟨ζ, σk, c₀, hc₀, Real.sqrt (2 * c), Real.sqrt (2 * C), a / 2, a / 20,
    Real.sqrt_pos.2 (by positivity), Real.sqrt_pos.2 (by positivity), by positivity,
    by positivity, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop k₀] with k hk
    intro θ
    rw [hσ k hk θ]
    exact ⟨Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hκlo k hk θ) (by norm_num)),
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hκhi k hk θ) (by norm_num))⟩
  · intro j R _hR
    refine ⟨C * B, mul_pos hC hB, ?_⟩
    filter_upwards [eventually_ge_atTop k₀, km4_gauss_native_window ha hb (C := B) j R]
      with k hk hwindow
    intro θ m hm q
    dsimp only
    intro hq y hy hgap u
    let n : ℝ := ((k : ℕ) : ℝ) ^ 20
    let N := layerLength k m
    let W := scaleW g.1 n θ
    let Q := scaleR g.1 n θ
    let V := n ^ (a / 20)
    have hn₁ : 1 ≤ n := one_le_pow₀ (by exact_mod_cast k.2 : (1 : ℝ) ≤ (k : ℕ))
    have hn : 0 < n := zero_lt_one.trans_le hn₁
    have hθ : |(θ : ℝ)| ≤ 1 := abs_le.mpr θ.2
    obtain ⟨hQlo, hQhi, hWlo, hWhi⟩ := (hchart θ hθ).2.2 n hn₁
    have hQ : 0 < Q := (mul_pos hb (by positivity)).trans_le hQlo
    obtain ⟨hj, hRad, hGap⟩ := hwindow W hWlo hWhi
    have hy' (i : Fin (j : ℕ)) : |(y i : ℝ)| ≤ V * W := (hy i).trans hRad
    have hgap' (i i' : Fin (j : ℕ)) (hii' : i < i') :
        n ^ (-a) * W ≤ (y i' : ℝ) - y i := hGap.trans (hgap i i' hii')
    let x := (q - slopeTilt g θ) * Q
    have hpow : n ^ (-(1 : ℝ) / 3) * n ^ ((1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hn, show -(1 : ℝ) / 3 + 1 / 3 = 0 by ring, Real.rpow_zero]
    have hx : |x| ≤ 1 := calc
      |x| = |q - slopeTilt g θ| * Q := by dsimp only [x]; rw [abs_mul, abs_of_pos hQ]
      _ ≤ (c₀ * n ^ (-(1 : ℝ) / 3)) * (B * n ^ ((1 : ℝ) / 3)) :=
        mul_le_mul hq hQhi hQ.le (by positivity)
      _ = c₀ * B := by rw [mul_mul_mul_comm, hpow, mul_one]
      _ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
      _ = 1 := inv_mul_cancel₀ hB.ne'
    have hresp : respTilt g.1 k θ x = q := by
      change slopeTilt g θ + x / Q = q
      dsimp only [x]
      rw [mul_div_cancel_right₀ _ hQ.ne', add_sub_cancel]
    have hqclose : |q - slopeTilt g θ| < h := by
      have hp : n ^ (-(1 : ℝ) / 3) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
      exact hq.trans_lt (calc
        c₀ * n ^ (-(1 : ℝ) / 3) ≤ c₀ := mul_le_of_le_one_right hc₀.le hp
        _ ≤ h / 2 := min_le_left _ _
        _ < h := by linarith only [hh])
    obtain ⟨v, hv, _⟩ := hinverse θ q hqclose
    have hv' : |(v : ℝ)| ≤ 5 / 4 :=
      abs_le.mpr ⟨by simpa only [neg_div] using v.2.1.le, v.2.2.le⟩
    have hdomain := km4_flat_profile_domain F P _hU _hP g _hg v hv' N
    dsimp only at hdomain
    rw [hv] at hdomain
    obtain ⟨hT, hfullT, _, hnode⟩ := hdomain
    have hnativetest := hκtest k hk θ m hm x hx j y hj hy' hgap' u
    dsimp only at hnativetest
    rw [hresp] at hnativetest
    obtain ⟨hS, hfullS, hInative, hcompare⟩ := hnativetest
    let A (w : Config 1) := ⨅ i, u i + (corLinearExit 0 (N : ℕ) q (y i) w).toReal -
      (corLinearExit 0 (N : ℕ) q 0 w).toReal
    have hval (w : flatProfileLocus N q) (i : ℤ) :
        flatProfilePath N q w i = (corLinearExit 0 (N : ℕ) q i w.1).toReal := by
      change linInterp (fun l => tiltedStripProfile N q l ⟨w.1, w.2 l⟩) i = _
      rw [linInterp_intCast, ← hnode w i, EReal.toReal_coe]
    let price (w : flatProfileLocus N q) := ⨅ i, u i + flatProfilePath N q w (y i) -
      flatProfilePath N q w 0
    have hprice (w : flatProfileLocus N q) : price w = A w.1 := by
      simp only [price, A, ← Int.cast_zero (R := ℝ), hval]
    obtain ⟨hI, hmean⟩ := gauss_transport_price hS hT hfullS hfullT A price hprice hInative
    have hyK (i : Fin (j : ℕ)) : |y i| ≤ (⌈V * W⌉₊ : ℤ) := by
      have hreal := (hy' i).trans (Nat.le_ceil (V * W))
      exact_mod_cast hreal
    let : Nonempty (Fin (j : ℕ)) := ⟨⟨0, j.2⟩⟩
    obtain ⟨hwalk, _⟩ := km4_gauss_price_test_eq_brownian y hyK u
      (hc.le.trans (hκlo k hk θ))
    refine ⟨hT, hfullT, hI, ?_⟩
    change |(∫ w, price w ∂P.comap Subtype.val) - _| ≤ _
    rw [hmean, hσ k hk θ, ← hwalk]
    exact hcompare.trans (km4_gauss_native_error hn hC.le hQhi (a / 20))

end FPPFluctuations.Landscape.Lattice
