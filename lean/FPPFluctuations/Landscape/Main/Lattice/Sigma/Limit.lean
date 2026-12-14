module

public import FPPFluctuations.Frozen.Landscape.Defs.IsSigma
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid
public import FPPFluctuations.Landscape.Main.Lattice.Profile.Paths
public import KPZDirectedLandscape.Brownian.Glue.Law
import FPPFluctuations.Landscape.Main.Lattice.Probe.Comparison
import FPPFluctuations.Landscape.Main.Lattice.Probe.Continuity
import FPPFluctuations.Landscape.Main.Lattice.Probe.TwoPoints
import FPPFluctuations.Landscape.Main.Lattice.Sigma.CommonGrid
import FPPFluctuations.Landscape.Main.Lattice.Sigma.Chaining
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.FinCases

/-! Uniform convergence of the same variance coefficients that occur in the
priced comparison (landscape.tex lines 839–861). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape

private theorem sigma_iInf_two (a : Fin 2 → ℝ) : (⨅ i, a i) = min (a 0) (a 1) := by
  apply le_antisymm
  · exact le_min (ciInf_le (Set.finite_range a).bddBelow 0)
      (ciInf_le (Set.finite_range a).bddBelow 1)
  · apply le_ciInf
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

private theorem sigma_gaussian_abs (v : ℝ≥0) (hv : 0 < v) :
    (∫ x, |x| ∂gaussianReal 0 v) = Real.sqrt (2 * v / Real.pi) := by
  have hvR : (0 : ℝ) < v := hv
  let b : ℝ := (2 * (v : ℝ))⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hI : (∫ x : ℝ in Ioi 0, x * Real.exp (-b * x ^ 2)) = (2 * b)⁻¹ := by
    have h := integral_mul_cexp_neg_mul_sq
      (b := (b : ℂ)) (by simpa only [Complex.ofReal_re] using hb)
    apply Complex.ofReal_injective
    calc
      _ = ∫ x : ℝ in Ioi 0, ((x * Real.exp (-b * x ^ 2) : ℝ) : ℂ) :=
        integral_complex_ofReal.symm
      _ = _ := by
        simpa only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
          Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat] using h
  let A : ℝ := (Real.sqrt (2 * Real.pi * v))⁻¹
  rw [integral_gaussianReal_eq_integral_smul hv.ne']
  have heq (x : ℝ) : gaussianPDFReal 0 v x • |x| =
      A * (|x| * Real.exp (-b * |x| ^ 2)) := by
    rw [gaussianPDFReal, smul_eq_mul, sub_zero, sq_abs]
    change A * Real.exp (-(x ^ 2) / (2 * (v : ℝ))) * |x| = _
    rw [show -(x ^ 2) / (2 * (v : ℝ)) = -b * x ^ 2 by simp only [b, div_eq_mul_inv]; ring]
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_comp_abs (f := fun x => x * Real.exp (-b * x ^ 2)), hI]
  have hA : 0 < Real.sqrt (2 * Real.pi * v) :=
    Real.sqrt_pos.2 (by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.pi * (v : ℝ) by positivity)
  have htarget := Real.sq_sqrt (show 0 ≤ 2 * (v : ℝ) / Real.pi by positivity)
  apply (sq_eq_sq₀ (by dsimp [A]; positivity) (Real.sqrt_nonneg _)).mp
  dsimp only [A, b]
  rw [show (2 * (2 * (v : ℝ))⁻¹)⁻¹ = (v : ℝ) by field_simp]
  rw [mul_pow, inv_pow, hsq, htarget]
  field_simp [Real.pi_ne_zero, hvR.ne']

private theorem sigma_brownian_min (w σ : ℝ) (hw : 0 < w) (hσ : 0 ≤ σ) :
    (∫ B : C(ℝ, ℝ), min 0 (σ * B w) ∂(Brownian.brownianLaw 1 0 : Measure C(ℝ, ℝ))) =
      -(σ * Real.sqrt (2 * w / Real.pi)) / 2 := by
  let W := Brownian.brownianLaw 1 0
  let Q : Measure C(ℝ, ℝ) := W
  let v := Real.toNNReal w
  have hv : 0 < v := Real.toNNReal_pos.mpr hw
  have hW := Brownian.is_two_sided_brownian_brownianLaw (1 : ℝ≥0) 0
  have hl : HasLaw (fun B : C(ℝ, ℝ) => B w) (gaussianReal 0 v) Q := by
    have h := Brownian.hasLaw_increment hW 0 w
    have heq : (fun B : C(ℝ, ℝ) => B w - B 0) =ᵐ[Q] fun B => B w :=
      hW.1.mono fun B hB => by dsimp only; rw [hB, sub_zero]
    simpa only [sub_zero, zero_mul, one_mul, abs_of_pos hw] using h.congr heq.symm
  have hg : Integrable (fun x : ℝ => x) (gaussianReal 0 v) := by
    simpa only [pow_one] using
      (integrable_pow_of_mem_interior_integrableExpSet
        (X := fun x : ℝ => x) (μ := gaussianReal 0 v)
        (by rw [integrableExpSet_fun_id_gaussianReal, interior_univ]; exact mem_univ _) 1)
  have hi := hl.integrable hg
  have hmean : (∫ B : C(ℝ, ℝ), B w ∂Q) = 0 :=
    hl.integral_eq.trans integral_id_gaussianReal
  have habs : (∫ B : C(ℝ, ℝ), |B w| ∂Q) = Real.sqrt (2 * w / Real.pi) := by
    exact (hl.integral_comp (f := fun x : ℝ => |x|)
      continuous_abs.measurable.aestronglyMeasurable).trans (by
        rw [sigma_gaussian_abs v hv, Real.coe_toNNReal _ hw.le])
  change (∫ B : C(ℝ, ℝ), min 0 (σ * B w) ∂Q) = _
  rw [km4_probe_integral_min (hi.const_mul σ) (by rw [integral_const_mul, hmean, mul_zero])]
  simp_rw [abs_mul, abs_of_nonneg hσ, integral_const_mul, habs]

private theorem sigma_normalize {n w σ A D β : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hD : 0 < D)
    (hspace : n ^ ((2 : ℝ) / 3) ≤ w)
    (h : |-A / 2 - -(σ * Real.sqrt (2 * w / Real.pi)) / 2| ≤
      D * n ^ ((1 : ℝ) / 3 - β)) :
    |Real.sqrt (Real.pi / (2 * w)) * A - σ| ≤
      (2 * D * Real.sqrt (Real.pi / 2)) * n ^ (-β) := by
  let r := Real.sqrt (Real.pi / (2 * w))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hinv : r * Real.sqrt (2 * w / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / (2 * w))]
    convert Real.sqrt_one using 2
    field_simp [hw.ne', Real.pi_ne_zero]
  have hroot : n ^ ((1 : ℝ) / 3) ≤ Real.sqrt w := by
    have hs := Real.sqrt_le_sqrt hspace
    rw [Real.sqrt_eq_rpow (n ^ ((2 : ℝ) / 3)), ← Real.rpow_mul hn.le] at hs
    convert hs using 2
    norm_num
  have hnorm : r * n ^ ((1 : ℝ) / 3) ≤ Real.sqrt (Real.pi / 2) := calc
    _ ≤ r * Real.sqrt w := mul_le_mul_of_nonneg_left hroot hr
    _ = _ := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / (2 * w))]
      congr 1
      field_simp [hw.ne']
  calc
    _ = (2 * r) * |-A / 2 - -(σ * Real.sqrt (2 * w / Real.pi)) / 2| := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ 2 * r), ← abs_mul]
      rw [← abs_neg (2 * r * _)]
      congr 1
      change r * A - σ = _
      linear_combination σ * hinv
    _ ≤ (2 * r) * (D * n ^ ((1 : ℝ) / 3 - β)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (2 * D * (r * n ^ ((1 : ℝ) / 3))) * n ^ (-β) := by
      rw [sub_eq_add_neg, Real.rpow_add hn]
      ring
    _ ≤ _ := by gcongr

private theorem sigma_priced_moment
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1)
    (θ : Slope) (N : ℕ+) (w : ℤ) {σ n D β : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hw₁ : n ^ (2 / 3 : ℝ) ≤ (w : ℝ)) (hσ : 0 ≤ σ)
    (hfull : ∀ᵐ z ∂P, z ∈ flatProfileLocus N (slopeTilt g θ))
    (herror :
      let q := slopeTilt g θ
      let y : Fin 2 → ℤ := ![0, w]
      |(∫ z : flatProfileLocus N q, ⨅ i, (0 : ℝ) + flatProfilePath N q z (y i) -
          flatProfilePath N q z 0 ∂P.comap Subtype.val) -
        (∫ B : C(ℝ, ℝ), ⨅ i, (0 : ℝ) + σ * B (y i)
          ∂(Brownian.brownianLaw 1 0 : Measure C(ℝ, ℝ)))| ≤ D * n ^ (1 / 3 - β)) :
    |Real.sqrt (Real.pi / (2 * w)) * km4SigmaMoment P N (slopeTilt g θ) w - σ| ≤
      (2 * D * Real.sqrt (Real.pi / 2)) * n ^ (-β) := by
  let q := slopeTilt g θ
  let y : Fin 2 → ℤ := ![0, w]
  have hw : (0 : ℝ) < w := (Real.rpow_pos_of_pos hn _).trans_le hw₁
  have hL := km4_measurableSet_flatProfileLocus N q
  have hθ : |(θ : ℝ)| ≤ 5 / 4 := (abs_le.mpr θ.2).trans (by norm_num)
  have hi : Integrable (km4ProbeNode N q w) P :=
    km4_probe_integrable_node F P hU hP g hg θ hθ N w
  have h0 : Integrable (km4ProbeNode N q 0) P :=
    km4_probe_integrable_node F P hU hP g hg θ hθ N 0
  let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
  let W : Measure C(ℝ, ℝ) := Brownian.brownianLaw 1 0
  let X (z : flatProfileLocus N q) := flatProfilePath N q z w - flatProfilePath N q z 0
  have hLmin (z : flatProfileLocus N q) :
      (⨅ i, (0 : ℝ) + flatProfilePath N q z (y i) - flatProfilePath N q z 0) = min 0 (X z) := by
    rw [sigma_iInf_two]
    change min (0 + flatProfilePath N q z ((0 : ℤ) : ℝ) - flatProfilePath N q z 0)
      (0 + flatProfilePath N q z w - flatProfilePath N q z 0) = _
    simp only [Int.cast_zero, zero_add, sub_self, X]
  have hBmin : (fun B : C(ℝ, ℝ) => ⨅ i, (0 : ℝ) + σ * B (y i)) =ᵐ[W]
      fun B => min 0 (σ * B w) := by
    filter_upwards [(Brownian.is_two_sided_brownian_brownianLaw 1 0).1] with B hB
    rw [sigma_iInf_two]
    change min (0 + σ * B ((0 : ℤ) : ℝ)) (0 + σ * B w) = _
    rw [Int.cast_zero, hB, mul_zero, add_zero, zero_add]
  obtain ⟨hX, hmean⟩ := km4_probe_flat_centered F P hP N q w hfull hi h0
  have htransfer : (∫ z, |X z| ∂Q) = km4SigmaMoment P N q w := by
    unfold km4SigmaMoment
    have hx (z : flatProfileLocus N q) : X z =
        km4ProbeNode N q w z.1 - km4ProbeNode N q 0 z.1 := by
      change flatProfilePath N q z w - flatProfilePath N q z 0 = _
      rw [km4_probe_flat_node, ← Int.cast_zero, km4_probe_flat_node]
    simp_rw [hx]
    rw [show Q = P.comap Subtype.val from rfl,
      integral_subtype_comap hL (fun z => |km4ProbeNode N q w z - km4ProbeNode N q 0 z|),
      Measure.restrict_eq_self_of_ae_mem hfull]
  change |(∫ z : flatProfileLocus N q, ⨅ i, (0 : ℝ) + flatProfilePath N q z (y i) -
      flatProfilePath N q z 0 ∂Q) -
      (∫ B : C(ℝ, ℝ), ⨅ i, (0 : ℝ) + σ * B (y i) ∂W)| ≤ _ at herror
  simp_rw [hLmin] at herror
  rw [km4_probe_integral_min hX hmean, integral_congr_ae hBmin,
    sigma_brownian_min w σ hw hσ, htransfer] at herror
  exact sigma_normalize hn hw hD hw₁ herror

/-- The comparison coefficients converge uniformly to the frozen positive continuous probe limit. -/
theorem km4_sigma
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
                D * n ^ ((1 : ℝ) / 3 - β)) ∧
      ∃ (σ : Slope → ℝ), is_sigma P g ζ σ ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ θ, |σk k θ - σ θ| < ε := by
  obtain ⟨ζ, σk, c₀, hcompare, C₀, χ₀, _hC₀, hχ₀, hprobe⟩ :=
    km4_sigma_probe_bound F P _hU _hP g _hg
  refine ⟨ζ, σk, c₀, hcompare, ?_⟩
  obtain ⟨hc₀, c, _C, a₀, β, hc, _, ha₀, hβ, hb, ht⟩ := hcompare
  obtain ⟨D, hD, ht⟩ := ht 2 3 (by norm_num)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hb.and ht)
  let K' := max K 400
  let A := 2 * D * Real.sqrt (Real.pi / 2)
  obtain ⟨B, hB, hlen⟩ := km4_sigma_grid_moment_sub_le F P _hU _hP g _hg
  let χ := min (20 * β) (1 / 6)
  have hχ : 0 < χ := lt_min (by positivity) (by norm_num)
  have hprice (k : ℕ+) (hk : K ≤ k) (θ : Slope) (m : ℕ+) (hm : admissibleLayers ζ k m)
      (w : ℤ) (hw₁ : (((k : ℕ) : ℝ) ^ 20) ^ (2 / 3 : ℝ) ≤ (w : ℝ))
      (hw₂ : (w : ℝ) ≤ 3 * (((k : ℕ) : ℝ) ^ 20) ^ (2 / 3 : ℝ)) :
      |Real.sqrt (Real.pi / (2 * w)) * km4SigmaMoment P (layerLength k m) (slopeTilt g θ) w -
        σk k θ| ≤ A * ((k : ℕ) : ℝ) ^ (-(20 * β)) := by
    let n : ℝ := ((k : ℕ) : ℝ) ^ 20
    let y : Fin 2 → ℤ := ![0, w]
    have hn₁ : 1 ≤ n := one_le_pow₀ (by exact_mod_cast k.pos)
    have hn := zero_lt_one.trans_le hn₁
    have hw : 0 < (w : ℝ) := (Real.rpow_pos_of_pos hn _).trans_le hw₁
    have hy (i : Fin 2) : |(y i : ℝ)| ≤ 3 * n ^ (2 / 3 : ℝ) := by
      fin_cases i
      · change |((0 : ℤ) : ℝ)| ≤ _
        rw [Int.cast_zero, abs_zero]
        positivity
      · change |(w : ℝ)| ≤ _
        rwa [abs_of_pos hw]
    have hgap (i i' : Fin 2) (hii' : i < i') :
        n ^ (2 / 3 - a₀) ≤ (y i' : ℝ) - y i := by
      have hi : i = 0 := Fin.ext (by change (i : ℕ) = 0; omega)
      have hi' : i' = 1 := Fin.ext (by change (i' : ℕ) = 1; omega)
      subst i
      subst i'
      change _ ≤ (w : ℝ) - ((0 : ℤ) : ℝ)
      rw [Int.cast_zero, sub_zero]
      exact (Real.rpow_le_rpow_of_exponent_le hn₁ (sub_le_self _ ha₀.le)).trans hw₁
    have hq : |slopeTilt g θ - slopeTilt g θ| ≤ c₀ * n ^ (-(1 : ℝ) / 3) := by
      rw [sub_self, abs_zero]
      positivity
    obtain ⟨_, hfull, _, he⟩ := (hK k hk).2 θ m hm _ hq y hy hgap (fun _ => 0)
    have hs := sigma_priced_moment F P _hU _hP g _hg θ (layerLength k m) w
      hn hD hw₁ (hc.le.trans ((hK k hk).1 θ).1) hfull he
    change _ ≤ A * (((k : ℕ) : ℝ) ^ 20) ^ (-β) at hs
    rw [← Real.rpow_natCast_mul (by positivity)] at hs
    simpa only [Nat.cast_ofNat, mul_neg] using hs
  have hstep (k : ℕ+) (hk : K' ≤ k) (l : ℕ+) (hkl : k ≤ l)
      (hr : ((l : ℕ) : ℝ) ^ 20 ≤ (6 / 5 : ℝ) * ((k : ℕ) : ℝ) ^ 20) (θ : Slope) :
      |σk k θ - σk l θ| ≤ (2 * A + B) * ((k : ℕ) : ℝ) ^ (-χ) := by
    let a : ℝ := (k : ℕ)
    let w := sigmaProbeSpacing l
    let r := Real.sqrt (Real.pi / (2 * w))
    have hka : 400 ≤ (k : ℕ) := (le_max_right K 400).trans hk
    have ha : 20 ≤ a := by
      change (20 : ℝ) ≤ ((k : ℕ) : ℝ)
      exact_mod_cast (show 20 ≤ (k : ℕ) by omega)
    have hkK := (le_max_left K 400).trans hk
    obtain ⟨m, m', hm, hm', ⟨hlo, hlo'⟩, ⟨hhi, hhi'⟩, hd⟩ :=
      km4_sigma_common_lengths ζ k l (by omega) hkl hr
    obtain ⟨⟨hw₁, hw₂⟩, ⟨hw₁', hw₂'⟩⟩ := km4_sigma_spacing_window k l hkl hr
    let s := layerLength k m
    let S := layerLength l m'
    have hsize (z : ℝ) (hz : z ≤ 2 * (a ^ (20 : ℕ)) ^ (1 + (ζ : ℝ))) :
        z ≤ 2 * a ^ (40 : ℕ) := by
      refine hz.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hζ := ζ.2.2
      have h := Real.rpow_le_rpow_of_exponent_le
        (one_le_pow₀ (by linarith : 1 ≤ a) : 1 ≤ a ^ (20 : ℕ))
        (show 1 + (ζ : ℝ) ≤ (2 : ℝ) by linarith)
      simpa only [Real.rpow_two, ← pow_mul] using h
    let X := r * km4SigmaMoment P s (slopeTilt g θ) w
    let Y := r * km4SigmaMoment P S (slopeTilt g θ) w
    have hmid : |X - Y| ≤ B * a ^ (-(1 / 6) : ℝ) := by
      rcases le_total s S with h | h
      · rw [abs_sub_comm]
        have hdist : ((S : ℕ) : ℝ) - ((s : ℕ) : ℝ) ≤ 2 * a ^ (19 : ℕ) := by
          refine (le_abs_self _).trans ?_
          rw [abs_sub_comm]
          exact hd
        exact hlen s S a ha θ w
          hlo h (hsize _ hhi) hdist hw₁
      · exact hlen S s a ha θ w
          hlo' h (hsize _ hhi') ((le_abs_self _).trans hd) hw₁
    have h₁ := hprice k hkK θ m hm w hw₁ hw₂
    have h₂ := hprice l (hkK.trans hkl) θ m' hm' w hw₁' hw₂'
    have he₁ : -(20 * β) ≤ -χ := neg_le_neg (min_le_left _ _)
    have he₂ : -(1 / 6 : ℝ) ≤ -χ := neg_le_neg (min_le_right _ _)
    have ha₁ : 1 ≤ a := by linarith
    have hla : a ≤ ((l : ℕ) : ℝ) := by change ((k : ℕ) : ℝ) ≤ _; exact_mod_cast hkl
    have hlrate := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha₁) hla
      (neg_nonpos.mpr (by positivity : 0 ≤ 20 * β))
    have hp := Real.rpow_le_rpow_of_exponent_le ha₁ he₁
    have hp' := Real.rpow_le_rpow_of_exponent_le ha₁ he₂
    have e₁ : |σk k θ - X| ≤ A * a ^ (-χ) := by
      rw [abs_sub_comm]
      exact h₁.trans (mul_le_mul_of_nonneg_left hp (by dsimp [A]; positivity))
    have e₂ : |Y - σk l θ| ≤ A * a ^ (-χ) :=
      h₂.trans (mul_le_mul_of_nonneg_left (hlrate.trans hp) (by dsimp [A]; positivity))
    have em := hmid.trans (mul_le_mul_of_nonneg_left hp' hB.le)
    calc
      _ ≤ |σk k θ - X| + (|X - Y| + |Y - σk l θ|) :=
        (abs_sub_le _ X _).trans (add_le_add_right (abs_sub_le _ Y _) _)
      _ ≤ A * a ^ (-χ) + (B * a ^ (-χ) + A * a ^ (-χ)) := add_le_add e₁ (add_le_add em e₂)
      _ = _ := by change _ = (2 * A + B) * a ^ (-χ); ring
  obtain ⟨σ, hσ, hunif⟩ := km4_sigma_uniform_limit σk K'
    (show (400 : ℕ+) ≤ K' from le_max_right _ _) (by dsimp [A]; positivity) hχ hstep
  refine ⟨σ, ?_, hunif⟩
  let probe (k : ℕ+) (θ : Slope) := Real.sqrt (Real.pi / (2 * sigmaProbeSpacing k)) *
    ∫ w : stripPairLocus (sigmaProbeLength ζ k) (slopeTilt g θ) (sigmaProbeSpacing k),
      stripProfileIncrement w ∂P.comap Subtype.val
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ k : ℕ+ in atTop, C₀ * (((k : ℕ) : ℝ) ^ 20) ^ (-χ₀) < ε := by
    have hpow : Tendsto (fun k : ℕ+ => ((k : ℕ) : ℝ) ^ 20) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (20 : ℕ) ≠ 0)).comp km4_sigma_tendsto_base
    have h := (tendsto_const_nhds (x := C₀)).mul ((tendsto_rpow_neg_atTop hχ₀).comp hpow)
    have hlim : Tendsto (fun k : ℕ+ => C₀ * (((k : ℕ) : ℝ) ^ 20) ^ (-χ₀)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using h
    exact hlim.eventually (gt_mem_nhds hε)
  have hunifProbe (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ k in atTop, ∀ θ, ∃ hd : SigmaProbeDomain P (sigmaProbeLength ζ k)
          (slopeTilt g θ) (sigmaProbeSpacing k),
        |probe k θ - σ θ| < ε := by
    filter_upwards [hprobe, hsmall (ε / 2) (half_pos hε), hunif (ε / 2) (half_pos hε)]
      with k hk hsmallK hku
    intro θ
    obtain ⟨hd, he⟩ := hk θ
    refine ⟨hd, (abs_sub_le _ (σk k θ) _).trans_lt ?_⟩
    change |probe k θ - σk k θ| ≤ _ at he
    linarith only [he.trans_lt hsmallK, hku θ]
  have hcont : Continuous σ := by
    have huc : TendstoUniformly probe σ atTop := by
      refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
      filter_upwards [hunifProbe ε hε] with k hk θ
      rw [Real.dist_eq, abs_sub_comm]
      exact (hk θ).choose_spec
    exact huc.continuous (Eventually.of_forall (fun k => continuous_const.mul
      (km4_probe_continuous F P _hU _hP g _hg ζ k))).frequently
  exact ⟨hcont, fun θ => hc.trans_le (ge_of_tendsto (hσ θ) (hb.mono fun k h => (h θ).1)),
    hunifProbe⟩

end FPPFluctuations.Landscape.Lattice
