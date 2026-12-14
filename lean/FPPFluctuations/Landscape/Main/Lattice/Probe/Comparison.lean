module

public import FPPFluctuations.Frozen.Landscape.Defs.SigmaProbe
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Landscape.Main.Lattice.Positivity.Grid
public import FPPFluctuations.Landscape.Main.Lattice.Profile.Paths
public import KPZDirectedLandscape.Brownian.Glue.Law
import FPPFluctuations.Landscape.Main.Lattice.Gauss.Comparison
import FPPFluctuations.Landscape.Main.Lattice.Probe.TwoPoints
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FinCases

/-! The two-site Brownian comparison and the probe bound in ls:843–849. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

open KPZDirectedLandscape

private theorem probe_iInf_two (a : Fin 2 → ℝ) : (⨅ i, a i) = min (a 0) (a 1) := by
  apply le_antisymm
  · exact le_min (ciInf_le (Set.finite_range a).bddBelow 0)
      (ciInf_le (Set.finite_range a).bddBelow 1)
  · apply le_ciInf
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

private theorem probe_gaussian_abs (v : ℝ≥0) (hv : 0 < v) :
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

private theorem probe_brownian_min (w σ : ℝ) (hw : 0 < w) (hσ : 0 ≤ σ) :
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
        rw [probe_gaussian_abs v hv, Real.coe_toNNReal _ hw.le])
  change (∫ B : C(ℝ, ℝ), min 0 (σ * B w) ∂Q) = _
  rw [km4_probe_integral_min (hi.const_mul σ) (by rw [integral_const_mul, hmean, mul_zero])]
  simp_rw [abs_mul, abs_of_nonneg hσ, integral_const_mul, habs]

private theorem probe_admissible_length (ζ : ProbeExponent) (k : ℕ+) :
    ∃ m : ℕ+, admissibleLayers ζ k m ∧ layerLength k m = sigmaProbeLength ζ k := by
  have hk : (0 : ℝ) < (k : ℕ) := by exact_mod_cast k.pos
  have hm : 0 < respLayers ζ k := Nat.ceil_pos.mpr
    (div_pos (Real.rpow_pos_of_pos (pow_pos hk _) _) (pow_pos hk _))
  refine ⟨⟨_, hm⟩, ⟨le_rfl, by change respLayers ζ k < 2 * respLayers ζ k; omega⟩, Subtype.ext ?_⟩
  change respLayers ζ k * (k : ℕ) ^ 19 =
    ⌈((((k : ℕ) ^ 20 : ℕ) : ℝ) ^ (1 + (ζ : ℝ))) / ↑((k : ℕ) ^ 19)⌉₊ * (k : ℕ) ^ 19
  simp only [respLayers, Nat.cast_pow]

private theorem probe_spacing_window (k : ℕ+) :
    let n : ℝ := ((k : ℕ) : ℝ) ^ 20
    n ^ ((2 : ℝ) / 3) ≤ (sigmaProbeSpacing k : ℝ) ∧
      (sigmaProbeSpacing k : ℝ) ≤ 2 * n ^ ((2 : ℝ) / 3) := by
  let n : ℝ := ((k : ℕ) : ℝ) ^ 20
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast k.pos)
  have hpow : 1 ≤ n ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn (by norm_num)
  have hcast : sigmaProbeSpacing k = ⌈n ^ ((2 : ℝ) / 3)⌉ := by
    simp only [sigmaProbeSpacing, n, Nat.cast_pow]
  rw [hcast]
  exact ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le.trans (by linarith only [hpow])⟩

private theorem probe_normalize {n w σ A D β : ℝ}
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

/-- The Brownian price tests and the probe bound use the same coefficient family. -/
theorem km4_sigma_probe_bound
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
      ∃ C χ : ℝ, 0 < C ∧ 0 < χ ∧ ∀ᶠ k in atTop, ∀ θ : Slope,
        ∃ h : SigmaProbeDomain P (sigmaProbeLength ζ k) (slopeTilt g θ) (sigmaProbeSpacing k),
          |sigmaProbe P g ζ k θ h - σk k θ| ≤ C * (((k : ℕ) : ℝ) ^ 20) ^ (-χ) := by
  obtain ⟨ζ, σk, c₀, hcompare⟩ := km4_strip_brownian_comparison F P _hU _hP g _hg
  refine ⟨ζ, σk, c₀, hcompare, ?_⟩
  obtain ⟨hc₀, c, _C, a₀, β, hc, _, ha₀, hβ, hσ, htest⟩ := hcompare
  obtain ⟨D, hD, htest⟩ := htest 2 2 (by norm_num)
  refine ⟨2 * D * Real.sqrt (Real.pi / 2), β, by positivity, hβ, ?_⟩
  filter_upwards [hσ, htest] with k hk htest
  intro θ
  let n : ℝ := ((k : ℕ) : ℝ) ^ 20
  let w := sigmaProbeSpacing k
  let q := slopeTilt g θ
  let N := sigmaProbeLength ζ k
  let y : Fin 2 → ℤ := ![0, w]
  have hn₁ : 1 ≤ n := one_le_pow₀ (by exact_mod_cast k.pos)
  have hn := zero_lt_one.trans_le hn₁
  obtain ⟨hlo, hhi⟩ := probe_spacing_window k
  change n ^ ((2 : ℝ) / 3) ≤ (w : ℝ) at hlo
  change (w : ℝ) ≤ 2 * n ^ ((2 : ℝ) / 3) at hhi
  have hw : (0 : ℝ) < w := (Real.rpow_pos_of_pos hn _).trans_le hlo
  have hy (i : Fin 2) : |(y i : ℝ)| ≤ 2 * n ^ ((2 : ℝ) / 3) := by
    fin_cases i
    · change |((0 : ℤ) : ℝ)| ≤ _
      rw [Int.cast_zero, abs_zero]
      positivity
    · change |(w : ℝ)| ≤ _
      rwa [abs_of_pos hw]
  have hgap (i i' : Fin 2) (hii' : i < i') :
      n ^ ((2 : ℝ) / 3 - a₀) ≤ (y i' : ℝ) - y i := by
    have hi : i = 0 := Fin.ext (by change (i : ℕ) = 0; omega)
    have hi' : i' = 1 := Fin.ext (by change (i' : ℕ) = 1; omega)
    subst i
    subst i'
    change _ ≤ (w : ℝ) - ((0 : ℤ) : ℝ)
    rw [Int.cast_zero, sub_zero]
    exact (Real.rpow_le_rpow_of_exponent_le hn₁ (sub_le_self _ ha₀.le)).trans hlo
  obtain ⟨m, hm, hlen⟩ := probe_admissible_length ζ k
  have hq : |q - slopeTilt g θ| ≤ c₀ * n ^ (-(1 : ℝ) / 3) := by
    rw [show q = slopeTilt g θ from rfl, sub_self, abs_zero]
    positivity
  have ht := htest θ m hm q hq y hy hgap (fun _ => 0)
  dsimp only at ht
  rw [hlen] at ht
  obtain ⟨hL, hfull, _, herror⟩ := ht
  have hθ : |(θ : ℝ)| ≤ 5 / 4 := (abs_le.mpr θ.2).trans (by norm_num)
  have hi : Integrable (km4ProbeNode N q w) P :=
    km4_probe_integrable_node F P _hU _hP g _hg θ hθ N w
  have h0 : Integrable (km4ProbeNode N q 0) P :=
    km4_probe_integrable_node F P _hU _hP g _hg θ hθ N 0
  let Q := P.comap (Subtype.val : flatProfileLocus N q → Config 1)
  let W : Measure C(ℝ, ℝ) := Brownian.brownianLaw 1 0
  let X (z : flatProfileLocus N q) := flatProfilePath N q z w - flatProfilePath N q z 0
  have hLmin (z : flatProfileLocus N q) :
      (⨅ i, (0 : ℝ) + flatProfilePath N q z (y i) - flatProfilePath N q z 0) = min 0 (X z) := by
    rw [probe_iInf_two]
    change min (0 + flatProfilePath N q z ((0 : ℤ) : ℝ) - flatProfilePath N q z 0)
      (0 + flatProfilePath N q z w - flatProfilePath N q z 0) = _
    simp only [Int.cast_zero, zero_add, sub_self, X]
  have hBmin : (fun B : C(ℝ, ℝ) => ⨅ i, (0 : ℝ) + σk k θ * B (y i)) =ᵐ[W]
      fun B => min 0 (σk k θ * B w) := by
    filter_upwards [(Brownian.is_two_sided_brownian_brownianLaw 1 0).1] with B hB
    rw [probe_iInf_two]
    change min (0 + σk k θ * B ((0 : ℤ) : ℝ)) (0 + σk k θ * B w) = _
    rw [Int.cast_zero, hB, mul_zero, add_zero, zero_add]
  have hσpos : 0 ≤ σk k θ := hc.le.trans (hk θ).1
  obtain ⟨hX, hmean⟩ := km4_probe_flat_centered F P _hP N q w hfull hi h0
  have htransfer : (∫ z, |X z| ∂Q) =
      ∫ z : stripPairLocus N q w, stripProfileIncrement z ∂P.comap Subtype.val := by
    rw [km4_probe_pair_integral P N q w hfull]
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
      (∫ B : C(ℝ, ℝ), ⨅ i, (0 : ℝ) + σk k θ * B (y i) ∂W)| ≤ _ at herror
  simp_rw [hLmin] at herror
  rw [km4_probe_integral_min hX hmean, integral_congr_ae hBmin,
    probe_brownian_min w (σk k θ) hw hσpos, htransfer] at herror
  refine ⟨km4_probe_pair_domain P N q w hfull hi h0, ?_⟩
  exact probe_normalize hn hw hD hlo herror

end FPPFluctuations.Landscape.Lattice
