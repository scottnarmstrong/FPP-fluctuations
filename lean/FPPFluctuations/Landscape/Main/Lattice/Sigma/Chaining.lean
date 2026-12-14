module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import FPPFluctuations.Landscape.Main.Lattice.Probe.TwoPoints
public import FPPFluctuations.Landscape.Main.Lattice.Length.Domain
import FPPFluctuations.Landscape.Main.Lattice.Length.Estimate
import FPPFluctuations.Landscape.Main.Lattice.Sigma.CommonGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Cauchy

/-! The two-length moment comparison and geometric chaining of neighboring
twentieth powers in landscape.tex lines 851–858. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

theorem km4_sigma_tendsto_base : Tendsto (fun k : ℕ+ => ((k : ℕ) : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun r => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge r
  let k : ℕ+ := ⟨n + 1, Nat.succ_pos _⟩
  refine eventually_atTop.2 ⟨k, fun l hl => hn.trans ?_⟩
  have hh : (k : ℕ) ≤ (l : ℕ) := hl
  have hnl : n ≤ (l : ℕ) := by change n + 1 ≤ (l : ℕ) at hh; omega
  exact_mod_cast hnl

private theorem sigma_chain_step (k : ℕ+) (hk : 400 ≤ (k : ℕ)) :
    ∃ j : ℕ+, k < j ∧
      (401 / 400 : ℝ) * ((k : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) ∧
      ((j : ℕ) : ℝ) ^ 20 ≤ (6 / 5 : ℝ) * ((k : ℕ) : ℝ) ^ 20 := by
  let n := (k : ℕ)
  let j : ℕ+ := ⟨n + n / 200, Nat.add_pos_left k.pos _⟩
  have h₁ : n < n + n / 200 := by change 400 ≤ n at hk; omega
  have hlo : 401 * n ≤ 400 * (n + n / 200) := by change 400 ≤ n at hk; omega
  have hhi : 200 * (n + n / 200) ≤ 201 * n := by omega
  have hloR : (401 : ℝ) * n ≤ 400 * ((j : ℕ) : ℝ) := by exact_mod_cast hlo
  have hhiR : (200 : ℝ) * ((j : ℕ) : ℝ) ≤ 201 * n := by exact_mod_cast hhi
  have hbound : ((j : ℕ) : ℝ) ≤ (201 / 200 : ℝ) * n := by linarith only [hhiR]
  refine ⟨j, h₁, by change (401 / 400 : ℝ) * n ≤ _; linarith only [hloR], ?_⟩
  calc
    _ ≤ ((201 / 200 : ℝ) * (n : ℝ)) ^ 20 := pow_le_pow_left₀ (by positivity) hbound _
    _ = (201 / 200 : ℝ) ^ 20 * (n : ℝ) ^ 20 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem sigma_chain_bound {X : Type*} (f : ℕ+ → X → ℝ)
    (K : ℕ+) (hK : 400 ≤ (K : ℕ)) {D χ : ℝ} (hD : 0 < D) (hχ : 0 < χ)
    (hstep : ∀ k ≥ K, ∀ l ≥ k,
      ((l : ℕ) : ℝ) ^ 20 ≤ (6 / 5 : ℝ) * ((k : ℕ) : ℝ) ^ 20 →
      ∀ x, |f k x - f l x| ≤ D * ((k : ℕ) : ℝ) ^ (-χ)) :
    ∃ E : ℝ, 0 < E ∧
      ∀ k ≥ K, ∀ l ≥ k, ∀ x, |f k x - f l x| ≤ E * ((k : ℕ) : ℝ) ^ (-χ) := by
  let ρ : ℝ := (401 / 400 : ℝ) ^ (-χ)
  let E := D / (1 - ρ)
  have hρ₀ : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ₁ : ρ < 1 := by
    simpa only [Real.rpow_zero] using
      (Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 401 / 400 by norm_num)
        (neg_lt_zero.mpr hχ))
  have hE : 0 < E := div_pos hD (sub_pos.mpr hρ₁)
  have hEq : D + E * ρ = E := by
    have hh : E * (1 - ρ) = D := div_mul_cancel₀ _ (sub_ne_zero.mpr hρ₁.ne')
    linarith only [hh]
  refine ⟨E, hE, fun k hk l hl x => ?_⟩
  generalize he : (l : ℕ) - (k : ℕ) = d
  induction d using Nat.strong_induction_on generalizing k with
  | h d ih =>
    have hkR : (0 : ℝ) < (k : ℕ) := by exact_mod_cast k.pos
    have hcoef : D ≤ E := by nlinarith only [hEq, mul_pos hE hρ₀]
    by_cases hnear : ((l : ℕ) : ℝ) ^ 20 ≤ (6 / 5 : ℝ) * ((k : ℕ) : ℝ) ^ 20
    · exact (hstep k hk l hl hnear x).trans
        (mul_le_mul_of_nonneg_right hcoef (by positivity))
    have hbig : 400 ≤ (k : ℕ) := hK.trans (show (K : ℕ) ≤ (k : ℕ) from hk)
    obtain ⟨j, hkj, hjlo, hjhi⟩ := sigma_chain_step k hbig
    have hjl : j ≤ l := by
      by_contra! h
      have hh : ((l : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h.le
      exact hnear ((pow_le_pow_left₀ (by positivity) hh _).trans hjhi)
    have hdist : (l : ℕ) - (j : ℕ) < d := by
      have h₁ : (k : ℕ) < (j : ℕ) := hkj
      have h₂ : (j : ℕ) ≤ (l : ℕ) := hjl
      omega
    have hrate : ((j : ℕ) : ℝ) ^ (-χ) ≤ ρ * ((k : ℕ) : ℝ) ^ (-χ) := calc
      _ ≤ ((401 / 400 : ℝ) * ((k : ℕ) : ℝ)) ^ (-χ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hjlo (neg_nonpos.mpr hχ.le)
      _ = _ := Real.mul_rpow (by norm_num) hkR.le
    calc
      _ ≤ |f k x - f j x| + |f j x - f l x| := abs_sub_le _ _ _
      _ ≤ D * ((k : ℕ) : ℝ) ^ (-χ) + E * ((j : ℕ) : ℝ) ^ (-χ) :=
        add_le_add (hstep k hk j hkj.le hjhi x) (ih _ hdist j (hk.trans hkj.le) hjl rfl)
      _ ≤ D * ((k : ℕ) : ℝ) ^ (-χ) + E * (ρ * ((k : ℕ) : ℝ) ^ (-χ)) := by gcongr
      _ = _ := by rw [← mul_assoc, ← add_mul, hEq]

theorem km4_sigma_uniform_limit {X : Type*} (f : ℕ+ → X → ℝ)
    (K : ℕ+) (hK : 400 ≤ (K : ℕ)) {D χ : ℝ} (hD : 0 < D) (hχ : 0 < χ)
    (hstep : ∀ k ≥ K, ∀ l ≥ k,
      ((l : ℕ) : ℝ) ^ 20 ≤ (6 / 5 : ℝ) * ((k : ℕ) : ℝ) ^ 20 →
      ∀ x, |f k x - f l x| ≤ D * ((k : ℕ) : ℝ) ^ (-χ)) :
    ∃ σ : X → ℝ, (∀ x, Tendsto (fun k => f k x) atTop (𝓝 (σ x))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x, |f k x - σ x| < ε := by
  obtain ⟨E, _hE, hchain⟩ := sigma_chain_bound f K hK hD hχ hstep
  have ht := (tendsto_rpow_neg_atTop hχ).comp km4_sigma_tendsto_base
  have hdecay : Tendsto (fun k : ℕ+ => E * ((k : ℕ) : ℝ) ^ (-χ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul ht
  have hcauchy (x : X) : CauchySeq (fun k => f k x) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨L, hL⟩ := eventually_atTop.mp (hdecay.eventually (gt_mem_nhds hε))
    refine ⟨max K L, fun k hk l hl => ?_⟩
    have hkK := (le_max_left K L).trans hk
    have hlK := (le_max_left K L).trans hl
    rcases le_total k l with hkl | hlk
    · rw [Real.dist_eq]
      exact (hchain k hkK l hkl x).trans_lt (hL k ((le_max_right K L).trans hk))
    · rw [dist_comm, Real.dist_eq]
      exact (hchain l hlK k hlk x).trans_lt (hL l ((le_max_right K L).trans hl))
  choose σ hσ using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  refine ⟨σ, hσ, fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop K, hdecay.eventually (gt_mem_nhds hε)] with k hk he
  intro x
  have hlim : Tendsto (fun l => |f k x - f l x|) atTop (𝓝 |f k x - σ x|) :=
    (tendsto_const_nhds.sub (hσ x)).abs
  exact (le_of_tendsto hlim ((eventually_ge_atTop k).mono fun l hl =>
    hchain k hk l hl x)).trans_lt he

/-- Absolute profile increment on the ambient configuration space. -/
@[expose] noncomputable def km4SigmaMoment (P : Measure (Config 1)) (N : ℕ+) (q : ℝ)
    (w : ℤ) : ℝ :=
  ∫ z, |km4ProbeNode N q w z - km4ProbeNode N q 0 z| ∂P

private theorem sigma_moment_sub_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) {C : ℝ}
    (s : ℕ+) (d : ℕ) (θ : Slope) (w : ℤ)
    (hbound : ∀ i : ℤ,
      let q := slopeTilt g θ
      let S : ℕ+ := ⟨(s : ℕ) + d, Nat.add_pos_left s.2 _⟩
      let f := fun z : flatProfilePairLocus s S q =>
        |flatProfilePath S q ⟨z.1, z.2.2⟩ i - flatProfilePath s q ⟨z.1, z.2.1⟩ i -
          d * dualSlopeCost g.1 q|
      Integrable f (P.comap Subtype.val) ∧ (∫ z, f z ∂P.comap Subtype.val) ≤ C) :
    let S : ℕ+ := ⟨(s : ℕ) + d, Nat.add_pos_left s.2 _⟩
    |km4SigmaMoment P S (slopeTilt g θ) w - km4SigmaMoment P s (slopeTilt g θ) w| ≤ 2 * C := by
  let S : ℕ+ := ⟨(s : ℕ) + d, Nat.add_pos_left s.2 _⟩
  let q := slopeTilt g θ
  let A (i : ℤ) := km4ProbeNode S q i
  let B (i : ℤ) := km4ProbeNode s q i
  let D := (d : ℝ) * dualSlopeCost g.1 q
  let L := flatProfilePairLocus s S q
  have hL := km4_measurableSet_flatProfilePairLocus s S q
  have hfull := km4_ae_flatProfilePairLocus F P hU hP g hg θ s S
  have hres := Measure.restrict_eq_self_of_ae_mem hfull
  have hC (i : ℤ) : Integrable (fun z => |A i z - B i z - D|) P ∧
      (∫ z, |A i z - B i z - D| ∂P) ≤ C := by
    obtain ⟨hi, hI⟩ := hbound i
    have he (z : L) : flatProfilePath S q ⟨z.1, z.2.2⟩ i -
        flatProfilePath s q ⟨z.1, z.2.1⟩ i - D = A i z.1 - B i z.1 - D := by
      rw [km4_probe_flat_node, km4_probe_flat_node]
    change Integrable (fun z : L => |flatProfilePath S q ⟨z.1, z.2.2⟩ i -
      flatProfilePath s q ⟨z.1, z.2.1⟩ i - D|) _ at hi
    change (∫ z : L, |flatProfilePath S q ⟨z.1, z.2.2⟩ i -
      flatProfilePath s q ⟨z.1, z.2.1⟩ i - D| ∂P.comap Subtype.val) ≤ C at hI
    simp_rw [he] at hi hI
    rw [integral_subtype_comap hL (fun z => |A i z - B i z - D|), hres] at hI
    have h : IntegrableOn (fun z => |A i z - B i z - D|) L P :=
      (integrableOn_iff_comap_subtypeVal hL).mpr hi
    rw [IntegrableOn, hres] at h
    exact ⟨h, hI⟩
  have hθ : |(θ : ℝ)| ≤ 5 / 4 := (abs_le.mpr θ.2).trans (by norm_num)
  have hi (N : ℕ+) (i : ℤ) : Integrable (km4ProbeNode N q i) P :=
    km4_probe_integrable_node F P hU hP g hg θ hθ N i
  have hA := ((hi S w).sub (hi S 0)).abs
  have hB := ((hi s w).sub (hi s 0)).abs
  change |(∫ z, |A w z - A 0 z| ∂P) - ∫ z, |B w z - B 0 z| ∂P| ≤ 2 * C
  have hsub : (∫ z, (|A w z - A 0 z| - |B w z - B 0 z|) ∂P) =
      (∫ z, |A w z - A 0 z| ∂P) - ∫ z, |B w z - B 0 z| ∂P := integral_sub hA hB
  rw [← hsub]
  calc
    _ ≤ ∫ z, abs (|A w z - A 0 z| - |B w z - B 0 z|) ∂P := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := P) (fun z => |A w z - A 0 z| - |B w z - B 0 z|))
    _ ≤ ∫ z, (|A w z - B w z - D| + |A 0 z - B 0 z - D|) ∂P := by
      apply integral_mono (hA.sub hB).abs ((hC w).1.add (hC 0).1)
      intro z
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      change |A w z - A 0 z - (B w z - B 0 z)| ≤ |A w z - B w z - D| + |A 0 z - B 0 z - D|
      rw [show A w z - A 0 z - (B w z - B 0 z) =
        (A w z - B w z - D) - (A 0 z - B 0 z - D) by ring]
      exact abs_sub _ _
    _ ≤ _ := by
      rw [integral_add (hC w).1 (hC 0).1]
      linarith only [(hC w).2, (hC 0).2]

/-- The normalized absolute moments at nearby admissible lengths satisfy the
power bound used in the chain. -/
theorem km4_sigma_grid_moment_sub_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hU : UsefulLaw F) (hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (hg : IsTimeConstant P g.1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s S : ℕ+) (a : ℝ), 20 ≤ a →
      ∀ (θ : Slope) (w : ℤ),
      a ^ (20 : ℕ) ≤ ((s : ℕ) : ℝ) → s ≤ S →
      ((s : ℕ) : ℝ) ≤ 2 * a ^ (40 : ℕ) →
      ((S : ℕ) : ℝ) - ((s : ℕ) : ℝ) ≤ 2 * a ^ (19 : ℕ) →
      (a ^ (20 : ℕ)) ^ (2 / 3 : ℝ) ≤ (w : ℝ) →
      let r := Real.sqrt (Real.pi / (2 * w))
      |r * km4SigmaMoment P S (slopeTilt g θ) w - r * km4SigmaMoment P s (slopeTilt g θ) w| ≤
        B * a ^ (-(1 / 6) : ℝ) := by
  obtain ⟨C, hC, bound⟩ := km4_compare_profile_lengths F P hU hP g hg
  refine ⟨2 * C * (3 * 1920 ^ 2 * Real.sqrt (Real.pi / 2)), by positivity, ?_⟩
  intro s S a ha θ w hlo hord hsize hgap hw
  let d := (S : ℕ) - (s : ℕ)
  have hsS : (s : ℕ) ≤ (S : ℕ) := hord
  have hd : (d : ℝ) = ((S : ℕ) : ℝ) - ((s : ℕ) : ℝ) := Nat.cast_sub hsS
  have hd' : d ≤ (s : ℕ) := by
    have ha19 : 2 * a ^ (19 : ℕ) ≤ a ^ (20 : ℕ) := by
      rw [show (20 : ℕ) = 19 + 1 by decide, pow_succ, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h := (hd.le.trans hgap).trans (ha19.trans hlo)
    exact_mod_cast h
  have hS : (⟨(s : ℕ) + d, Nat.add_pos_left s.2 _⟩ : ℕ+) = S := by
    apply Subtype.ext
    change (s : ℕ) + ((S : ℕ) - (s : ℕ)) = (S : ℕ)
    omega
  have hmoment := sigma_moment_sub_le F P hU hP g hg s d θ w (fun i => bound s d θ i hd')
  dsimp only at hmoment
  rw [hS] at hmoment
  let r := Real.sqrt (Real.pi / (2 * w))
  change |r * _ - r * _| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hh := km4_sigma_length_rate (by linarith : 1 ≤ a) (by positivity : 0 ≤ ((s : ℕ) : ℝ))
    (by positivity : 0 ≤ (d : ℝ)) hsize (hd.le.trans hgap) hw
  refine (mul_le_mul_of_nonneg_left hmoment (Real.sqrt_nonneg _)).trans ?_
  calc
    _ = (2 * C) * (r * ((1 + (d : ℝ)) ^ (1 / 3 : ℝ) * Real.log (2 + (s : ℕ)) ^ 2)) := by ring
    _ ≤ _ := by
      rw [show (2 * C * (3 * 1920 ^ 2 * Real.sqrt (Real.pi / 2))) * a ^ (-(1 / 6) : ℝ) =
        (2 * C) * ((3 * 1920 ^ 2 * Real.sqrt (Real.pi / 2)) * a ^ (-(1 / 6) : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hh (by positivity)

end FPPFluctuations.Landscape.Lattice
