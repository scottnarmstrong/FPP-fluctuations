module

public import FPPFluctuations.Landscape.Main.Transition.Kernel.Barrier
public import KPZDirectedLandscape.Fredholm.Conjugation.Diagonal
import FPPFluctuations.Landscape.Main.Transition.Envelope.Integrand
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A uniform conjugated envelope of the barrier scattering kernel

Conjugating the kernel `Q_r^h` of eq:Q by `exp (α_i v)` with `0 < α_1 < ⋯ < α_m < 1`
leaves every minor unchanged. The integrand majorant bounds the conjugated scattering
term by `C exp (-ε (v + w))`, and completing the square in `v - w` does the same for the
forward heat term, which occurs only for `i < j` (landscape.tex lines 685–708). The
private `envelope_*` helpers are ported from KPZDirectedLandscape@9facc8a (Apache-2.0):
`lean/KPZDirectedLandscape/KPZFixedPoint/Domains/CommonEnvelope.lean`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private theorem envelope_heat_entry_bound {m : ℕ} (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    (α : Fin m → ℝ) (ε B : ℝ) (i j : Fin m)
    (hα : i < j → 2 * ε ≤ α j - α i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℝ, B ≤ v →
      Real.exp (α i * u - α j * v) * ‖orderedHeat ξ hξ i j u v‖ ≤
        C * Real.exp (-ε * (u + v)) := by
  by_cases hij : i < j
  · let Δ := ξ j - ξ i
    let T := 4 * Δ
    let q := α i + ε
    let D := (α i - α j + 2 * ε) * B + T * q ^ 2 / 4
    have hΔ : 0 < Δ := sub_pos.mpr (hξ hij)
    have hT : 0 < T := by dsimp [T]; positivity
    have hden : 0 < Real.sqrt (4 * Real.pi * Δ) :=
      Real.sqrt_pos.mpr (by positivity)
    refine ⟨Real.exp D / Real.sqrt (4 * Real.pi * Δ), by positivity, fun u v hv => ?_⟩
    rw [orderedHeat, dite_eq_left hij]
    change Real.exp (α i * u - α j * v) *
      ‖Real.exp (-((u - v) ^ 2) / T) / Real.sqrt (4 * Real.pi * Δ)‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, div_mul_eq_mul_div,
      ← Real.exp_add, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ hden.le
    apply Real.exp_le_exp.mpr
    have hquad : q * (u - v) - (u - v) ^ 2 / T ≤ T * q ^ 2 / 4 := by
      apply le_of_sub_nonneg
      calc
        0 ≤ (u - v - T * q / 2) ^ 2 / T := div_nonneg (sq_nonneg _) hT.le
        _ = _ := by field_simp [hT.ne']; ring
    have hlin := mul_le_mul_of_nonpos_left hv (show α i - α j + 2 * ε ≤ 0 by
      linarith only [hα hij])
    dsimp only [D, q]
    rw [neg_div]
    dsimp only [q] at hquad
    linarith only [hquad, hlin]
  · refine ⟨0, le_rfl, fun u v _ => ?_⟩
    simp only [orderedHeat, dite_eq_right hij, norm_zero, mul_zero, zero_mul, le_refl]

private theorem envelope_exp_integrable {m : ℕ} (b : Fin m → ℝ)
    (B ε C : ℝ) (hB : ∀ i, B ≤ b i) (hε : 0 < ε) :
    Integrable (fun u : Fin m × ℝ => (C * Real.exp (-ε * u.2)) * Real.exp (-ε * u.2))
      (fredholmMeasure b) := by
  have ht : IntegrableOn (fun v : ℝ => Real.exp ((-(2 * ε)) * v)) (Ioi B) :=
    integrableOn_exp_mul_Ioi (by linarith only [hε]) B
  have hc : Integrable (fun _ : Fin m => C) Measure.count := integrable_const _
  have hp := hc.mul_prod ht
  change Integrable _ ((Measure.count.prod volume).restrict {u | b u.1 < u.2})
  have hs : {u : Fin m × ℝ | b u.1 < u.2} ⊆ univ ×ˢ Ioi B :=
    fun u hu => ⟨mem_univ _, (hB u.1).trans_lt hu⟩
  rw [← Measure.restrict_univ (μ := (Measure.count : Measure (Fin m))),
    Measure.prod_restrict] at hp
  refine (hp.mono_measure (Measure.restrict_mono hs le_rfl)).congr (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem envelope_heat_bound {m : ℕ} (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    (α : Fin m → ℝ) (ε B : ℝ) (hα : ∀ i j, i < j → 2 * ε ≤ α j - α i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Fin m × ℝ), B ≤ v.2 →
      Real.exp (α u.1 * u.2 - α v.1 * v.2) * ‖orderedHeat ξ hξ u.1 v.1 u.2 v.2‖ ≤
        C * Real.exp (-ε * (u.2 + v.2)) := by
  classical
  choose H hH hHeat using fun (i j : Fin m) => envelope_heat_entry_bound ξ hξ α ε B i j (hα i j)
  let C := ∑ p : Fin m × Fin m, H p.1 p.2
  refine ⟨C, Finset.sum_nonneg fun p _ => hH p.1 p.2, fun u v hv => ?_⟩
  have hc : H u.1 v.1 ≤ C :=
    Finset.single_le_sum (f := fun p : Fin m × Fin m => H p.1 p.2)
      (fun p _ => hH p.1 p.2) (Finset.mem_univ (u.1, v.1))
  exact (hHeat u.1 v.1 u.2 v.2 hv).trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)

private theorem envelope_adjust_decay {m : ℕ} (α : Fin m → ℝ) (d ε B A : ℝ)
    (hA : 0 ≤ A) (hα₀ : ∀ i, 0 ≤ α i) (hα₁ : ∀ i, α i + ε ≤ d) (hεd : ε ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : Fin m × ℝ), B ≤ u.2 → B ≤ v.2 →
      Real.exp (α u.1 * u.2 - α v.1 * v.2) * (A * Real.exp (-d * (u.2 + v.2))) ≤
        C * Real.exp (-ε * (u.2 + v.2)) := by
  classical
  let I (i j : Fin m) := A * Real.exp ((α i - d + ε) * B + (-α j - d + ε) * B)
  have hI₀ (i j : Fin m) : 0 ≤ I i j := by dsimp [I]; positivity
  let C := ∑ p : Fin m × Fin m, I p.1 p.2
  refine ⟨C, Finset.sum_nonneg fun p _ => hI₀ p.1 p.2, fun u v hu hv => ?_⟩
  have hc : I u.1 v.1 ≤ C :=
    Finset.single_le_sum (f := fun p : Fin m × Fin m => I p.1 p.2)
      (fun p _ => hI₀ p.1 p.2) (Finset.mem_univ (u.1, v.1))
  have hlin₁ := mul_le_mul_of_nonpos_left hu (show α u.1 - d + ε ≤ 0 by
    linarith only [hα₁ u.1])
  have hlin₂ := mul_le_mul_of_nonpos_left hv (show -α v.1 - d + ε ≤ 0 by
    linarith only [hα₀ v.1, hεd])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
  dsimp only [I]
  rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hlin₁, hlin₂])) hA

private theorem envelope_exp_rates {m : ℕ} {d : ℝ} (hd : 0 < d) :
    ∃ (ε : ℝ) (α : Fin m → ℝ), 0 < ε ∧ ε ≤ d ∧ (∀ i, 0 ≤ α i) ∧
      (∀ i, α i + ε ≤ d) ∧ ∀ i j, i < j → 2 * ε ≤ α j - α i := by
  let ε := d / (4 * ((m : ℝ) + 1))
  let α (i : Fin m) := 2 * ((i.val : ℝ) + 1) * ε
  have hε : 0 < ε := div_pos hd (by positivity)
  have heq : 4 * ((m : ℝ) + 1) * ε = d := mul_div_cancel₀ _ (by positivity)
  have hm : 0 ≤ (m : ℝ) * ε := by positivity
  refine ⟨ε, α, hε, by linarith only [hm, heq, hε], fun i => by dsimp [α]; positivity, ?_, ?_⟩
  · intro i
    have hi : (i.val : ℝ) ≤ m := Nat.cast_le.mpr i.isLt.le
    have hh := mul_le_mul_of_nonneg_right hi hε.le
    dsimp only [α]
    linarith only [hh, hm, heq, hε]
  · intro i j hij
    have hj : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hh := mul_le_mul_of_nonneg_right hj hε.le
    dsimp only [α]
    linarith only [hh]

/-- The double contour integral of eq:scatter inherits the integrand majorant. -/
private theorem envelope_scatter_integral_bound {m : ℕ} {E : ℝ → ℝ} (hE : Integrable E)
    (g : FiniteWedge ⊕ ParabolicBarrier) (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ)
    (u v : Fin m × ℝ)
    (h : ∀ a b, ‖barrierScatterIntegrand g r ξ u v a b‖ ≤
      Real.exp (-u.2) * Real.exp (-v.2) * E a * E b) :
    ‖(∫ a : ℝ, ∫ b : ℝ, barrierScatterIntegrand g r ξ u v a b).re‖ ≤
      (∫ a, E a) ^ 2 * Real.exp (-1 * (u.2 + v.2)) := by
  let e := Real.exp (-u.2) * Real.exp (-v.2)
  have hinner (a : ℝ) : ‖∫ b : ℝ, barrierScatterIntegrand g r ξ u v a b‖ ≤
      (e * ∫ b, E b) * E a := by
    refine (norm_integral_le_of_norm_le (hE.const_mul (e * E a))
      (Eventually.of_forall (h a))).trans_eq ?_
    rw [integral_const_mul]
    ring
  have hout := norm_integral_le_of_norm_le (hE.const_mul (e * ∫ b, E b))
    (Eventually.of_forall hinner)
  rw [integral_const_mul] at hout
  refine (Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm _).trans (hout.trans_eq ?_)
  dsimp only [e]
  rw [← Real.exp_add, show -u.2 + -v.2 = -1 * (u.2 + v.2) by ring]
  ring

/-- A uniform conjugated envelope of the barrier kernel `Q_r^h` of eq:Q on the threshold
domain, uniform over barriers below a fixed parabola and times in a compact subinterval
of `(0, ∞)`; with `Fredholm.isAdmissible_of_bound` it gives the uniform absolute
convergence of eq:Fred (landscape.tex lines 685–708). -/
theorem exists_barrierScatterKernel_envelope {m : ℕ} (M c r₀ r₁ : ℝ) (hc : 0 < c)
    (hr₀ : 0 < r₀) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ) :
    ∃ (d : Fin m × ℝ → ℝˣ) (α β : Fin m × ℝ → ℝ),
      Measurable (fun u => (d u : ℝ)) ∧ (∀ u, 0 ≤ α u) ∧ (∀ u, 0 ≤ β u) ∧
      Integrable (fun u => α u * β u) (fredholmMeasure b) ∧
      ∀ g : FiniteWedge ⊕ ParabolicBarrier, barrier_below_parabola g M c →
      ∀ r : Set.Ioi (0 : ℝ), (r : ℝ) ∈ Set.Icc r₀ r₁ → ∀ u v, b u.1 < u.2 → b v.1 < v.2 →
        ‖Fredholm.conjugate d (barrierScatterKernel g r ξ hξ) u v‖ ≤ α u * β v := by
  classical
  let B := -(∑ i, |b i|)
  have hB (i : Fin m) : B ≤ b i := by
    have hh := Finset.single_le_sum (f := fun j => |b j|) (fun j _ => abs_nonneg (b j))
      (Finset.mem_univ i)
    exact (neg_le_neg hh).trans (neg_abs_le (b i))
  obtain ⟨E, hE, hE0, hmaj⟩ := exists_barrierScatterIntegrand_exp_majorant M c r₀ r₁ B hc hr₀ ξ
  obtain ⟨ε, α, hε, hεd, hα₀, hα₁, hgap⟩ := envelope_exp_rates (m := m) one_pos
  obtain ⟨Heat, hHeat₀, hHeat⟩ := envelope_heat_bound ξ hξ α ε B hgap
  let A := (∫ a, E a) ^ 2
  have hA : 0 ≤ A := sq_nonneg _
  obtain ⟨Airy, hAiry₀, hAiry⟩ := envelope_adjust_decay α 1 ε B A hA hα₀ hα₁ hεd
  let weight (u : Fin m × ℝ) := Units.mk0 (Real.exp (α u.1 * u.2)) (Real.exp_ne_zero _)
  have hαm : Measurable α := Measurable.of_discrete
  have hw : Measurable (fun u => (weight u : ℝ)) := by
    change Measurable (fun u : Fin m × ℝ => Real.exp (α u.1 * u.2))
    fun_prop
  refine ⟨weight, fun u => (Airy + Heat) * Real.exp (-ε * u.2),
    fun v => Real.exp (-ε * v.2), hw, fun _ => by positivity, fun _ => by positivity,
    envelope_exp_integrable b B ε _ hB hε, fun g hg r hr u v hu hv => ?_⟩
  have huB : B ≤ u.2 := (hB u.1).trans hu.le
  have hvB : B ≤ v.2 := (hB v.1).trans hv.le
  let Z := Real.exp (-ε * (u.2 + v.2))
  let L := Real.exp (α u.1 * u.2 - α v.1 * v.2)
  have hL : 0 ≤ L := (Real.exp_pos _).le
  let K := (∫ a : ℝ, ∫ b : ℝ, barrierScatterIntegrand g r ξ u v a b).re
  have hK : ‖K‖ ≤ A * Real.exp (-1 * (u.2 + v.2)) :=
    envelope_scatter_integral_bound hE g r ξ u v (hmaj g hg r hr u v huB hvB)
  have hAK : L * ‖K‖ ≤ Airy * Z :=
    (mul_le_mul_of_nonneg_left hK hL).trans (hAiry u v huB hvB)
  have hHK : L * ‖orderedHeat ξ hξ u.1 v.1 u.2 v.2‖ ≤ Heat * Z := hHeat u v hvB
  have hconj : Fredholm.conjugate weight (barrierScatterKernel g r ξ hξ) u v =
      L * (K - orderedHeat ξ hξ u.1 v.1 u.2 v.2) := by
    simp only [Fredholm.conjugate, weight, Units.val_mk0,
      ← Real.exp_neg, barrierScatterKernel, L, K, sub_eq_add_neg, Real.exp_add]
    ring
  rw [hconj, norm_mul, Real.norm_of_nonneg hL]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hL).trans ?_
  rw [mul_add]
  refine (add_le_add hAK hHK).trans_eq ?_
  dsimp only [Z]
  rw [← add_mul, mul_assoc, ← Real.exp_add]
  congr 2
  ring

end FPPFluctuations.Landscape.Transition
