module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The right derivative of a capped minimum

Positive difference quotients at cap zero converge to the indicator of the
strict upper orthant, as in ls:885–889.
-/

public section

namespace FPPFluctuations.Landscape.Lattice

open MeasureTheory Filter Set
open scoped Topology

private def cappedMinimum {j : ℕ} (u : ℝ) (c x : Fin j → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty (α := Option (Fin j)))
    (fun i => i.elim u (fun i => x i - c i))

private theorem cappedMinimum_le_cap {j : ℕ} (u : ℝ) (c x : Fin j → ℝ) :
    cappedMinimum u c x ≤ u :=
  Finset.inf'_le _ (Finset.mem_univ none)

private theorem cappedMinimum_le_coordinate {j : ℕ} (u : ℝ) (c x : Fin j → ℝ) (i : Fin j) :
    cappedMinimum u c x ≤ x i - c i :=
  Finset.inf'_le _ (Finset.mem_univ (some i))

private theorem le_cappedMinimum {j : ℕ} {r u : ℝ} {c x : Fin j → ℝ}
    (hu : r ≤ u) (hx : ∀ i, r ≤ x i - c i) : r ≤ cappedMinimum u c x := by
  apply Finset.le_inf'
  intro i _
  cases i with
  | none => exact hu
  | some i => exact hx i

private theorem cappedMinimum_eq_cap {j : ℕ} {u : ℝ} {c x : Fin j → ℝ}
    (h : ∀ i, u ≤ x i - c i) : cappedMinimum u c x = u :=
  le_antisymm (cappedMinimum_le_cap u c x) (le_cappedMinimum le_rfl h)

private theorem integrable_cappedMinimum {j : ℕ} {m : Measure (Fin j → ℝ)}
    [IsFiniteMeasure m] (hm : ∀ i : Fin j, Integrable (fun x : Fin j → ℝ => x i) m)
    (u : ℝ) (c : Fin j → ℝ) : Integrable (cappedMinimum u c) m := by
  let f (i : Option (Fin j)) (x : Fin j → ℝ) := i.elim u (fun i => x i - c i)
  have heq : cappedMinimum u c = Finset.univ.inf' Finset.univ_nonempty f := by
    funext x
    exact (Finset.inf'_apply Finset.univ_nonempty f x).symm
  rw [heq]
  refine Finset.inf'_induction (p := fun g => Integrable g m)
    Finset.univ_nonempty f (fun _ hf _ hg => hf.inf hg) ?_
  intro i _
  cases i with
  | none => exact integrable_const u
  | some i => exact (hm i).sub' (integrable_const (c i))

private noncomputable def capStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem capStep_pos (n : ℕ) : 0 < capStep n := by
  unfold capStep
  positivity

private noncomputable def capQuotient {j : ℕ} (c : Fin j → ℝ) (n : ℕ) (x : Fin j → ℝ) : ℝ :=
  (cappedMinimum (capStep n) c x - cappedMinimum 0 c x) / capStep n

private theorem capQuotient_norm_le_one {j : ℕ} (c x : Fin j → ℝ) (n : ℕ) :
    ‖capQuotient c n x‖ ≤ 1 := by
  have hn := capStep_pos n
  have h₀ : cappedMinimum 0 c x ≤ cappedMinimum (capStep n) c x :=
    le_cappedMinimum ((cappedMinimum_le_cap 0 c x).trans hn.le)
      (cappedMinimum_le_coordinate 0 c x)
  have h₁ : cappedMinimum (capStep n) c x - capStep n ≤ cappedMinimum 0 c x := by
    apply le_cappedMinimum
    · exact sub_nonpos.mpr (cappedMinimum_le_cap _ c x)
    · intro i
      exact (sub_le_self _ hn.le).trans (cappedMinimum_le_coordinate _ c x i)
  rw [capQuotient, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₀) hn.le)]
  exact (div_le_iff₀ hn).2 (by linarith only [h₁])

private theorem tendsto_capQuotient {j : ℕ} (c x : Fin j → ℝ) :
    Tendsto (fun n => capQuotient c n x) atTop
      (𝓝 ({y | ∀ i, c i < y i}.indicator (1 : (Fin j → ℝ) → ℝ) x)) := by
  by_cases hx : x ∈ {y | ∀ i, c i < y i}
  · rw [indicator_of_mem hx]
    have hpos (i : Fin j) : 0 < x i - c i := sub_pos.mpr (hx i)
    have hzero : cappedMinimum 0 c x = 0 := cappedMinimum_eq_cap fun i => (hpos i).le
    have hsmall : ∀ᶠ n in atTop, ∀ i, capStep n < x i - c i :=
      eventually_all.2 fun i =>
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (hpos i))
    have heq : (fun _ : ℕ => (1 : ℝ)) =ᶠ[atTop] fun n => capQuotient c n x := by
      filter_upwards [hsmall] with n hn
      rw [capQuotient, cappedMinimum_eq_cap (fun i => (hn i).le), hzero, sub_zero,
        div_self (capStep_pos n).ne']
    exact tendsto_const_nhds.congr' heq
  · rw [indicator_of_notMem hx]
    change ¬ ∀ i, c i < x i at hx
    obtain ⟨i, hi⟩ := not_forall.mp hx
    have hle : x i - c i ≤ 0 := sub_nonpos.mpr (le_of_not_gt hi)
    have heq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] fun n => capQuotient c n x := by
      refine Eventually.of_forall fun n => ?_
      have hn := capStep_pos n
      have hcap : cappedMinimum (capStep n) c x = cappedMinimum 0 c x :=
        le_antisymm
          (le_cappedMinimum ((cappedMinimum_le_coordinate _ c x i).trans hle)
            (cappedMinimum_le_coordinate _ c x))
          (le_cappedMinimum ((cappedMinimum_le_cap _ c x).trans hn.le)
            (cappedMinimum_le_coordinate _ c x))
      change 0 = (cappedMinimum (capStep n) c x - cappedMinimum 0 c x) / capStep n
      rw [hcap, sub_self, zero_div]
    exact tendsto_const_nhds.congr' heq

private theorem tendsto_integral_capQuotient {j : ℕ} (m : Measure (Fin j → ℝ))
    [IsFiniteMeasure m] (hm : ∀ i : Fin j, Integrable (fun x : Fin j → ℝ => x i) m)
    (c : Fin j → ℝ) :
    Tendsto (fun n => ∫ x, capQuotient c n x ∂m)
      atTop (𝓝 (m.real {x | ∀ i, c i < x i})) := by
  have hs : MeasurableSet {x : Fin j → ℝ | ∀ i, c i < x i} := by
    have hset : {x : Fin j → ℝ | ∀ i, c i < x i} =
        ⋂ i, (fun x : Fin j → ℝ => x i) ⁻¹' Ioi (c i) := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioi]
    rw [hset]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioi
  rw [← integral_indicator_one hs]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    exact (((integrable_cappedMinimum hm (capStep n) c).sub'
      (integrable_cappedMinimum hm 0 c)).div_const (capStep n)).aestronglyMeasurable
  · exact integrable_const 1
  · exact fun n => ae_of_all _ fun x => capQuotient_norm_le_one c x n
  · exact ae_of_all _ (tendsto_capQuotient c)

/-- Equal expectations of capped minima give equal masses on strict upper orthants. -/
theorem km4_measure_upper_orthant_eq {j : ℕ}
    (μ ν : Measure (Fin j → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (c : Fin j → ℝ)
    (h : ∀ u : ℝ,
      (∫ x : Fin j → ℝ, Finset.univ.inf' (Finset.univ_nonempty (α := Option (Fin j)))
        (fun i => i.elim u (fun i => x i - c i)) ∂μ) =
      (∫ x : Fin j → ℝ, Finset.univ.inf' (Finset.univ_nonempty (α := Option (Fin j)))
        (fun i => i.elim u (fun i => x i - c i)) ∂ν))
    (hμ : ∀ i : Fin j, Integrable (fun x : Fin j → ℝ => x i) μ)
    (hν : ∀ i : Fin j, Integrable (fun x : Fin j → ℝ => x i) ν) :
    μ {x | ∀ i, c i < x i} = ν {x | ∀ i, c i < x i} := by
  change ∀ u, (∫ x, cappedMinimum u c x ∂μ) = (∫ x, cappedMinimum u c x ∂ν) at h
  have heq (n : ℕ) : (∫ x, capQuotient c n x ∂μ) = (∫ x, capQuotient c n x ∂ν) := by
    simp only [capQuotient, integral_div]
    rw [integral_sub (integrable_cappedMinimum hμ _ _) (integrable_cappedMinimum hμ _ _),
      integral_sub (integrable_cappedMinimum hν _ _) (integrable_cappedMinimum hν _ _),
      h (capStep n), h 0]
  have hlim := tendsto_integral_capQuotient μ hμ c
  simp_rw [heq] at hlim
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
    (tendsto_nhds_unique hlim (tendsto_integral_capQuotient ν hν c))

end FPPFluctuations.Landscape.Lattice
