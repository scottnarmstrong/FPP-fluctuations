module

public import FPPFluctuations.Frozen.Landscape.Defs.ContinuumCriterion
public import FPPFluctuations.Landscape.Main.Transition.Stopped.Barrier
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import FPPFluctuations.Landscape.Main.Transition.Stopped.Real
import FPPFluctuations.Landscape.Main.Transition.Extend.GraphLimit
import FPPFluctuations.Landscape.Main.Transition.Tail.WindowAndWedge
import FPPFluctuations.Landscape.Main.Transition.Tail.WedgeAnalytic
import FPPFluctuations.Landscape.Main.Transition.Holomorphic.Identity
import FPPFluctuations.Landscape.Main.Transition.Holomorphic.Integral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# The stopped determinant identity in the right half-plane

Both sides of `eq:stop` are separately holomorphic in every tilt and agree at positive real
tilts, so they agree on the whole right half-plane (landscape.tex §6.3, line 722).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-! ### Holomorphy toolkit -/

private theorem stoppedC_hph_const (a : ℂ) : halfPlaneHolomorphic (fun _ => a) :=
  fun _ => ⟨fun _ => a, analyticAt_const, Eventually.of_forall fun _ => rfl⟩

private theorem stoppedC_hph_coe : halfPlaneHolomorphic (fun w : RightHalfPlane => (w : ℂ)) :=
  fun _ => ⟨id, analyticAt_id, Eventually.of_forall fun _ => rfl⟩

private theorem stoppedC_hph_mul {f g : RightHalfPlane → ℂ} (hf : halfPlaneHolomorphic f)
    (hg : halfPlaneHolomorphic g) : halfPlaneHolomorphic (fun w => f w * g w) := by
  intro z
  obtain ⟨F, hF, hFe⟩ := hf z
  obtain ⟨G, hG, hGe⟩ := hg z
  exact ⟨fun w => F w * G w, hF.mul hG, hFe.mul hGe⟩

private theorem stoppedC_hph_add {f g : RightHalfPlane → ℂ} (hf : halfPlaneHolomorphic f)
    (hg : halfPlaneHolomorphic g) : halfPlaneHolomorphic (fun w => f w + g w) := by
  intro z
  obtain ⟨F, hF, hFe⟩ := hf z
  obtain ⟨G, hG, hGe⟩ := hg z
  exact ⟨fun w => F w + G w, hF.add hG, hFe.add hGe⟩

private theorem stoppedC_hph_comp {g : ℂ → ℂ} (hg : Differentiable ℂ g) {f : RightHalfPlane → ℂ}
    (hf : halfPlaneHolomorphic f) : halfPlaneHolomorphic (fun w => g (f w)) := by
  intro z
  obtain ⟨F, hF, hFe⟩ := hf z
  exact ⟨fun w => g (F w), (hg.analyticAt _).comp hF, hFe.fun_comp g⟩

private theorem stoppedC_hph_sum {α : Type*} (s : Finset α) {f : α → RightHalfPlane → ℂ}
    (hf : ∀ i, halfPlaneHolomorphic (f i)) :
    halfPlaneHolomorphic (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stoppedC_hph_const 0
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using stoppedC_hph_add (hf a) ih

private theorem stoppedC_hph_prod {α : Type*} (s : Finset α) {f : α → RightHalfPlane → ℂ}
    (hf : ∀ i, halfPlaneHolomorphic (f i)) :
    halfPlaneHolomorphic (fun w => ∏ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stoppedC_hph_const 1
  | insert a s ha ih => simpa only [Finset.prod_insert ha] using stoppedC_hph_mul (hf a) ih

private theorem stoppedC_hph_update_coe {ι : Type*} [DecidableEq ι] (z : ι → RightHalfPlane)
    (a b : ι) : halfPlaneHolomorphic (fun w => ((Function.update z a w b : RightHalfPlane) : ℂ)) := by
  by_cases h : b = a
  · subst h
    simpa only [Function.update_self] using stoppedC_hph_coe
  · simpa only [Function.update_of_ne h] using stoppedC_hph_const _

/-- A separately holomorphic function of two distinct coordinates of an updated tuple. -/
private theorem stoppedC_hph_update_two {ι : Type*} [DecidableEq ι]
    {g : RightHalfPlane → RightHalfPlane → ℂ}
    (hg : ∀ l m, halfPlaneHolomorphic (fun w => g w m) ∧ halfPlaneHolomorphic (g l))
    (z : ι → RightHalfPlane) (a b₁ b₂ : ι) (hb : b₁ ≠ b₂) :
    halfPlaneHolomorphic (fun w => g (Function.update z a w b₁) (Function.update z a w b₂)) := by
  by_cases h₁ : b₁ = a
  · subst h₁
    simpa only [Function.update_self, Function.update_of_ne hb.symm] using (hg (z b₁) (z b₂)).1
  · by_cases h₂ : b₂ = a
    · subst h₂
      simpa only [Function.update_self, Function.update_of_ne hb] using (hg (z b₁) (z b₂)).2
    · simpa only [Function.update_of_ne h₁, Function.update_of_ne h₂] using stoppedC_hph_const _

private theorem stoppedC_barrierTransform_hph (B : FiniteWedge ⊕ ParabolicBarrier)
    (lam mu : RightHalfPlane) :
    halfPlaneHolomorphic (fun w => barrierTransform B w mu) ∧
      halfPlaneHolomorphic (barrierTransform B lam) := by
  rcases B with f | g
  · exact wedgeTransform_tail_holomorphic f lam mu
  · exact profileTransform_halfPlaneHolomorphic g lam mu

/-! ### The determinant term -/

/-- The exponent `Λ` of the tilts, indexed by `Fin k ⊕ Fin k` (λ's then μ's). -/
private noncomputable def stoppedCLambda {k : ℕ} (z : Fin k ⊕ Fin k → RightHalfPlane) : ℂ :=
  ∑ i, ((z (.inl i) : ℂ) ^ 3 + (z (.inr i) : ℂ) ^ 3) / 3

/-- `exp(sΛ) · det[barrierTransform B λᵢ μⱼ]`. -/
private noncomputable def stoppedCTerm {k : ℕ} (B : FiniteWedge ⊕ ParabolicBarrier) (s : ℝ)
    (z : Fin k ⊕ Fin k → RightHalfPlane) : ℂ :=
  Complex.exp ((s : ℂ) * stoppedCLambda z) *
    (Matrix.of fun i j => barrierTransform B (z (.inl i)) (z (.inr j))).det

private theorem stoppedCTerm_hph {k : ℕ} (B : FiniteWedge ⊕ ParabolicBarrier) (s : ℝ)
    (z : Fin k ⊕ Fin k → RightHalfPlane) (a : Fin k ⊕ Fin k) :
    halfPlaneHolomorphic (fun w => stoppedCTerm B s (Function.update z a w)) := by
  simp only [stoppedCTerm, stoppedCLambda, Matrix.det_apply', Matrix.of_apply]
  refine stoppedC_hph_mul (stoppedC_hph_comp (g := fun x => Complex.exp ((s : ℂ) * x))
    (by fun_prop) (stoppedC_hph_sum _ fun i => ?_)) (stoppedC_hph_sum _ fun σ => ?_)
  · exact stoppedC_hph_comp (g := fun x => x / 3) (by fun_prop) (stoppedC_hph_add
      (stoppedC_hph_comp (g := fun x => x ^ 3) (by fun_prop) (stoppedC_hph_update_coe z a _))
      (stoppedC_hph_comp (g := fun x => x ^ 3) (by fun_prop) (stoppedC_hph_update_coe z a _)))
  · exact stoppedC_hph_mul (stoppedC_hph_const _) (stoppedC_hph_prod _ fun i =>
      stoppedC_hph_update_two (stoppedC_barrierTransform_hph B) z a _ _ Sum.inl_ne_inr)

private theorem stoppedC_norm_det_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (b : ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ b) :
    ‖A.det‖ ≤ ∑ _σ : Equiv.Perm (Fin k), ∏ _i : Fin k, b := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul, norm_prod]
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hA _ _

/-- On a compact set of tilts the term is bounded uniformly over barriers below a fixed parabola
and bounded real coefficients. -/
private theorem stoppedCTerm_bound {k : ℕ} (c : Set.Ioi (0 : ℝ)) (D A : ℝ)
    (S : Set RightHalfPlane) (hS : IsCompact S) :
    ∃ C : ℝ, ∀ B : FiniteWedge ⊕ ParabolicBarrier, barrier_below_parabola B D c →
      ∀ s : ℝ, |s| ≤ A → ∀ z : Fin k ⊕ Fin k → RightHalfPlane, (∀ b, z b ∈ S) →
        ‖stoppedCTerm B s z‖ ≤ C := by
  obtain ⟨Kw, hKw⟩ := (wedgeTransform_analytic_and_bound c c.2).2.1 D S S hS hS
  obtain ⟨Kp, hKp⟩ := (profileTransform_analytic_and_bound c c.2).2.1 D S S hS hS
  obtain ⟨N, hN⟩ := (hS.image continuous_subtype_val).isBounded.exists_norm_le
  have hN' : ∀ w ∈ S, ‖(w : ℂ)‖ ≤ N := fun w hw => hN _ ⟨w, hw, rfl⟩
  let CΛ : ℝ := ∑ _i : Fin k, (N ^ 3 + N ^ 3) / 3
  let Kb : ℝ := max Kw Kp
  refine ⟨Real.exp (A * CΛ) * ∑ _σ : Equiv.Perm (Fin k), ∏ _i : Fin k, Kb, ?_⟩
  intro B hB s hs z hz
  have hentry : ∀ l ∈ S, ∀ m ∈ S, ‖barrierTransform B l m‖ ≤ Kb := by
    intro l hl m hm
    rcases B with f | g
    · exact (hKw f hB l hl m hm).trans (le_max_left _ _)
    · exact (hKp g hB l hl m hm).trans (le_max_right _ _)
  have hΛ : ‖stoppedCLambda z‖ ≤ CΛ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_div, RCLike.norm_ofNat]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    gcongr
    · exact hN' _ (hz _)
    · exact hN' _ (hz _)
  have hA : 0 ≤ A := (abs_nonneg s).trans hs
  have hexp : ‖Complex.exp ((s : ℂ) * stoppedCLambda z)‖ ≤ Real.exp (A * CΛ) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hs hΛ (norm_nonneg _) hA
  rw [stoppedCTerm, norm_mul]
  exact mul_le_mul hexp (stoppedC_norm_det_le _ _ fun i j => hentry _ (hz _) _ (hz _))
    (norm_nonneg _) (Real.exp_pos _).le

private theorem stoppedCTerm_measurable {k : ℕ} (f : FiniteWedge) (c : Set.Ioi (0 : ℝ))
    (D T R : ℝ) (hT : 0 < T) (z : Fin k ⊕ Fin k → RightHalfPlane) :
    Measurable fun K : Field =>
      stoppedCTerm (stoppedBarrier f c D T K) (R - parabolaStop K f c D T) z := by
  have hσ := measurable_parabolaStop f c D T
  refine (Complex.continuous_exp.measurable.comp
    ((Complex.measurable_ofReal.comp (measurable_const.sub hσ)).mul_const _)).mul ?_
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => ?_)
  exact (measurable_stoppedBarrierTransform f c D T hT).comp
    (measurable_id.prodMk (measurable_const (a := (z (.inl (σ i)), z (.inr i)))))

private theorem stoppedBarrier_below_parabola (f : FiniteWedge) (c : Set.Ioi (0 : ℝ))
    (D T : ℝ) (hD : barrier_below_parabola (.inl f) D c) (K : Field) :
    barrier_below_parabola (stoppedBarrier f c D T K) D c := by
  by_cases ht : 0 < parabolaStop K f c D T
  · rw [stoppedBarrier_of_pos ht]
    exact fun x => parabolaStop_below_parabola K f c D T ht x
  · rw [stoppedBarrier_of_not_pos ht]
    exact hD

/-- A uniform bound for the stopped integrand on tuples of tilts in a compact set. -/
private theorem stoppedC_integrand_bound {k : ℕ} (f : FiniteWedge) (c : Set.Ioi (0 : ℝ))
    (D T R : ℝ) (hT : 0 < T) (hD : barrier_below_parabola (.inl f) D c)
    (S : Set RightHalfPlane) (hS : IsCompact S) :
    ∃ C : ℝ, ∀ K : Field, ∀ z : Fin k ⊕ Fin k → RightHalfPlane, (∀ b, z b ∈ S) →
      ‖stoppedCTerm (stoppedBarrier f c D T K) (R - parabolaStop K f c D T) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := stoppedCTerm_bound (k := k) c D (|R| + T) S hS
  refine ⟨C, fun K z hz => hC _ (stoppedBarrier_below_parabola f c D T hD K) _ ?_ z hz⟩
  have hσ := parabolaStop_mem_Icc K f c D T hT
  exact abs_le.2 ⟨by linarith [hσ.2, neg_abs_le R], by linarith [hσ.1, le_abs_self R]⟩

/-- The stopped identity `eq:stop` for all tilts in the right half-plane (landscape.tex §6.3,
line 722). -/
theorem integral_stopped_det {k : ℕ} (μ : FieldLaw) (hμ : continuum_criterion μ)
    (f : FiniteWedge) (c : Set.Ioi (0 : ℝ)) (D T R : ℝ) (hT : 0 < T) (hTR : T ≤ R)
    (hD : barrier_below_parabola (.inl f) D c)
    (lam mu : Fin k → RightHalfPlane) :
    let Λ : ℂ := ∑ i, ((lam i : ℂ) ^ 3 + (mu i : ℂ) ^ 3) / 3
    let X := fun K : Field => Complex.exp (((R - parabolaStop K f c D T : ℝ) : ℂ) * Λ) *
      (Matrix.of fun i j => barrierTransform (stoppedBarrier f c D T K) (lam i) (mu j)).det
    Integrable X (μ : Measure Field) ∧
      ∫ K, X K ∂(μ : Measure Field) =
        Complex.exp ((R : ℂ) * Λ) * (Matrix.of fun i j => wedgeTransform f (lam i) (mu j)).det := by
  intro Λ X
  let Xz : (Fin k ⊕ Fin k → RightHalfPlane) → Field → ℂ := fun z K =>
    stoppedCTerm (stoppedBarrier f c D T K) (R - parabolaStop K f c D T) z
  let F : (Fin k ⊕ Fin k → RightHalfPlane) → ℂ := fun z => ∫ K, Xz z K ∂(μ : Measure Field)
  let G : (Fin k ⊕ Fin k → RightHalfPlane) → ℂ := fun z => stoppedCTerm (.inl f) R z
  have hF : ∀ z a, halfPlaneHolomorphic (fun w => F (Function.update z a w)) := by
    intro z a
    refine halfPlaneHolomorphic_integral (F := fun K w => Xz (Function.update z a w) K)
      (fun w => (stoppedCTerm_measurable f c D T R hT _).aestronglyMeasurable)
      (fun K => stoppedCTerm_hph _ _ z a) fun L hL => ?_
    obtain ⟨C, hC⟩ := stoppedC_integrand_bound (k := k) f c D T R hT hD _
      (hL.union (Set.finite_range z).isCompact)
    refine ⟨C, fun K w hw => hC K _ fun b => ?_⟩
    by_cases hb : b = a
    · subst hb
      rw [Function.update_self]
      exact Or.inl hw
    · rw [Function.update_of_ne hb]
      exact Or.inr ⟨b, rfl⟩
  have hG : ∀ z a, halfPlaneHolomorphic (fun w => G (Function.update z a w)) :=
    fun z a => stoppedCTerm_hph _ _ z a
  have hreal : ∀ x : Fin k ⊕ Fin k → Set.Ioi (0 : ℝ),
      F (fun i => ⟨((x i : ℝ) : ℂ), (x i).2⟩) = G (fun i => ⟨((x i : ℝ) : ℂ), (x i).2⟩) := by
    intro x
    exact (integral_stopped_det_real μ hμ f c D T R hT hTR (fun i => x (.inl i))
      (fun i => x (.inr i))).2
  have hFG := congrFun (eq_of_separately_halfPlaneHolomorphic hF hG hreal) (Sum.elim lam mu)
  obtain ⟨C, hC⟩ := stoppedC_integrand_bound (k := k) f c D T R hT hD _
    (Set.finite_range (Sum.elim lam mu)).isCompact
  have hX : X = Xz (Sum.elim lam mu) := rfl
  refine ⟨?_, ?_⟩
  · rw [hX]
    exact Integrable.of_bound (stoppedCTerm_measurable f c D T R hT _).aestronglyMeasurable C
      (ae_of_all _ fun K => hC K _ fun b => ⟨b, rfl⟩)
  · rw [hX]
    exact hFG

end FPPFluctuations.Landscape.Transition
