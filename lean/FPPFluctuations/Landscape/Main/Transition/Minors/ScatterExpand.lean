module

public import FPPFluctuations.Landscape.Main.Transition.Kernel.Barrier
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import FPPFluctuations.Landscape.Main.Transition.Kernel.Reality
import FPPFluctuations.Landscape.Main.Transition.Series.Measurability
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Minors of the scattering part as one contour integral

A minor of the scattering part of eq:scatter is, by multilinearity of the determinant, one
integral over a contour variable `λ_i` per row and `μ_l` per column. Its integrand is a row
factor, a column factor and `exp (r Λ) det [barrierTransform g λ_i μ_l]`, the only part that
depends on the barrier (landscape.tex §6.3, lines 726–731).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

/-- The scattering part `(∫∫ …).re` of the barrier kernel of eq:Q. -/
@[expose] noncomputable def barrierScatterPart {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (u v : Fin m × ℝ) : ℝ :=
  (∫ a : ℝ, ∫ b : ℝ, barrierScatterIntegrand g r ξ u v a b).re

theorem barrierScatterKernel_eq_scatterPart {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (u v : Fin m × ℝ) :
    barrierScatterKernel g r ξ hξ u v =
      barrierScatterPart g r ξ u v - orderedHeat ξ hξ u.1 v.1 u.2 v.2 := rfl

/-! ### Leibniz expansion of a minor of double integrals -/

/-- The Leibniz expansion of `det [∫∫ F i l a b]`, with the row variable `z.1 i` and the
column variable `z.2 l`. -/
@[expose] noncomputable def scatterMinorLeibniz {j : ℕ} (F : Fin j → Fin j → ℝ → ℝ → ℂ)
    (z : (Fin j → ℝ) × (Fin j → ℝ)) : ℂ :=
  ∑ σ : Equiv.Perm (Fin j), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ l, F (σ l) l (z.1 (σ l)) (z.2 l)

private theorem scatterMinor_norm_sign {j : ℕ} (σ : Equiv.Perm (Fin j)) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Multilinearity of the determinant: a minor of double integrals with a product majorant
is the integral of its Leibniz expansion. -/
theorem scatterMinorLeibniz_integral {j : ℕ} (F : Fin j → Fin j → ℝ → ℝ → ℂ)
    (hF : ∀ i l, Measurable fun p : ℝ × ℝ => F i l p.1 p.2) {E : ℝ → ℝ} (hE : Integrable E)
    (C : ℝ) (hFE : ∀ i l a b, ‖F i l a b‖ ≤ C * E a * E b) :
    (∀ z, ‖scatterMinorLeibniz F z‖ ≤
      (Fintype.card (Equiv.Perm (Fin j)) : ℝ) * C ^ j * ((∏ i, E (z.1 i)) * ∏ l, E (z.2 l))) ∧
    Integrable (scatterMinorLeibniz F) (volume.prod volume) ∧
    ∫ z, scatterMinorLeibniz F z ∂(volume.prod volume) =
      (Matrix.of fun i l => ∫ a, ∫ b, F i l a b).det := by
  classical
  set P : (Fin j → ℝ) × (Fin j → ℝ) → ℝ := fun z => (∏ i, E (z.1 i)) * ∏ l, E (z.2 l)
  have hP : Integrable P (volume.prod volume) :=
    (Integrable.fintype_prod (f := fun _ => E) (μ := fun _ => volume) fun _ => hE).mul_prod
      (Integrable.fintype_prod (f := fun _ => E) (μ := fun _ => volume) fun _ => hE)
  let term : Equiv.Perm (Fin j) → (Fin j → ℝ) × (Fin j → ℝ) → ℂ := fun σ z =>
    ∏ l, F (σ l) l (z.1 (σ l)) (z.2 l)
  have hbd : ∀ σ z, ‖term σ z‖ ≤ C ^ j * P z := by
    intro σ z
    rw [norm_prod]
    calc ∏ l, ‖F (σ l) l (z.1 (σ l)) (z.2 l)‖ ≤ ∏ l, (C * E (z.1 (σ l)) * E (z.2 l)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => hFE _ _ _ _
      _ = C ^ j * P z := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, P]
          rw [Equiv.prod_comp σ (fun i => E (z.1 i))]
          ring
  have hmeas : ∀ σ, Measurable (term σ) := fun σ =>
    Finset.measurable_prod _ fun l _ => (hF (σ l) l).comp
      (f := fun z : (Fin j → ℝ) × (Fin j → ℝ) => (z.1 (σ l), z.2 l)) (by fun_prop)
  have hint : ∀ σ, Integrable (term σ) (volume.prod volume) := fun σ =>
    (hP.const_mul (C ^ j)).mono' (hmeas σ).aestronglyMeasurable (ae_of_all _ (hbd σ))
  have hL : scatterMinorLeibniz F = fun z => ∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℂ) * term σ z := rfl
  refine ⟨fun z => ?_, ?_, ?_⟩
  · rw [hL]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * term σ z‖ ≤ ∑ _σ : Equiv.Perm (Fin j), C ^ j * P z :=
          Finset.sum_le_sum fun σ _ => by
            rw [norm_mul, scatterMinor_norm_sign, one_mul]
            exact hbd σ z
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  · rw [hL]
    exact integrable_finsetSum _ fun σ _ => (hint σ).const_mul _
  · have hterm : ∀ σ : Equiv.Perm (Fin j), ∫ z, term σ z ∂(volume.prod volume) =
        ∏ l, ∫ a, ∫ b, F (σ l) l a b := by
      intro σ
      rw [integral_prod _ (hint σ)]
      have hinner : ∀ a : Fin j → ℝ, ∫ b, term σ (a, b) =
          ∏ i, ∫ y, F i (σ.symm i) (a i) y := by
        intro a
        rw [← Equiv.prod_comp σ (fun i => ∫ y, F i (σ.symm i) (a i) y)]
        simp only [Equiv.symm_apply_apply, term]
        exact integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ)
          (fun l y => F (σ l) l (a (σ l)) y)
      simp_rw [hinner]
      rw [integral_fintype_prod_volume_eq_prod (E := fun _ => ℝ)
        (fun i x => ∫ y, F i (σ.symm i) x y)]
      rw [← Equiv.prod_comp σ (fun i => ∫ x, ∫ y, F i (σ.symm i) x y)]
      simp only [Equiv.symm_apply_apply]
    rw [hL, integral_finsetSum _ fun σ _ => (hint σ).const_mul _, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul, hterm σ]
    simp only [Matrix.of_apply]

/-! ### The factored integrand -/

/-- The row factor of the scattering integrand. -/
@[expose] noncomputable def scatterMinorRow {m : ℕ} (ξ : Fin m → ℝ) (u : Fin m × ℝ) (a : ℝ) : ℂ :=
  Complex.exp (-(ξ u.1 : ℂ) * ((scatterContour a : RightHalfPlane) : ℂ) ^ 2 -
    (u.2 : ℂ) * ((scatterContour a : RightHalfPlane) : ℂ)) * scatterTangent a /
      (2 * Real.pi * Complex.I)

/-- The column factor of the scattering integrand. -/
@[expose] noncomputable def scatterMinorCol {m : ℕ} (ξ : Fin m → ℝ) (v : Fin m × ℝ) (b : ℝ) : ℂ :=
  Complex.exp ((ξ v.1 : ℂ) * ((scatterContour b : RightHalfPlane) : ℂ) ^ 2 -
    (v.2 : ℂ) * ((scatterContour b : RightHalfPlane) : ℂ)) * scatterTangent b /
      (2 * Real.pi * Complex.I)

/-- The scattering integrand with time `t` and transform `B`, as row factor times column factor
times the barrier part. -/
@[expose] noncomputable def scatterMinorEntry {m : ℕ} (ξ : Fin m → ℝ) (t : ℂ)
    (B : RightHalfPlane → RightHalfPlane → ℂ) (u v : Fin m × ℝ) (a b : ℝ) : ℂ :=
  scatterMinorRow ξ u a * scatterMinorCol ξ v b *
    (Complex.exp (t * (((scatterContour a : RightHalfPlane) : ℂ) ^ 3 +
      ((scatterContour b : RightHalfPlane) : ℂ) ^ 3) / 3) *
      B (scatterContour a) (scatterContour b))

/-- The integrand of a minor of the scattering part: row factors, column factors and
`exp (t Λ) det [B λ_i μ_l]`. -/
@[expose] noncomputable def scatterMinorIntegrand {m j : ℕ} (ξ : Fin m → ℝ)
    (w w' : Fin j → Fin m × ℝ) (t : ℂ) (B : RightHalfPlane → RightHalfPlane → ℂ)
    (z : (Fin j → ℝ) × (Fin j → ℝ)) : ℂ :=
  (∏ i, scatterMinorRow ξ (w i) (z.1 i)) * (∏ l, scatterMinorCol ξ (w' l) (z.2 l)) *
    (Complex.exp (t * ∑ i, (((scatterContour (z.1 i) : RightHalfPlane) : ℂ) ^ 3 +
        ((scatterContour (z.2 i) : RightHalfPlane) : ℂ) ^ 3) / 3) *
      (Matrix.of fun i l => B (scatterContour (z.1 i)) (scatterContour (z.2 l))).det)

theorem barrierScatterIntegrand_eq_entry {m : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (u v : Fin m × ℝ) (a b : ℝ) :
    barrierScatterIntegrand g r ξ u v a b =
      scatterMinorEntry ξ ((r : ℝ) : ℂ) (barrierTransform g) u v a b := by
  unfold barrierScatterIntegrand scatterMinorEntry scatterMinorRow scatterMinorCol
  dsimp only
  set x := ((scatterContour a : RightHalfPlane) : ℂ)
  set y := ((scatterContour b : RightHalfPlane) : ℂ)
  rw [show ((r : ℝ) : ℂ) * (x ^ 3 + y ^ 3) / 3 - (ξ u.1 : ℂ) * x ^ 2 + (ξ v.1 : ℂ) * y ^ 2 -
      (u.2 : ℂ) * x - (v.2 : ℂ) * y =
      (-(ξ u.1 : ℂ) * x ^ 2 - (u.2 : ℂ) * x) + ((ξ v.1 : ℂ) * y ^ 2 - (v.2 : ℂ) * y) +
        ((r : ℝ) : ℂ) * (x ^ 3 + y ^ 3) / 3 by ring, Complex.exp_add, Complex.exp_add]
  ring

private theorem scatterMinor_cubic_sum {j : ℕ} (σ : Equiv.Perm (Fin j)) (t : ℂ)
    (X Y : Fin j → ℂ) :
    ∑ l, t * (X (σ l) + Y l) / 3 = t * ∑ i, (X i + Y i) / 3 := by
  have h1 : ∑ l, t * (X (σ l) + Y l) / 3 = t / 3 * (∑ l, X (σ l) + ∑ l, Y l) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : t * ∑ i, (X i + Y i) / 3 = t / 3 * (∑ i, X i + ∑ i, Y i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, Equiv.sum_comp σ X]

/-- Multilinearity: the factored integrand is the Leibniz expansion of the entries. -/
theorem scatterMinorIntegrand_eq_leibniz {m j : ℕ} (ξ : Fin m → ℝ) (w w' : Fin j → Fin m × ℝ)
    (t : ℂ) (B : RightHalfPlane → RightHalfPlane → ℂ) (z : (Fin j → ℝ) × (Fin j → ℝ)) :
    scatterMinorIntegrand ξ w w' t B z =
      scatterMinorLeibniz (fun i l => scatterMinorEntry ξ t B (w i) (w' l)) z := by
  classical
  set Λ : ℂ := ∑ i, (((scatterContour (z.1 i) : RightHalfPlane) : ℂ) ^ 3 +
    ((scatterContour (z.2 i) : RightHalfPlane) : ℂ) ^ 3) / 3
  have hterm : ∀ σ : Equiv.Perm (Fin j), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ l, scatterMinorEntry ξ t B (w (σ l)) (w' l) (z.1 (σ l)) (z.2 l) =
      ((∏ i, scatterMinorRow ξ (w i) (z.1 i)) * (∏ l, scatterMinorCol ξ (w' l) (z.2 l)) *
        Complex.exp (t * Λ)) * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ l, B (scatterContour (z.1 (σ l))) (scatterContour (z.2 l))) := by
    intro σ
    simp only [scatterMinorEntry, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp σ (fun i => scatterMinorRow ξ (w i) (z.1 i)), ← Complex.exp_sum,
      scatterMinor_cubic_sum σ t (fun i => ((scatterContour (z.1 i) : RightHalfPlane) : ℂ) ^ 3)
        (fun i => ((scatterContour (z.2 i) : RightHalfPlane) : ℂ) ^ 3)]
    ring
  simp only [scatterMinorLeibniz]
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, ← Finset.mul_sum, scatterMinorIntegrand,
    Matrix.det_apply']
  simp only [Matrix.of_apply]
  ring

/-! ### Measurability -/

private theorem scatterMinor_measurable_contour :
    Measurable (fun a : ℝ => ((scatterContour a : RightHalfPlane) : ℂ)) :=
  (continuous_subtype_val.comp continuous_scatterContour).measurable

private theorem scatterMinor_measurable_tangent : Measurable scatterTangent := by
  unfold scatterTangent
  fun_prop

private theorem measurable_scatterMinorRow {m : ℕ} (ξ : Fin m → ℝ) (u : Fin m × ℝ) :
    Measurable (scatterMinorRow ξ u) := by
  have hc := scatterMinor_measurable_contour
  have ht := scatterMinor_measurable_tangent
  unfold scatterMinorRow
  fun_prop

private theorem measurable_scatterMinorCol {m : ℕ} (ξ : Fin m → ℝ) (v : Fin m × ℝ) :
    Measurable (scatterMinorCol ξ v) := by
  have hc := scatterMinor_measurable_contour
  have ht := scatterMinor_measurable_tangent
  unfold scatterMinorCol
  fun_prop

/-- Joint measurability of the factored integrand in a parameter and the contour variables. -/
theorem measurable_scatterMinorIntegrand {P : Type*} [MeasurableSpace P] {m j : ℕ}
    (ξ : Fin m → ℝ) (w w' : Fin j → Fin m × ℝ) {t : P → ℂ} (ht : Measurable t)
    {Bf : P × RightHalfPlane × RightHalfPlane → ℂ} (hB : Measurable Bf) :
    Measurable fun p : P × ((Fin j → ℝ) × (Fin j → ℝ)) =>
      scatterMinorIntegrand ξ w w' (t p.1) (fun x y => Bf (p.1, x, y)) p.2 := by
  have hc := scatterMinor_measurable_contour
  have h1 : ∀ i, Measurable fun p : P × ((Fin j → ℝ) × (Fin j → ℝ)) => p.2.1 i := fun i =>
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have h2 : ∀ i, Measurable fun p : P × ((Fin j → ℝ) × (Fin j → ℝ)) => p.2.2 i := fun i =>
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  unfold scatterMinorIntegrand
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine ((Finset.measurable_prod _ fun i _ => (measurable_scatterMinorRow ξ (w i)).comp (h1 i)).mul
    (Finset.measurable_prod _ fun l _ => (measurable_scatterMinorCol ξ (w' l)).comp (h2 l))).mul
    ((Complex.measurable_exp.comp ((ht.comp measurable_fst).mul
      (Finset.measurable_sum _ fun i _ => ((((hc.comp (h1 i)).pow_const 3).add
        ((hc.comp (h2 i)).pow_const 3)).div_const 3)))).mul
      (Finset.measurable_sum _ fun σ _ => measurable_const.mul
        (Finset.measurable_prod _ fun l _ => hB.comp (measurable_fst.prodMk
          ((continuous_scatterContour.measurable.comp (h1 (σ l))).prodMk
            (continuous_scatterContour.measurable.comp (h2 l)))))))

/-! ### A minor of the scattering part -/

/-- A minor of the scattering part is the integral of the factored integrand, which is
dominated by the product majorant of the entries. -/
theorem scatterMinor_det_eq_integral {m j : ℕ} (g : FiniteWedge ⊕ ParabolicBarrier)
    (r : Set.Ioi (0 : ℝ)) (ξ : Fin m → ℝ) (w w' : Fin j → Fin m × ℝ) {E : ℝ → ℝ}
    (hE : Integrable E) (C : ℝ)
    (hFE : ∀ i l a b, ‖barrierScatterIntegrand g r ξ (w i) (w' l) a b‖ ≤ C * E a * E b) :
    (∀ z, ‖scatterMinorIntegrand ξ w w' ((r : ℝ) : ℂ) (barrierTransform g) z‖ ≤
      (Fintype.card (Equiv.Perm (Fin j)) : ℝ) * C ^ j * ((∏ i, E (z.1 i)) * ∏ l, E (z.2 l))) ∧
    (((Matrix.of fun i l => barrierScatterPart g r ξ (w i) (w' l)).det : ℝ) : ℂ) =
      ∫ z, scatterMinorIntegrand ξ w w' ((r : ℝ) : ℂ) (barrierTransform g) z
        ∂(volume.prod volume) := by
  let F : Fin j → Fin j → ℝ → ℝ → ℂ := fun i l => barrierScatterIntegrand g r ξ (w i) (w' l)
  have hF : ∀ i l, Measurable fun p : ℝ × ℝ => F i l p.1 p.2 := fun i l =>
    (measurable_barrierScatterIntegrand g r ξ).comp
      (f := fun p : ℝ × ℝ => ((w i, w' l), p.1, p.2)) (by fun_prop)
  obtain ⟨hbd, -, hint⟩ := scatterMinorLeibniz_integral F hF hE C hFE
  have heq : scatterMinorIntegrand ξ w w' ((r : ℝ) : ℂ) (barrierTransform g) =
      scatterMinorLeibniz F := by
    funext z
    rw [scatterMinorIntegrand_eq_leibniz]
    congr 1
    funext i l a b
    exact (barrierScatterIntegrand_eq_entry g r ξ (w i) (w' l) a b).symm
  refine ⟨fun z => heq ▸ hbd z, ?_⟩
  rw [heq, hint]
  change Complex.ofRealHom _ = _
  rw [RingHom.map_det]
  congr 1
  ext i l
  exact ofReal_re_barrierScatter_integral g r ξ (w i) (w' l)

end FPPFluctuations.Landscape.Transition
