module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Cauchy estimates on complex polydiscs

For the supremum norm on a finite product of complex lines, a closed ball is a closed
polydisc. The first-derivative Cauchy estimate follows by restricting to a complex line
in each unit direction. Iterating it on nested balls controls the full multilinear norm.
-/

@[expose] public section

namespace FPPFluctuations.Landscape.Single

open Set Metric
open scoped Topology

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private theorem line_mem_closedBall {z v : E} {t : ℂ} {r : ℝ} (hv : ‖v‖ ≤ 1)
    (ht : t ∈ closedBall (0 : ℂ) r) : z + t • v ∈ closedBall z r := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg t) hv).trans (by simpa using ht)

private theorem norm_fderiv_le_of_closedBall [CompleteSpace Y] {S : Set E} {f : E → Y}
    {z : E} {r M : ℝ} (hS : IsOpen S) (hf : DifferentiableOn ℂ f S)
    (hr : 0 < r) (hz : closedBall z r ⊆ S) (hM : 0 ≤ M)
    (hb : ∀ w ∈ closedBall z r, ‖f w‖ ≤ M) :
    ‖fderiv ℂ f z‖ ≤ M / r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hM hr.le)
  intro v hv
  let L : ℂ → E := fun t => z + t • v
  have hL (t : ℂ) : HasDerivAt L v t := by
    simpa only [L, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add z
  have hmaps : MapsTo L (closedBall 0 r) S :=
    fun _ ht => hz (line_mem_closedBall hv.le ht)
  have hopen : IsOpen (L ⁻¹' S) :=
    hS.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hd : DifferentiableOn ℂ (f ∘ L) (L ⁻¹' S) :=
    hf.comp (fun t _ => (hL t).differentiableAt.differentiableWithinAt) (fun _ ht => ht)
  have hzS : z ∈ S := hz (mem_closedBall_self hr.le)
  have hderiv : deriv (f ∘ L) 0 = fderiv ℂ f z v :=
    (((hf.differentiableAt (hS.mem_nhds hzS)).hasFDerivAt).comp_hasDerivAt_of_eq 0
      (hL 0) (by simp [L])).deriv
  rw [← hderiv, ← Complex.cderiv_eq_deriv hopen hd hr hmaps]
  exact Complex.norm_cderiv_le hr fun t ht =>
    hb (L t) (line_mem_closedBall hv.le (sphere_subset_closedBall ht))

/-- The order-`m` Cauchy estimate with a radial margin of `r` for each differentiation. -/
theorem single_norm_iteratedFDeriv_le_of_closedBall [CompleteSpace Y]
    {S : Set E} {f : E → Y} {z : E} {r M : ℝ} (m : ℕ)
    (hS : IsOpen S) (hf : AnalyticOnNhd ℂ f S) (hr : 0 < r) (hM : 0 ≤ M)
    (hz : closedBall z (m * r) ⊆ S) (hb : ∀ w ∈ closedBall z (m * r), ‖f w‖ ≤ M) :
    ‖iteratedFDeriv ℂ m f z‖ ≤ M / r ^ m := by
  induction m generalizing z with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, div_one]
    exact hb z (mem_closedBall_self (by simp))
  | succ m ih =>
    have hsub {w : E} (hw : w ∈ closedBall z r) :
        closedBall w (m * r) ⊆ closedBall z ((m + 1 : ℕ) * r) := by
      intro u hu
      rw [mem_closedBall] at hw hu ⊢
      calc
        dist u z ≤ dist u w + dist w z := dist_triangle _ _ _
        _ ≤ m * r + r := add_le_add hu hw
        _ = (m + 1 : ℕ) * r := by rw [Nat.cast_succ, add_mul, one_mul]
    have hz' : closedBall z r ⊆ S := by
      intro w hw
      exact hz (hsub hw (mem_closedBall_self (by positivity)))
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map,
      pow_succ, ← div_div]
    exact norm_fderiv_le_of_closedBall hS (hf.iteratedFDeriv m).differentiableOn hr hz'
      (div_nonneg hM (pow_nonneg hr.le m)) fun w hw =>
        ih ((hsub hw).trans hz) fun u hu => hb u (hsub hw hu)

end FPPFluctuations.Landscape.Single
