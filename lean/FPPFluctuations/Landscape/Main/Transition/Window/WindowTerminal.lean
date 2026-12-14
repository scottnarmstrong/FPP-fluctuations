module

public import FPPFluctuations.Landscape.Main.Transition.Window.WindowWeight
import KPZDirectedLandscape.Brownian.Window.Independence
import Mathlib.Probability.Independence.Integration

/-! Extending the terminals of a fixed support adds two independent, normalized
Gaussian exponential factors. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Transition

open KPZDirectedLandscape

private theorem integral_window_terminal_factor {s t : ℝ} (hst : s ≤ t) (z : ℂ) :
    (∫ B : C(ℝ, ℝ), Complex.exp (z * (B t - B s : ℝ) - ((t - s : ℝ) : ℂ) * z ^ 2)
      ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))) = 1 := by
  let W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  have hl := Brownian.hasLaw_increment (Brownian.is_two_sided_brownian_brownianLaw 2 0) s t
  simp_rw [sub_eq_add_neg, Complex.exp_add]
  rw [integral_mul_const]
  change complexMGF (fun B : C(ℝ, ℝ) => B t - B s) W z *
    Complex.exp (-(((t - s : ℝ) : ℂ) * z ^ 2)) = 1
  rw [complexMGF_gaussianReal hl, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, zero_add, abs_of_nonneg (sub_nonneg.mpr hst),
    NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (sub_nonneg.mpr hst)]
  push_cast
  ring

private theorem integral_mul_window_terminal_factors (r R : ℝ≥0) (hr : r ≤ R)
    (l m : ℂ) (G : C(Icc (0 : ℝ) ((2 * r : ℝ≥0) : ℝ), ℝ) → ℂ) (hG : Measurable G) :
    (∫ B : C(ℝ, ℝ),
      Complex.exp (-l * (B (-(r : ℝ)) - B (-(R : ℝ)) : ℝ) -
        (((R : ℝ) - r : ℝ) : ℂ) * (-l) ^ 2) *
        G (Brownian.window (-(r : ℝ)) (2 * r) B) *
      Complex.exp (m * (B R - B r : ℝ) - (((R : ℝ) - r : ℝ) : ℂ) * m ^ 2)
      ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))) =
    ∫ B : C(ℝ, ℝ), G (Brownian.window (-(r : ℝ)) (2 * r) B)
      ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
  let W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  let s : Fin 3 → ℝ := ![-(R : ℝ), -(r : ℝ), (r : ℝ)]
  let d : ℝ≥0 := R - r
  let L : Fin 3 → ℝ≥0 := ![d, 2 * r, d]
  have hd : (d : ℝ) = (R : ℝ) - r := NNReal.coe_sub hr
  have he0 : s 0 + L 0 = -(r : ℝ) := by change -(R : ℝ) + d = _; rw [hd]; ring
  have he1 : s 1 + L 1 = (r : ℝ) := by
    change -(r : ℝ) + ((2 * r : ℝ≥0) : ℝ) = (r : ℝ)
    push_cast
    ring
  have he2 : s 2 + L 2 = (R : ℝ) := by change (r : ℝ) + d = _; rw [hd]; ring
  have hdisj : Pairwise fun i j => Disjoint (Ioo (s i) (s i + L i)) (Ioo (s j) (s j + L j)) := by
    have h01 : Disjoint (Ioo (s 0) (s 0 + L 0)) (Ioo (s 1) (s 1 + L 1)) := by
      rw [he0, he1]
      exact Set.disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy.1.le
    have h02 : Disjoint (Ioo (s 0) (s 0 + L 0)) (Ioo (s 2) (s 2 + L 2)) := by
      rw [he0, he2]
      exact Set.disjoint_left.mpr fun _ hx hy =>
        hx.2.not_ge (hy.1.le.trans' ((neg_nonpos.mpr r.coe_nonneg).trans r.coe_nonneg))
    have h12 : Disjoint (Ioo (s 1) (s 1 + L 1)) (Ioo (s 2) (s 2 + L 2)) := by
      rw [he1, he2]
      exact Set.disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy.1.le
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · exact h02
    · exact h01.symm
    · exact (hij rfl).elim
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact (hij rfl).elim
  let End (T : ℝ≥0) : Icc (0 : ℝ) (T : ℝ) := ⟨T, T.coe_nonneg, le_rfl⟩
  let E (z : ℂ) (T : ℝ≥0) (v : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    Complex.exp (z * v (End T) - (T : ℂ) * z ^ 2)
  have hE (z : ℂ) (T : ℝ≥0) : Measurable (E z T) :=
    Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (ContinuousMap.measurable_eval (End T)))).sub measurable_const)
  let F : (i : Fin 3) → C(Icc (0 : ℝ) (L i : ℝ), ℝ) → ℂ :=
    Fin.cases (E (-l) d) (Fin.cases G (Fin.cases (E m d) (fun i => (Fin.elim0 i : False).elim)))
  have hF (i : Fin 3) : Measurable (F i) := by
    fin_cases i
    · exact hE (-l) d
    · exact hG
    · exact hE m d
  let X (i : Fin 3) (B : C(ℝ, ℝ)) := F i (Brownian.window (s i) (L i) B)
  have hW := Brownian.is_two_sided_brownian_brownianLaw 2 0
  have hi := (Brownian.iIndepFun_windows hW 3 s L hdisj).comp F hF
  have hprod := hi.integral_fun_prod_eq_prod_integral
    (μ := W) (X := X) (fun i => ((hF i).comp (Brownian.measurable_window _ _)).aestronglyMeasurable)
  simp only [Fin.prod_univ_three] at hprod
  have hleft (B : C(ℝ, ℝ)) : X 0 B =
      Complex.exp (-l * (B (-(r : ℝ)) - B (-(R : ℝ)) : ℝ) -
        (((R : ℝ) - r : ℝ) : ℂ) * (-l) ^ 2) := by
    change Complex.exp (-l * (B (s 0 + L 0) - B (s 0) : ℝ) - (d : ℂ) * (-l) ^ 2) = _
    rw [he0, show (d : ℂ) = ((d : ℝ) : ℂ) from rfl, hd]
    rfl
  have hright (B : C(ℝ, ℝ)) : X 2 B =
      Complex.exp (m * (B R - B r : ℝ) - (((R : ℝ) - r : ℝ) : ℂ) * m ^ 2) := by
    change Complex.exp (m * (B (s 2 + L 2) - B (s 2) : ℝ) - (d : ℂ) * m ^ 2) = _
    rw [he2, show (d : ℂ) = ((d : ℝ) : ℂ) from rfl, hd]
    rfl
  have hmid (B : C(ℝ, ℝ)) : X 1 B = G (Brownian.window (-(r : ℝ)) (2 * r) B) := rfl
  have hli : (∫ B, X 0 B ∂W) = 1 := by
    simp_rw [hleft]
    rw [show (R : ℝ) - r = -(r : ℝ) - -(R : ℝ) by ring]
    exact integral_window_terminal_factor (neg_le_neg (NNReal.coe_le_coe.mpr hr)) (-l)
  have hri : (∫ B, X 2 B ∂W) = 1 := by
    simp_rw [hright]
    exact integral_window_terminal_factor (NNReal.coe_le_coe.mpr hr) m
  rw [hli, hri, one_mul, mul_one] at hprod
  simpa only [hleft, hmid, hright, mul_assoc] using hprod

private theorem wedge_radius_nonneg_terminal (w : FiniteWedge) : 0 ≤ wedgeRadius w := by
  classical
  unfold wedgeRadius
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- The integrated-anchor formula for a finite wedge with terminal sites anywhere
outside its support at a common radius. -/
theorem wedgeTransform_eq_windowGridWeight_of_le (w : FiniteWedge) (H : C(ℝ, ℝ))
    (hH : ∀ i : w.sites, w.height i = H i) (R : ℝ≥0) (hR : wedgeRadius w ≤ R)
    (lam mu : RightHalfPlane) :
    wedgeTransform w lam mu =
      ((lam : ℂ) + (mu : ℂ))⁻¹ * ∫ B : C(ℝ, ℝ),
        windowExp R lam mu (B (-(R : ℝ))) (B R) (windowGridMaximum H w.sites w.nonempty B)
        ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) := by
  classical
  let r : ℝ≥0 := ⟨wedgeRadius w, wedge_radius_nonneg_terminal w⟩
  let l := (lam : ℂ)
  let m := (mu : ℂ)
  let q := windowGridMaximum H w.sites w.nonempty
  let W := (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
  let I := Icc (0 : ℝ) ((2 * r : ℝ≥0) : ℝ)
  let t (x : ℝ) (hx : x ∈ Icc (-(r : ℝ)) (r : ℝ)) : I := ⟨x + r, by
    constructor
    · linarith [hx.1]
    · push_cast
      linarith [hx.2]⟩
  have hs (x : w.sites) : (x : ℝ) ∈ Icc (-(r : ℝ)) (r : ℝ) := by
    apply abs_le.mp
    change |(x : ℝ)| ≤ wedgeRadius w
    unfold wedgeRadius
    exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem abs x.property))
  have hr0 : -(r : ℝ) ≤ r := (neg_nonpos.mpr r.coe_nonneg).trans r.coe_nonneg
  let read (v : C(I, ℝ)) (x : ℝ) (hx : x ∈ Icc (-(r : ℝ)) (r : ℝ)) :=
    v (t x hx) - v (t 0 ⟨neg_nonpos.mpr r.coe_nonneg, r.coe_nonneg⟩)
  have hmread (x : ℝ) (hx : x ∈ Icc (-(r : ℝ)) (r : ℝ)) :
      Measurable (fun v => read v x hx) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  let P (v : C(I, ℝ)) := ⨆ x : w.sites, H x - read v x (hs x)
  let G (v : C(I, ℝ)) :=
    windowExp r l m (read v (-(r : ℝ)) ⟨le_rfl, hr0⟩) (read v r ⟨hr0, le_rfl⟩) (P v)
  have hP : Measurable P := Measurable.iSup fun x => measurable_const.sub (hmread _ (hs x))
  have hG : Measurable G := by
    have hh (x : ℝ) (hx : x ∈ Icc (-(r : ℝ)) (r : ℝ)) :
        Measurable (fun v => (read v x hx : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hmread x hx)
    exact Complex.continuous_exp.measurable.comp
      ((((measurable_const.mul (hh _ ⟨le_rfl, hr0⟩)).add (measurable_const.mul
        (hh _ ⟨hr0, le_rfl⟩))).sub measurable_const).add
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hP)))
  have hmid : ∀ᵐ B ∂W, G (Brownian.window (-(r : ℝ)) (2 * r) B) =
      windowExp r l m (B (-(r : ℝ))) (B r) (q B) := by
    filter_upwards [(Brownian.is_two_sided_brownian_brownianLaw 2 0).1] with B hB
    have hrx (x : ℝ) (hx : x ∈ Icc (-(r : ℝ)) (r : ℝ)) :
        read (Brownian.window (-(r : ℝ)) (2 * r) B) x hx = B x := by
      change B (-(r : ℝ) + (x + r)) - B (-(r : ℝ)) -
        (B (-(r : ℝ) + (0 + r)) - B (-(r : ℝ))) = B x
      rw [show -(r : ℝ) + (x + r) = x by ring, show -(r : ℝ) + (0 + r) = 0 by ring, hB]
      ring
    have hsip : P (Brownian.window (-(r : ℝ)) (2 * r) B) = q B := by
      let : Nonempty w.sites := w.nonempty.to_subtype
      have hh := isGreatest_windowGridMaximum H w.sites w.nonempty B
      have hset : (fun x => H x - B x) '' (w.sites : Set ℝ) =
          range (fun x : w.sites => H x - B x) := by
        ext y
        exact ⟨fun ⟨x, hx, hy⟩ => ⟨⟨x, hx⟩, hy⟩, fun ⟨x, hy⟩ => ⟨x, x.property, hy⟩⟩
      rw [hset] at hh
      unfold P
      simp_rw [hrx]
      exact hh.isLUB.ciSup_eq
    dsimp only [G]
    rw [hrx _ ⟨le_rfl, hr0⟩, hrx _ ⟨hr0, le_rfl⟩, hsip]
  have hfac := integral_mul_window_terminal_factors r R (show r ≤ R from hR) l m G hG
  rw [integral_congr_ae hmid] at hfac
  have hbig :
      (∫ B : C(ℝ, ℝ), windowExp R l m (B (-(R : ℝ))) (B R) (q B) ∂W) =
        ∫ B : C(ℝ, ℝ),
          Complex.exp (-l * (B (-(r : ℝ)) - B (-(R : ℝ)) : ℝ) -
            (((R : ℝ) - r : ℝ) : ℂ) * (-l) ^ 2) *
            G (Brownian.window (-(r : ℝ)) (2 * r) B) *
          Complex.exp (m * (B R - B r : ℝ) - (((R : ℝ) - r : ℝ) : ℂ) * m ^ 2) ∂W := by
    apply integral_congr_ae
    filter_upwards [hmid] with B hB
    rw [hB, windowExp, windowExp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [wedgeTransform_eq_windowGridWeight w H hH, hbig, hfac]
  rfl

end FPPFluctuations.Landscape.Transition
