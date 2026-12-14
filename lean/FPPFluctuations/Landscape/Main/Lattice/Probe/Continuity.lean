module

public import FPPFluctuations.Frozen.Landscape.Defs.SigmaProbeLength
public import FPPFluctuations.Frozen.Landscape.Defs.SigmaProbeSpacing
public import FPPFluctuations.Frozen.Landscape.Defs.SlopeTilt
public import FPPFluctuations.Frozen.Landscape.Defs.StripProfileIncrement
public import FPPFluctuations.Curvature.Found.Useful.Defs
public import FPPFluctuations.Lattice.Strip.Fields
import FPPFluctuations.Landscape.Main.Lattice.Probe.TwoPoints
import FPPFluctuations.Landscape.Main.Lattice.Taylor.Remainder
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity of the finite-strip probe in its slope, as in ls:860. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice FPPCurvature
open scoped ENNReal NNReal Topology

namespace FPPFluctuations.Landscape.Lattice

private theorem probe_attained_value {N : ℕ+} {p : ℝ} {i : ℤ} {w : Config 1}
    (h : has_tilted_strip_minimum N p i w) :
    (↑(km4ProbeNode N p i w) : EReal) = ⨅ j : ℤ, tiltedStripCost N p i j w := by
  obtain ⟨j, _, x, _, _, hx, hmin⟩ := h
  have heq : (⨅ l : ℤ, tiltedStripCost N p i l w) = (x : EReal) :=
    le_antisymm ((iInf_le _ j).trans_eq hx) (le_iInf hmin)
  rw [km4ProbeNode, heq, EReal.toReal_coe]

private theorem probe_concave_nodes (N : ℕ+) (w : Config 1) (i : ℤ) {a b : ℝ}
    (hab : a < b) (ha : has_tilted_strip_minimum N a i w)
    (hb : has_tilted_strip_minimum N b i w) :
    ConcaveOn ℝ (Icc a b) (fun p => km4ProbeNode N p i w) ∧
      ∀ p ∈ Icc a b, min (km4ProbeNode N a i w) (km4ProbeNode N b i w) ≤
        km4ProbeNode N p i w := by
  let J := {j : ℤ // stripCost 0 (N : ℕ) w i j ≠ ⊤}
  let f (p : ℝ) (j : J) : ℝ :=
    (stripCost 0 (N : ℕ) w i j).toReal - p * ((j : ℤ) - i : ℝ)
  have hfinite (p : ℝ) (j : J) : tiltedStripCost N p i j w = (f p j : EReal) := by
    dsimp only [f]
    rw [tiltedStripCost, EReal.coe_sub, EReal.coe_ennreal_toReal j.2]
  have htop (p : ℝ) (j : ℤ) (hj : stripCost 0 (N : ℕ) w i j = ⊤) :
      tiltedStripCost N p i j w = ⊤ := by
    rw [tiltedStripCost, hj, EReal.coe_ennreal_top, EReal.top_sub_coe]
  have hJ : Nonempty J := by
    obtain ⟨j, γ, _, _, hcost, _, _⟩ := ha
    exact ⟨⟨j, hcost ▸ ENNReal.coe_ne_top⟩⟩
  let L := min (km4ProbeNode N a i w) (km4ProbeNode N b i w)
  have hleft (j : J) : L ≤ f a j := by
    apply (min_le_left _ _).trans
    apply EReal.coe_le_coe_iff.mp
    rw [probe_attained_value ha, ← hfinite]
    exact iInf_le _ _
  have hright (j : J) : L ≤ f b j := by
    apply (min_le_right _ _).trans
    apply EReal.coe_le_coe_iff.mp
    rw [probe_attained_value hb, ← hfinite]
    exact iInf_le _ _
  have haff (p q u v : ℝ) (huv : u + v = 1) (j : J) :
      f (u * p + v * q) j = u * f p j + v * f q j := by
    dsimp only [f]
    linear_combination -(stripCost 0 (N : ℕ) w i j).toReal * huv
  have hlow (p : ℝ) (hp : p ∈ Icc a b) (j : J) : L ≤ f p j := by
    let u := (b - p) / (b - a)
    let v := (p - a) / (b - a)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hab.le)
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hab.le)
    have hne := (sub_pos.mpr hab).ne'
    have huv : u + v = 1 := by dsimp [u, v]; field_simp [hne]; ring
    have hp' : u * a + v * b = p := by dsimp [u, v]; field_simp [hne]; ring
    rw [← hp', haff a b u v huv]
    calc
      L = u * L + v * L := by rw [← add_mul, huv, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hleft j) hu)
        (mul_le_mul_of_nonneg_left (hright j) hv)
  have hbdd (p : ℝ) (hp : p ∈ Icc a b) : BddBelow (range (f p)) :=
    ⟨L, by rintro _ ⟨j, rfl⟩; exact hlow p hp j⟩
  have heq (p : ℝ) (hp : p ∈ Icc a b) : km4ProbeNode N p i w = ⨅ j : J, f p j := by
    let s : EReal := ⨅ j : ℤ, tiltedStripCost N p i j w
    have hs : ((⨅ j : J, f p j : ℝ) : EReal) ≤ s := by
      apply le_iInf
      intro j
      by_cases hj : stripCost 0 (N : ℕ) w i j = ⊤
      · rw [htop p j hj]
        exact le_top
      · rw [hfinite p ⟨j, hj⟩]
        exact EReal.coe_le_coe_iff.mpr (ciInf_le (hbdd p hp) ⟨j, hj⟩)
    have hsj (j : J) : s ≤ (f p j : EReal) := (iInf_le _ j.val).trans_eq (hfinite p j)
    have ⟨j⟩ := hJ
    have hstop : s ≠ ⊤ := ne_of_lt ((hsj j).trans_lt (EReal.coe_lt_top _))
    have hsbot : s ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le hs)
    have hco : (s.toReal : EReal) = s := EReal.coe_toReal hstop hsbot
    change s.toReal = _
    apply le_antisymm
    · exact le_ciInf fun j' => EReal.coe_le_coe_iff.mp (hco.trans_le (hsj j'))
    · exact EReal.coe_le_coe_iff.mp (hs.trans_eq hco.symm)
  refine ⟨⟨convex_Icc a b, ?_⟩, fun p hp => ?_⟩
  · intro p hp q hq u v hu hv huv
    have hpq := (convex_Icc a b) hp hq hu hv huv
    change u • km4ProbeNode N p i w + v • km4ProbeNode N q i w ≤
      km4ProbeNode N (u • p + v • q) i w
    rw [heq p hp, heq q hq, heq _ hpq]
    apply le_ciInf
    intro j
    simp only [smul_eq_mul, haff p q u v huv]
    exact add_le_add (mul_le_mul_of_nonneg_left (ciInf_le (hbdd p hp) j) hu)
      (mul_le_mul_of_nonneg_left (ciInf_le (hbdd q hq) j) hv)
  · rw [heq p hp]
    exact le_ciInf (hlow p hp)

private theorem probe_abs_le_on_symmetric_interval {q d : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc (q - d) (q + d)) f)
    (hlo : ∀ p ∈ Icc (q - d) (q + d), min (f (q - d)) (f (q + d)) ≤ f p)
    {p : ℝ} (hp : p ∈ Icc (q - d) (q + d)) :
    |f p| ≤ 2 * |f q| + |f (q - d)| + |f (q + d)| := by
  have hL : -(|f (q - d)| + |f (q + d)|) ≤ min (f (q - d)) (f (q + d)) := by
    apply le_min
    · linarith only [neg_abs_le (f (q - d)), abs_nonneg (f (q + d))]
    · linarith only [neg_abs_le (f (q + d)), abs_nonneg (f (q - d))]
  have href : 2 * q - p ∈ Icc (q - d) (q + d) :=
    ⟨by linarith only [hp.2], by linarith only [hp.1]⟩
  have hcent := hf.2 hp href (show 0 ≤ (1 : ℝ) / 2 by norm_num)
    (show 0 ≤ (1 : ℝ) / 2 by norm_num) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * (2 * q - p) = q by ring] at hcent
  apply abs_le.mpr
  constructor
  · linarith only [hL.trans (hlo p hp), abs_nonneg (f q)]
  · linarith only [hcent, hL.trans (hlo _ href), le_abs_self (f q)]

/-- At fixed scale, the two attained values vary continuously in expectation with the tilt. -/
theorem km4_probe_continuous
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (_hU : UsefulLaw F) (_hP : IsIIDWeights P F)
    (g : SmoothSlopeCost) (_hg : IsTimeConstant P g.1) (ζ : ProbeExponent) (k : ℕ+) :
    Continuous (fun θ : Slope =>
      ∫ w : stripPairLocus (sigmaProbeLength ζ k) (slopeTilt g θ) (sigmaProbeSpacing k),
        stripProfileIncrement w ∂P.comap Subtype.val) := by
  let N := sigmaProbeLength ζ k
  let j := sigmaProbeSpacing k
  let X (p : ℝ) (w : Config 1) := |km4ProbeNode N p j w - km4ProbeNode N p 0 w|
  have htilt : Continuous (slopeTilt g) := (g.2.continuous_deriv (by norm_num)).comp
    continuous_subtype_val
  have hdomain (v : ℝ) (hv : |v| ≤ 5 / 4) :
      ∀ᵐ w ∂P, w ∈ flatProfileLocus N (deriv (slopeCost g.1) v) :=
    (km4_flat_profile_domain F P _hU _hP g _hg v hv N).2.1
  have hrep (θ : Slope) :
      (∫ w : stripPairLocus N (slopeTilt g θ) j, stripProfileIncrement w ∂P.comap Subtype.val) =
        ∫ w, X (slopeTilt g θ) w ∂P :=
    km4_probe_pair_integral P N (slopeTilt g θ) j
      (hdomain θ ((abs_le.mpr θ.2).trans (by norm_num)))
  have heq : (fun θ : Slope =>
      ∫ w : stripPairLocus N (slopeTilt g θ) j, stripProfileIncrement w ∂P.comap Subtype.val) =
        (fun θ : Slope => ∫ w, X (slopeTilt g θ) w ∂P) := funext hrep
  change Continuous (fun θ : Slope =>
    ∫ w : stripPairLocus N (slopeTilt g θ) j, stripProfileIncrement w ∂P.comap Subtype.val)
  rw [heq]
  apply continuous_iff_continuousAt.mpr
  intro θ
  let q := slopeTilt g θ
  obtain ⟨r, hr, hinv⟩ := (km4_dual_taylor F P _hU _hP g _hg).1
  let d := r / 2
  have hd : 0 < d := half_pos hr
  obtain ⟨v₁, hv₁, _⟩ := hinv θ (q - d) (by
    change |q - d - q| < r
    rw [show q - d - q = -d by ring, abs_neg, abs_of_pos hd]
    exact half_lt_self hr)
  obtain ⟨v₂, hv₂, _⟩ := hinv θ (q + d) (by
    change |q + d - q| < r
    rw [add_sub_cancel_left, abs_of_pos hd]
    exact half_lt_self hr)
  have hv (v : Ioo (-(5 : ℝ) / 4) (5 / 4)) : |(v : ℝ)| ≤ 5 / 4 :=
    abs_le.mpr ⟨by simpa only [neg_div] using v.2.1.le, v.2.2.le⟩
  have hθ : |(θ : ℝ)| ≤ 5 / 4 := (abs_le.mpr θ.2).trans (by norm_num)
  have hfull : ∀ᵐ w ∂P, w ∈ flatProfileLocus N (q - d) ∧ w ∈ flatProfileLocus N (q + d) := by
    have h₁ := hdomain v₁ (hv v₁)
    have h₂ := hdomain v₂ (hv v₂)
    rw [hv₁] at h₁
    rw [hv₂] at h₂
    exact h₁.and h₂
  -- The two enclosing values and the central value give one integrable bound
  -- for all nearby tilts by concavity and reflection about the central tilt.
  let bound (i : ℤ) (w : Config 1) :=
    2 * |km4ProbeNode N q i w| + |km4ProbeNode N (q - d) i w| +
      |km4ProbeNode N (q + d) i w|
  have hbound_integrable (i : ℤ) : Integrable (bound i) P := by
    have hI (v : ℝ) (hv' : |v| ≤ 5 / 4) :=
      km4_probe_integrable_node F P _hU _hP g _hg v hv' N i
    have h₁ := hI v₁ (hv v₁)
    have h₂ := hI v₂ (hv v₂)
    rw [hv₁] at h₁
    rw [hv₂] at h₂
    exact (((hI θ hθ).abs.const_mul 2).add h₁.abs).add h₂.abs
  have hq : q ∈ Ioo (q - d) (q + d) := ⟨by linarith only [hd], by linarith only [hd]⟩
  have hab : q - d < q + d := hq.1.trans hq.2
  have hcont : ContinuousAt (fun p => ∫ w, X p w ∂P) q := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => bound j w + bound 0 w)
    · exact Eventually.of_forall fun p => (continuous_abs.measurable.comp
        ((km4_probe_measurable_node N p j).sub (km4_probe_measurable_node N p 0))).aestronglyMeasurable
    · filter_upwards [mem_of_superset (isOpen_Ioo.mem_nhds hq) Ioo_subset_Icc_self] with p hp
      filter_upwards [hfull] with w hw
      have hnode (i : ℤ) : |km4ProbeNode N p i w| ≤ bound i w := by
        obtain ⟨hc, hl⟩ := probe_concave_nodes N w i hab (hw.1 i) (hw.2 i)
        exact probe_abs_le_on_symmetric_interval hc hl hp
      rw [Real.norm_eq_abs, show |X p w| = X p w from abs_abs _]
      exact (abs_sub _ _).trans (add_le_add (hnode j) (hnode 0))
    · exact (hbound_integrable j).add (hbound_integrable 0)
    · filter_upwards [hfull] with w hw
      have hc (i : ℤ) : ContinuousAt (fun p => km4ProbeNode N p i w) q := by
        have h := (probe_concave_nodes N w i hab (hw.1 i) (hw.2 i)).1
        exact ((h.continuousOn_interior) q (by rwa [interior_Icc])).continuousAt
          (isOpen_interior.mem_nhds (by rwa [interior_Icc]))
      exact ((hc j).sub (hc 0)).abs
  have htiltAt : Tendsto (slopeTilt g) (𝓝 θ) (𝓝 q) := htilt.continuousAt
  exact (show Tendsto (fun p => ∫ w, X p w ∂P) (𝓝 q)
    (𝓝 (∫ w, X q w ∂P)) from hcont).comp htiltAt

end FPPFluctuations.Landscape.Lattice
