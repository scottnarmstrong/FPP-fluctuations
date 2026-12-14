module

public import FPPFluctuations.Landscape.Main.Single.Class.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli

/-! Compactness of the spatial Hölder classes in the compact-open topology (ls:249). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace FPPFluctuations.Landscape.Single

private def windowBounds (γ : ℝ) (B : ℤ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (k : ℤ) (z x y : Icc (k : ℝ) (k + 1)),
    |f z| + |f x - f y| / |(x : ℝ) - y| ^ γ ≤ B k

private theorem floor_window (x : ℝ) : x ∈ Icc (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) :=
  ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

private theorem windowBounds_abs {γ : ℝ} {B : ℤ → ℝ} {f : ℝ → ℝ}
    (hf : windowBounds γ B f) (x : ℝ) : |f x| ≤ B ⌊x⌋ := by
  let z : Icc (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) := ⟨x, floor_window x⟩
  simpa only [sub_self, abs_zero, zero_div, add_zero] using hf ⌊x⌋ z z z

private theorem windowBounds_dist {γ : ℝ} {B : ℤ → ℝ} {f : ℝ → ℝ}
    (hf : windowBounds γ B f) (hB : ∀ k, 0 ≤ B k) (k : ℤ) {x y : ℝ}
    (hx : x ∈ Icc (k : ℝ) (k + 1)) (hy : y ∈ Icc (k : ℝ) (k + 1)) :
    dist (f x) (f y) ≤ B k * (dist x y) ^ γ := by
  rw [Real.dist_eq, Real.dist_eq]
  by_cases hxy : x = y
  · subst y
    simpa only [sub_self, abs_zero] using
      mul_nonneg (hB k) (Real.rpow_nonneg (le_refl (0 : ℝ)) γ)
  · apply (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _)).mp
    have h := hf k ⟨x, hx⟩ ⟨x, hx⟩ ⟨y, hy⟩
    exact (le_add_of_nonneg_left (abs_nonneg (f x))).trans h

private theorem eventually_share_window (x : ℝ) :
    ∀ᶠ y in 𝓝 x, ∃ k : ℤ, (k = ⌊x⌋ ∨ k = ⌊x⌋ - 1) ∧
      x ∈ Icc (k : ℝ) (k + 1) ∧ y ∈ Icc (k : ℝ) (k + 1) := by
  let k : ℤ := ⌊x⌋
  have hlo : (k : ℝ) ≤ x := Int.floor_le x
  have hhi : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  rcases hlo.lt_or_eq with hlt | heq
  · filter_upwards [Ioo_mem_nhds hlt hhi] with y hy
    exact ⟨k, Or.inl rfl, ⟨hlo, hhi.le⟩, ⟨hy.1.le, hy.2.le⟩⟩
  · have hleft : ((k - 1 : ℤ) : ℝ) < x := by rw [Int.cast_sub, Int.cast_one, ← heq]; linarith
    have hend : ((k - 1 : ℤ) : ℝ) + 1 = x := by rw [Int.cast_sub, Int.cast_one, sub_add_cancel, heq]
    filter_upwards [Ioo_mem_nhds hleft hhi] with y hy
    by_cases hky : (k : ℝ) ≤ y
    · exact ⟨k, Or.inl rfl, ⟨hlo, hhi.le⟩, ⟨hky, hy.2.le⟩⟩
    · refine ⟨k - 1, Or.inr rfl, ⟨hleft.le, hend.ge⟩, hy.1.le, ?_⟩
      rw [hend, ← heq]
      exact le_of_not_ge hky

private theorem equicontinuous_of_windowBounds {ι : Type*} {F : ι → ℝ → ℝ}
    {γ : ℝ} (hγ : 0 < γ) {B : ℤ → ℝ} (hB : ∀ k, 0 ≤ B k)
    (hF : ∀ i, windowBounds γ B (F i)) : Equicontinuous F := by
  intro x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  let M := max (B ⌊x⌋) (B (⌊x⌋ - 1))
  have hcont : Continuous fun y : ℝ => M * dist x y ^ γ :=
    continuous_const.mul ((Real.continuous_rpow_const hγ.le).comp (continuous_const.dist continuous_id))
  have hsmall : ∀ᶠ y in 𝓝 x, M * dist x y ^ γ < ε :=
    hcont.continuousAt.eventually (gt_mem_nhds (by simpa [Real.zero_rpow hγ.ne'] using hε))
  filter_upwards [eventually_share_window x, hsmall] with y hy hlt i
  obtain ⟨k, hk, hx, hy⟩ := hy
  have hkM : B k ≤ M := by
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact ((windowBounds_dist (hF i) hB k hx hy).trans
    (mul_le_mul_of_nonneg_right hkM (Real.rpow_nonneg dist_nonneg _))).trans_lt hlt

private theorem isClosed_windowBounds (γ : ℝ) (B : ℤ → ℝ) :
    IsClosed {f : ℝ → ℝ | windowBounds γ B f} := by
  rw [show {f : ℝ → ℝ | windowBounds γ B f} =
      ⋂ (k : ℤ), ⋂ (z : Icc (k : ℝ) (k + 1)), ⋂ (x : Icc (k : ℝ) (k + 1)),
        ⋂ (y : Icc (k : ℝ) (k + 1)),
          {f : ℝ → ℝ | |f z| + |f x - f y| / |(x : ℝ) - y| ^ γ ≤ B k} by
    ext f
    simp only [mem_ofPred_eq, mem_iInter, windowBounds]]
  exact isClosed_iInter fun k => isClosed_iInter fun z => isClosed_iInter fun x =>
    isClosed_iInter fun y => isClosed_le
      ((continuous_apply (z : ℝ)).abs.add
        (((continuous_apply (x : ℝ)).sub (continuous_apply (y : ℝ))).abs.div_const _))
      continuous_const

theorem isCompact_single_holderClass (A : Set.Ici (1 : ℝ)) (γ m : ℝ) (hγ : 0 < γ) :
    IsCompact (holderClass A γ m) := by
  let B (k : ℤ) := (A : ℝ) * (1 + |(k : ℝ)|) ^ m
  have hA : 0 ≤ (A : ℝ) := zero_le_one.trans A.property
  have hB (k : ℤ) : 0 ≤ B k :=
    mul_nonneg hA (Real.rpow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _)
  let S : Set (ℝ → ℝ) :=
    {f | (∀ y : ℝ, f y ≤ (A : ℝ) - y ^ 2 / (A : ℝ)) ∧ windowBounds γ B f}
  have hmem (f : C(ℝ, ℝ)) : f ∈ holderClass A γ m ↔ (f : ℝ → ℝ) ∈ S := by
    exact and_congr_right fun _ => forall_congr' fun k =>
      single_holderNorm_le_iff γ k f (B k) (hB k)
  have heq : ContinuousMap.toFun '' holderClass A γ m = S := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (hmem g).mp hg
    · intro hf
      have hcont : Continuous f := by
        have h := equicontinuous_of_windowBounds (F := fun _ : Unit => f) hγ hB
          (fun _ => hf.2)
        exact h.continuous ()
      let g : C(ℝ, ℝ) := ⟨f, hcont⟩
      exact ⟨g, (hmem g).mpr hf, rfl⟩
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · rw [heq]
    have hclosed : IsClosed S := by
      rw [show S = (⋂ y : ℝ, {f : ℝ → ℝ | f y ≤ (A : ℝ) - y ^ 2 / (A : ℝ)}) ∩
          {f : ℝ → ℝ | windowBounds γ B f} by
        ext f
        simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter]]
      exact (isClosed_iInter fun y => isClosed_le (continuous_apply y) continuous_const).inter
        (isClosed_windowBounds γ B)
    refine (isCompact_pi_infinite (fun x : ℝ => isCompact_Icc (a := -B ⌊x⌋) (b := B ⌊x⌋)))
      |>.of_isClosed_subset hclosed ?_
    intro f hf x
    exact abs_le.mp (windowBounds_abs hf.2 x)
  · exact equicontinuous_of_windowBounds hγ hB fun f => ((hmem f).mp f.property).2

end FPPFluctuations.Landscape.Single
