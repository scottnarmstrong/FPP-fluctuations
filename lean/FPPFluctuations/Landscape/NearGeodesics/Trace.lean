module

public import FPPFluctuations.Landscape.NearGeodesics.LimitMap
public import FPPFluctuations.Landscape.NearGeodesics.Walks
import FPPFluctuations.Landscape.Main.Lattice.Interp.Spatial
import FPPFluctuations.Landscape.NearGeodesics.Measurability
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Every intermediate column is visited. Hence, if all visits are close to the graph of a path,
the set of visits is close to the graph in the Hausdorff distance, and the interpolated first
hits are uniformly close to the path (landscape.tex lines 1131–1132). -/

public section

open Filter Set CurvatureVariance
open scoped Topology

namespace FPPFluctuations.Landscape.NearGeodesics

open FPPFluctuations.Landscape.Lattice

/-- The time of a column differs from its affine time on `[s, t]` by the errors at the ends. -/
private theorem affine_time_close {N a b s t r ρ : ℝ} (hN : 0 < N) (hst : s < t)
    (hr : r ∈ Icc s t) (ha : |a / N - s| ≤ ρ) (hb : |b / N - t| ≤ ρ) :
    |(a - s * ((b - a) / (t - s)) + (b - a) / (t - s) * r) / N - r| ≤ ρ := by
  have hd : 0 < t - s := sub_pos.2 hst
  have h₁ : 0 ≤ (t - r) / (t - s) := div_nonneg (sub_nonneg.2 hr.2) hd.le
  have h₂ : 0 ≤ (r - s) / (t - s) := div_nonneg (sub_nonneg.2 hr.1) hd.le
  have he : (a - s * ((b - a) / (t - s)) + (b - a) / (t - s) * r) / N - r =
      (t - r) / (t - s) * (a / N - s) + (r - s) / (t - s) * (b / N - t) := by
    field_simp
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₂]
  have h₃ := mul_le_mul_of_nonneg_left ha h₁
  have h₄ := mul_le_mul_of_nonneg_left hb h₂
  have h₅ : (t - r) / (t - s) * ρ + (r - s) / (t - s) * ρ = ρ := by
    field_simp
    ring
  linarith only [h₃, h₄, h₅]

variable {n : ℕ+} {θ : Slope} {U : LatticeUnits} {w : Config 1} {u v : Vertex 1} {ε s t ρ η : ℝ}
  {π : ℝ → ℝ}

/-- A visit on a column whose time is close to `r` is close to the path at `r`. -/
private theorem visit_value_close {z : Vertex 1} {r : ℝ} (hr : r ∈ Icc s t)
    (hmod : ∀ r ∈ Icc s t, ∀ r' ∈ Icc s t, |r - r'| ≤ 3 * ρ → |π r - π r'| ≤ η / 2)
    (hρη : ρ ≤ η / 2)
    (hz : ∃ r ∈ Icc s t, dist (latticeCoordinates n θ U z) (π r, r) ≤ ρ)
    (htime : |(z.1 : ℝ) / (n : ℕ) - r| ≤ 2 * ρ) :
    |(latticeCoordinates n θ U z).1 - π r| ≤ η := by
  obtain ⟨r', hr', hd⟩ := hz
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hd
  have h₂ : |(z.1 : ℝ) / (n : ℕ) - r'| ≤ ρ := hd.2
  have h₃ : |r' - r| ≤ 3 * ρ := by
    have := abs_sub_le r' ((z.1 : ℝ) / (n : ℕ)) r
    rw [abs_sub_comm r' ((z.1 : ℝ) / (n : ℕ))] at this
    linarith only [this, h₂, htime]
  have h₄ := abs_sub_le (latticeCoordinates n θ U z).1 (π r') (π r)
  linarith only [h₄, hd.1, hmod r' hr' r hr h₃, hρη]

/-- The interpolated first hits are uniformly close to the path. -/
theorem dist_walkColumnTrace_le (hst : s < t) (f : C(Icc s t, ℝ)) (hf : ∀ r : Icc s t, f r = π r)
    (hη : 0 ≤ η) (hρη : ρ ≤ η / 2)
    (hmod : ∀ r ∈ Icc s t, ∀ r' ∈ Icc s t, |r - r'| ≤ 3 * ρ → |π r - π r'| ≤ η / 2)
    {p : (latticeGraph 1).Walk u v} (huv : u.1 < v.1)
    (hp : ∀ z ∈ p.support, ∃ r ∈ Icc s t, dist (latticeCoordinates n θ U z) (π r, r) ≤ ρ)
    (hn : 1 / ((n : ℕ) : ℝ) ≤ ρ) (hus : |(u.1 : ℝ) / (n : ℕ) - s| ≤ ρ)
    (hvt : |(v.1 : ℝ) / (n : ℕ) - t| ≤ ρ) :
    dist (walkColumnTrace n θ U p s t) f ≤ η := by
  have hN : 0 < ((n : ℕ) : ℝ) := by positivity
  rw [ContinuousMap.dist_le hη]
  intro r
  rw [Real.dist_eq, hf r]
  let A : ℝ := ((v.1 : ℝ) - u.1) / (t - s)
  let X : ℝ := (u.1 : ℝ) - s * A + A * r
  let h : ℤ → ℝ := fun m => (p.support.find? (fun z => decide (z.1 = m))).elim 0
    (fun z => (latticeCoordinates n θ U z).1)
  have hA : 0 < A := div_pos (sub_pos.2 (Int.cast_lt.2 huv)) (sub_pos.2 hst)
  have hXu : (u.1 : ℝ) ≤ X := by
    have := mul_nonneg hA.le (sub_nonneg.2 r.2.1)
    dsimp only [X]
    linarith only [this]
  have hXv : X ≤ (v.1 : ℝ) := by
    have h₁ := mul_nonneg hA.le (sub_nonneg.2 r.2.2)
    have h₂ : A * (t - s) = (v.1 : ℝ) - u.1 := div_mul_cancel₀ _ (sub_pos.2 hst).ne'
    dsimp only [X]
    linarith only [h₁, h₂]
  have hXr : |X / (n : ℕ) - r| ≤ ρ := affine_time_close hN hst r.2 hus hvt
  have hval : walkColumnTrace n θ U p s t r =
      ∑ m ∈ km4GridCell X, linearGridWeight m X * h m := by
    change (∑ᶠ m : ℤ, linearGridWeight m X * h m) = _
    exact finsum_eq_sum_of_support_subset _
      (fun m hm => km4_grid_weight_support (left_ne_zero_of_mul hm))
  have hterm (m : ℤ) (hm : m ∈ km4GridCell X) :
      linearGridWeight m X * |h m - π r| ≤ linearGridWeight m X * η := by
    have hw₀ : 0 ≤ linearGridWeight m X := le_max_left 0 _
    by_cases hw : linearGridWeight m X = 0
    · rw [hw, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hw₀
    have hdist : |X - m| < 1 := by
      by_contra hcon
      exact hw (max_eq_left (by linarith only [not_lt.1 hcon]))
    obtain ⟨hd₁, hd₂⟩ := abs_lt.1 hdist
    have hum : u.1 ≤ m := by
      have : (u.1 : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith only [hd₂, hXu]
      have := Int.cast_lt.1 this
      omega
    have hmv : m ≤ v.1 := by
      have : (m : ℝ) < ((v.1 + 1 : ℤ) : ℝ) := by push_cast; linarith only [hd₁, hXv]
      have := Int.cast_lt.1 this
      omega
    obtain ⟨z₀, hz₀, hz₀m⟩ := exists_mem_support_column p hum hmv
    have hsome : (p.support.find? (fun z => decide (z.1 = m))).isSome := by
      rw [List.find?_isSome]
      exact ⟨z₀, hz₀, by simpa using hz₀m⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hsome
    have hzm : z.1 = m := by simpa using List.find?_some hz
    have hhm : h m = (latticeCoordinates n θ U z).1 := by
      dsimp only [h]
      rw [hz]
      rfl
    rw [hhm]
    refine visit_value_close r.2 hmod hρη (hp z (List.mem_of_find?_eq_some hz)) ?_
    rw [hzm]
    have h₁ : |(m : ℝ) / (n : ℕ) - X / (n : ℕ)| ≤ ρ := by
      rw [← sub_div, abs_div, abs_of_pos hN, abs_sub_comm]
      exact (div_le_div_of_nonneg_right hdist.le hN.le).trans hn
    have h₂ := abs_sub_le ((m : ℝ) / (n : ℕ)) (X / (n : ℕ)) r
    linarith only [h₁, h₂, hXr]
  rw [hval]
  calc
    _ = |∑ m ∈ km4GridCell X, linearGridWeight m X * (h m - π r)| := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, km4_grid_weight_sum, one_mul]
    _ ≤ ∑ m ∈ km4GridCell X, linearGridWeight m X * η := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      rw [abs_mul, abs_of_nonneg (show 0 ≤ linearGridWeight m X from le_max_left 0 _)]
      exact hterm m hm
    _ = η := by rw [← Finset.sum_mul, km4_grid_weight_sum, one_mul]

/-- The near-geodesic set is close to the graph of the path in the Hausdorff distance. -/
theorem dist_nearGeodesicSet_le (hst : s < t) (f : C(Icc s t, ℝ)) (hf : ∀ r : Icc s t, f r = π r)
    (hη : 0 ≤ η) (hρη : ρ ≤ η / 2)
    (hmod : ∀ r ∈ Icc s t, ∀ r' ∈ Icc s t, |r - r'| ≤ 3 * ρ → |π r - π r'| ≤ η / 2)
    (huv : u.1 < v.1) (hfin : (nearVisits n U w u v ε).Finite)
    (hex : ∃ p : (latticeGraph 1).Walk u v, IsNearGeodesic n U w ε p)
    (hp : ∀ z ∈ nearVisits n U w u v ε,
      ∃ r ∈ Icc s t, dist (latticeCoordinates n θ U z) (π r, r) ≤ ρ)
    (hn : 1 / ((n : ℕ) : ℝ) ≤ ρ) (hus : |(u.1 : ℝ) / (n : ℕ) - s| ≤ ρ)
    (hvt : |(v.1 : ℝ) / (n : ℕ) - t| ≤ ρ) :
    dist (nearGeodesicSet n θ U w u v ε) (pathGraph hst.le f) ≤ η := by
  have hN : 0 < ((n : ℕ) : ℝ) := by positivity
  have hρ₀ : 0 ≤ ρ := (abs_nonneg _).trans hus
  obtain ⟨p, hpn⟩ := hex
  rw [TopologicalSpace.NonemptyCompacts.dist_eq,
    coe_nearGeodesicSet n θ U w u v ε hfin ⟨u, p, hpn, p.start_mem_support⟩, coe_pathGraph]
  refine Metric.hausdorffDist_le_of_mem_dist hη ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, hr, hd⟩ := hp z hz
    refine ⟨_, mem_range_self ⟨r, hr⟩, ?_⟩
    dsimp only
    rw [hf ⟨r, hr⟩]
    linarith only [hd, hρη, hρ₀]
  · rintro _ ⟨r, rfl⟩
    let m : ℤ := max u.1 (min v.1 ⌊((n : ℕ) : ℝ) * r⌋)
    have hm : |(m : ℝ) / (n : ℕ) - r| ≤ ρ := by
      have hfl := Int.floor_le (((n : ℕ) : ℝ) * r)
      have hfu := Int.lt_floor_add_one (((n : ℕ) : ℝ) * r)
      have hu₁ := abs_le.1 hus
      have hv₁ := abs_le.1 hvt
      have hnρ : 1 ≤ ρ * (n : ℕ) := (div_le_iff₀ hN).1 hn
      have hu₂ : (u.1 : ℝ) ≤ (r + ρ) * (n : ℕ) := (div_le_iff₀ hN).1 (by linarith [r.2.1])
      have hv₂ : (r - ρ) * (n : ℕ) ≤ (v.1 : ℝ) := (le_div_iff₀ hN).1 (by linarith [r.2.2])
      have hmc : (m : ℝ) = max (u.1 : ℝ) (min (v.1 : ℝ) (⌊((n : ℕ) : ℝ) * r⌋ : ℝ)) := by
        dsimp only [m]
        push_cast
        rfl
      rw [abs_le]
      constructor
      · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hN, hmc]
        refine le_max_of_le_right (le_min hv₂ ?_)
        linarith only [hfu, hnρ]
      · rw [sub_le_iff_le_add', div_le_iff₀ hN, hmc]
        refine max_le hu₂ ((min_le_right _ _).trans ?_)
        linarith only [hfl, hnρ]
    obtain ⟨z, hz, hzm⟩ := exists_mem_support_column p (m := m) (le_max_left _ _)
      (max_le huv.le (min_le_left _ _))
    have hz' : z ∈ nearVisits n U w u v ε := ⟨p, hpn, hz⟩
    refine ⟨_, mem_image_of_mem _ hz', ?_⟩
    dsimp only
    rw [hf r, dist_comm, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le (visit_value_close r.2 hmod hρη (hp z hz') ?_) ?_
    · rw [hzm]
      linarith only [hm, hρ₀]
    · change |(z.1 : ℝ) / (n : ℕ) - r| ≤ η
      rw [hzm]
      linarith only [hm, hρη, hρ₀]

end FPPFluctuations.Landscape.NearGeodesics

end
