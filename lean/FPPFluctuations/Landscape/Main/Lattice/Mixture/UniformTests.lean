module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-! Uniform convergence of real-valued tests over finite, nonempty fibers,
as used for the length choices in Corollary BM (ls:881, 889). -/

public section

open Filter
open scoped Topology

namespace FPPFluctuations.Landscape.Lattice

/-- If every selection of a test value converges to the same limit, the test
errors tend to zero uniformly over each finite fiber. -/
theorem km4_eventually_uniform_test {A : Type*} (l : Filter A)
    (ι : A → Type*) [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (v : (n : A) → ι n → ℝ) (c : ℝ)
    (h : ∀ f : (n : A) → ι n, Tendsto (fun n => v n (f n)) l (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in l, ∀ i, |v n i - c| < ε := by
  classical
  have hmax : ∀ n, ∃ i : ι n, ∀ j : ι n, |v n j - c| ≤ |v n i - c| := by
    intro n
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (ι n))
        (fun i => |v n i - c|) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose f hf using hmax
  filter_upwards [Metric.tendsto_nhds.mp (h f) ε hε] with n hn
  exact fun i => (hf n i).trans_lt (by simpa only [Real.dist_eq] using hn)

end FPPFluctuations.Landscape.Lattice
