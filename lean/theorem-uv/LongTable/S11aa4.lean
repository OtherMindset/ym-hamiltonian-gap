/- Reply 27, B3 step 1: the trial field `x̃ ∈ 𝓧_univ` with `dT x̃ = dT Ã − dT a^♯`.  No `sorry`. -/
import LongTable.S11aa3
import LongTable.S11aa2
import LongTable.Interp3
import LongTable.S11b3

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

variable {n' : Tor}

theorem flat_trial (N : ℕ) (hN : 1 ≤ N) (hd : ∀ j, N ∣ n' j) (hge : ∀ j, 4 ≤ n' j / N)
    [∀ i, NeZero (n' i / N)] (a : Link (cn n' N) → ℝ) :
    ∃ xt : Link n' → ℝ, XS N Finset.univ xt ∧
      ∀ u, dT xt u = dT (Atil N a) u - dT (asharp N a) u := by
  have hN0 : 0 < N := hN
  have hB : Cube.Adm N Finset.univ Finset.univ (fun l => Atil N a l - asharp N a l) := by
    refine ⟨fun c _ μ s hs hsj => ?_, fun c _ hc => absurd (Finset.mem_univ c) hc⟩
    have h1 := decCell_Atil hN hd hge c a μ s hs hsj
    have h2 := asharp_edge_sum N hN hd hge a c μ s hs hsj
    rw [Finset.sum_sub_distrib, h1, h2]; ring
  obtain ⟨y, hy1, hy2, hy3⟩ := step2 hN0 hd Finset.univ _ hB
  refine ⟨y, ⟨fun l hl => hy1 l ?_, fun c hc => absurd (Finset.mem_univ c) hc⟩, fun u => ?_⟩
  · unfold isFree at hl; push Not at hl
    by_cases ht : isTree N l
    · exact Or.inl ht
    · exact Or.inr (hl ht)
  · rw [hy3 u]; unfold dT; ring

end Blk
end Lat3
end UVLean
