/- Reply 24, job B1 step 2 (part 4): `Adm` gives zero coarse sums in the form used here. No `sorry`. -/
import LongTable.S11a3

namespace UVLean
namespace Lat3
namespace Blk

/-- the coarse torus as `n = n'/N` -/
abbrev cn (n' : Tor) (N : ℕ) : Tor := fun i => n' i / N

theorem adm_edge {n' : Tor} {N : ℕ} [∀ i, NeZero (n' i / N)] {S : Finset (Cube.CS n' N)} {B : Link n' → ℝ}
    (hB : Cube.Adm N Finset.univ S B) (q : Cube.CS n' N) (μ : Fin 3) :
    ∑ k ∈ Finset.range N, B (embSite N n' (n := cn n' N) q + dsp n' (evec μ k), μ) = 0 := by
  have := hB.1 q (Finset.mem_univ _) μ 0 (by simp [Cube.mem_Vf]) (fun j _ => Or.inl rfl)
  convert this using 2 with k hk
  congr 2
  funext i
  simp only [Pi.add_apply, embSite, dsp, Cube.iota, evec]
  by_cases hi : i = μ
  · subst hi; simp
  · simp [hi, Function.update_of_ne hi]

end Blk
end Lat3
end UVLean
