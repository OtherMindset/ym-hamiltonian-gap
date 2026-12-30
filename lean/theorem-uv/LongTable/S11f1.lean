/- Reply 24, job B1 (part f1): all plaquettes are plaquettes of cells. No `sorry`. -/
import LongTable.S11e1
import LongTable.Torus1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

theorem plaqsY_univ {n' : Tor} {N : ℕ} (hN : 0 < N) (hd : ∀ i, N ∣ n' i) [∀ i, NeZero (n' i)]
    [∀ i, NeZero (n' i / N)] (u : Site n' × Fin 3) :
    u ∈ Cube.plaqsY N (Finset.univ : Finset (Cube.CS n' N)) := by
  have h : ∀ i, n' i = N * (cn n' N) i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hn : ∀ i, 0 < (cn n' N) i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨z, I⟩ := u
  unfold Cube.plaqsY
  rw [Finset.mem_biUnion]
  refine ⟨csS (n := cn n' N) N z, Finset.mem_univ _, ?_⟩
  unfold Cube.plaqsOf
  rw [Finset.mem_image]
  refine ⟨(fun i => (rm N z i : ℤ), I), ?_, ?_⟩
  · unfold Cube.bp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_, ?_⟩
    · rw [Cube.mem_Vf]; intro i; have := rm_lt N hN z i; simp only; constructor <;> omega
    · simp only; have := rm_lt N hN z ((planeDirs I).1); omega
    · simp only; have := rm_lt N hN z ((planeDirs I).2); omega
  · have hz := site_decomp (n := cn n' N) N hN h hn z
    refine Prod.ext ?_ rfl
    simp only
    conv_rhs => rw [hz]
    funext i
    simp [Cube.iota, embSite, dsp, rmv]

end Blk
end Lat3
end UVLean
