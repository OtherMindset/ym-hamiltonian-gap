/- Reply 29, B3 stage 1: `hA` of the lift from the face curls of `a`: with `A′ = a_e/√N`, `lemma66` (i) gives
`Σ_{u∈cell}(dT Atil a_e)² ≤ 2 Σ_{6 faces}(dC A′)²`. No `sorry`. -/
import LongTable.S11bb5
import LongTable.S11bd3

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem cell_curl_le : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ), 2 ≤ N →
    (∀ j, N ∣ n' j) → (∀ j, 4 ≤ n' j / N) → ∀ (q : CS n' N) (b : CS n' N × Fin 3 → ℝ) (B : ℝ),
    (∀ y : Fin 3 × Bool, |dC (fun p => b p / Real.sqrt N) (gf (q, y))| ≤ B) →
    ∑ u ∈ plaqsOf N q, dT (Atil N b) u ^ 2 ≤ 12 * B ^ 2 := by
  obtain ⟨C0, hC0, H⟩ := lemma66
  refine ⟨C0, hC0, ?_⟩
  intro n' _ N hN2 hd h4 q b B hB
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hR4 : 1 ^ 4 ≤ N := by norm_num; omega
  have h1 := (H n' N hN2 hd h4 1 le_rfl hR4 1 le_rfl ∅ (fun _ _ => 0)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun F => by simp [Decay.dotP, plaqsY]) (fun F => by simp [Decay.dotP, plaqsY])
    (fun p => b p / Real.sqrt N))
  have h2 := h1.2.1 q
  have hb : (fun e => Real.sqrt N * (fun p => b p / Real.sqrt N) e) = b := by
    funext p
    have : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN0).ne'
    field_simp
  rw [hb] at h2
  refine h2.trans ?_
  have : ∑ y : Fin 3 × Bool, dC (fun p => b p / Real.sqrt N) (gf (q, y)) ^ 2 ≤ ∑ y : Fin 3 × Bool, B ^ 2 :=
    Finset.sum_le_sum fun y _ => by
      have := hB y
      exact sq_le_sq' (by linarith [abs_le.1 this]) (by linarith [abs_le.1 this])
  have e : ∑ y : Fin 3 × Bool, B ^ 2 = 6 * B ^ 2 := by simp
  nlinarith

end Blk
end Lat3
end UVLean
