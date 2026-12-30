/- Reply 24, job B1 step 2 (part 3): the potential on edge links, and the coarse sums of `Adm`.
No `sorry`. -/
import LongTable.S11a2
import LongTable.Decay5

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}

/-- the points of the edge of direction `μ` -/
def evec (μ : Fin 3) (k : ℕ) : Fin 3 → ℤ := fun i => if i = μ then (k : ℤ) else 0

theorem evec_eq0 (k : ℕ) : evec 0 k = ![(k : ℤ), 0, 0] := by
  funext i; fin_cases i <;> simp [evec]
theorem evec_eq1 (k : ℕ) : evec 1 k = ![0, (k : ℤ), 0] := by
  funext i; fin_cases i <;> simp [evec]
theorem evec_eq2 (k : ℕ) : evec 2 k = ![0, 0, (k : ℤ)] := by
  funext i; fin_cases i <;> simp [evec]

theorem tpot_edge (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (B : Link n' → ℝ) (l : Link n') (hl : isEdge N l) :
    tpot (n := n) N B l.1 + B l =
      ∑ k ∈ Finset.range N, B (embSite N n' (csS (n := n) N l.1) + dsp n' (evec l.2 k), l.2) := by
  obtain ⟨z, μ⟩ := l
  obtain ⟨h1, h2⟩ := hl
  simp only at h1 h2
  have hz := site_vec (n := n) N hN h hn z
  have eb : (fun i => rm N z i) = ![rm N z 0, rm N z 1, rm N z 2] := by
    funext i; fin_cases i <;> rfl
  unfold tpot
  simp only
  generalize embSite N n' (csS (n := n) N z) = q at hz ⊢
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 := by fin_cases μ <;> simp
  rw [Finset.sum_range_succ]
  rcases hμ with rfl | rfl | rfl
  · have e1 : rm (M+1) z 1 = 0 := h1 1 (by decide)
    have e2 : rm (M+1) z 2 = 0 := h1 2 (by decide)
    have e0 : rm (M+1) z 0 = M := by omega
    rw [eb, e1, e2, e0]
    rw [e1, e2, e0] at hz
    have hz2 : z = q + dsp n' ![(M : ℤ), 0, 0] := by simpa using hz
    simp [tp, evec_eq0]
    rw [hz2]
  · have e0 : rm (M+1) z 0 = 0 := h1 0 (by decide)
    have e2 : rm (M+1) z 2 = 0 := h1 2 (by decide)
    have e1 : rm (M+1) z 1 = M := by omega
    rw [eb, e0, e2, e1]
    rw [e0, e2, e1] at hz
    have hz2 : z = q + dsp n' ![0, (M : ℤ), 0] := by simpa using hz
    simp [tp, evec_eq1]
    rw [hz2]
  · have e0 : rm (M+1) z 0 = 0 := h1 0 (by decide)
    have e1 : rm (M+1) z 1 = 0 := h1 1 (by decide)
    have e2 : rm (M+1) z 2 = M := by omega
    rw [eb, e0, e1, e2]
    rw [e0, e1, e2] at hz
    have hz2 : z = q + dsp n' ![0, 0, (M : ℤ)] := by simpa using hz
    simp [tp, evec_eq2]
    rw [hz2]

end Blk
end Lat3
end UVLean
