/- Reply 24, job B1 step 2 (part 2): along tree links the potential increases by the link value.
No `sorry`. -/
import LongTable.S11a1

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}

theorem site_vec (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (z : Site n') :
    z = embSite N n' (csS (n := n) N z) + dsp n' ![(rm N z 0 : ℤ), (rm N z 1 : ℤ), (rm N z 2 : ℤ)] := by
  have := site_decomp (n := n) N hN h hn z
  have e : rmv N z = ![(rm N z 0 : ℤ), (rm N z 1 : ℤ), (rm N z 2 : ℤ)] := by
    funext i; fin_cases i <;> simp [rmv]
  rw [e] at this
  exact this

theorem tp_succ0 (B : Link n' → ℝ) (q : Site n') (a0 : ℕ) :
    tp B q ![a0 + 1, 0, 0] = tp B q ![a0, 0, 0] + B (q + dsp n' ![(a0 : ℤ), 0, 0], 0) := by
  unfold tp; simp [Finset.sum_range_succ]

theorem tp_succ1 (B : Link n' → ℝ) (q : Site n') (a0 a1 : ℕ) :
    tp B q ![a0, a1 + 1, 0] = tp B q ![a0, a1, 0] + B (q + dsp n' ![(a0 : ℤ), (a1 : ℤ), 0], 1) := by
  unfold tp; simp [Finset.sum_range_succ]; ring

theorem tp_succ2 (B : Link n' → ℝ) (q : Site n') (a0 a1 a2 : ℕ) :
    tp B q ![a0, a1, a2 + 1] = tp B q ![a0, a1, a2] + B (q + dsp n' ![(a0 : ℤ), (a1 : ℤ), (a2 : ℤ)], 2) := by
  unfold tp; simp [Finset.sum_range_succ]; ring

theorem tpot_tree (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (B : Link n' → ℝ) (l : Link n') (hl : isTree N l) :
    tpot (n := n) N B (shift l.2 l.1) = tpot (n := n) N B l.1 + B l := by
  obtain ⟨z, μ⟩ := l
  obtain ⟨h1, h2⟩ := hl
  simp only at h1 h2
  have hq : csS (n := n) N (shift μ z) = csS (n := n) N z := by
    rw [csS_shift N hN h hn, if_pos h2]
  have hsr := shift_rm N hN h hn μ z
  have hz := site_vec (n := n) N hN h hn z
  have eb : (fun i => rm N z i) = ![rm N z 0, rm N z 1, rm N z 2] := by
    funext i; fin_cases i <;> rfl
  unfold tpot
  simp only
  rw [hq]
  generalize embSite N n' (csS (n := n) N z) = q at hz ⊢
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 := by fin_cases μ <;> simp
  rcases hμ with rfl | rfl | rfl
  · have e1 : rm N z 1 = 0 := h1 1 (by decide)
    have e2 : rm N z 2 = 0 := h1 2 (by decide)
    have ea : (fun i => rm N (shift 0 z) i) = ![rm N z 0 + 1, rm N z 1, rm N z 2] := by
      funext i; fin_cases i <;> simp [hsr, h2]
    have hz' : z = q + dsp n' ![(rm N z 0 : ℤ), 0, 0] := by
      have := hz; rwa [e1, e2] at this
    rw [ea, eb, e1, e2, tp_succ0, ← hz']
  · have e2 : rm N z 2 = 0 := h1 2 (by decide)
    have ea : (fun i => rm N (shift 1 z) i) = ![rm N z 0, rm N z 1 + 1, rm N z 2] := by
      funext i; fin_cases i <;> simp [hsr, h2]
    have hz' : z = q + dsp n' ![(rm N z 0 : ℤ), (rm N z 1 : ℤ), 0] := by
      have := hz; rwa [e2] at this
    rw [ea, eb, e2, tp_succ1, ← hz']
  · have ea : (fun i => rm N (shift 2 z) i) = ![rm N z 0, rm N z 1, rm N z 2 + 1] := by
      funext i; fin_cases i <;> simp [hsr, h2]
    rw [ea, eb, tp_succ2, ← hz]

end Blk
end Lat3
end UVLean
