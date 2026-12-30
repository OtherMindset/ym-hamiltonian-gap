/- Reply 24, job B1 step 2 (part 6): **step 2**, every admissible field has the same curl as a field of
`𝓧_S`. No `sorry`. -/
import LongTable.S11b1
import LongTable.Decay3

namespace UVLean
namespace Lat3
namespace Blk

open Cube

theorem step2 {n' : Tor} {N : ℕ} (hN : 0 < N) (hd : ∀ i, N ∣ n' i) [∀ i, NeZero (n' i / N)]
    (S : Finset (Cube.CS n' N)) (B : Link n' → ℝ) (hB : Cube.Adm N Finset.univ S B) :
    ∃ y : Link n' → ℝ, (∀ l, isTree N l ∨ isEdge N l → y l = 0) ∧
      (∀ c, c ∉ S → ∀ l, linkInClosedCell N c l → y l = 0) ∧ ∀ u, dT y u = dT B u := by
  have h : ∀ i, n' i = N * (cn n' N) i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hn : ∀ i, 0 < (cn n' N) i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨fun l => tpot (n := cn n' N) N B l.1 + B l - tpot (n := cn n' N) N B (shift l.2 l.1), ?_, ?_, ?_⟩
  · rintro l (ht | he)
    · simp only
      rw [tpot_tree N hN h hn B l ht]; ring
    · simp only
      have h1 := tpot_edge N hN h hn B l he
      have h2 := adm_edge hB (csS (n := cn n' N) N l.1) l.2
      have h3 : tpot (n := cn n' N) N B (shift l.2 l.1) = 0 := by
        refine tpot_root N B _ (fun i => ?_)
        rw [shift_rm N hN h hn]
        by_cases hi : i = l.2
        · subst hi; have := he.2; simp [this]
        · rw [if_neg hi]; exact he.1 i hi
      rw [h3, h1]; linarith
  · intro c hc l hl
    have hB0 : ∀ l', linkInClosedCell N c l' → B l' = 0 := hB.2 c (Finset.mem_univ _) hc
    obtain ⟨k, hk, hx⟩ := hl
    have hk1 : ∀ i, k i ≤ N := fun i => by have := hk i; omega
    have z1 : tpot (n := cn n' N) N B l.1 = 0 :=
      tpot_cc_zero N hN h hn B c hB0 l.1 k ⟨hk1, hx⟩
    have z2 : tpot (n := cn n' N) N B (shift l.2 l.1) = 0 := by
      refine tpot_cc_zero N hN h hn B c hB0 _ (fun i => k i + (if i = l.2 then 1 else 0)) ⟨hk, fun i => ?_⟩
      unfold shift ee
      rw [Pi.add_apply, hx i]
      by_cases hi : i = l.2
      · subst hi; simp; ring
      · simp [hi]
    simp only
    rw [z1, z2, hB0 l ⟨k, hk, hx⟩]; ring
  · intro u
    have : (fun l : Link n' => tpot (n := cn n' N) N B l.1 + B l - tpot (n := cn n' N) N B (shift l.2 l.1)) =
        addGradT B (fun z => - tpot (n := cn n' N) N B z) := by
      funext l; unfold addGradT; ring
    rw [this]; exact dT_grad B _ u

end Blk
end Lat3
end UVLean
