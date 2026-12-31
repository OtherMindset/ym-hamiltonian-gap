/- Reply 29, T1 (digit dictionary, part 2): `isTree`, `isEdge`, `isFree` and `linkInClosedCell` of chart links. No `sorry`. -/
import LongTable.S12i1
import LongTable.S11p2

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]

/-- tree condition in chart coordinates -/
def treeP (N : ℕ) (p : ZP) (μ : Fin 3) : Prop :=
  (∀ j, μ < j → p j % N = 0) ∧ p μ % N + 1 < N

/-- edge condition in chart coordinates -/
def edgeP (N : ℕ) (p : ZP) (μ : Fin 3) : Prop :=
  (∀ j, j ≠ μ → p j % N = 0) ∧ p μ % N + 1 = N

/-- free condition in chart coordinates -/
def freeP (N : ℕ) (p : ZP) (μ : Fin 3) : Prop := ¬ treeP N p μ ∧ ¬ edgeP N p μ

theorem isTree_chart (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (o : Cube.CS n' N) (p : ZP) (μ : Fin 3) :
    isTree N (cellRoot N o + dsp n' p, μ) ↔ treeP N p μ := by
  have h := fun j => rm_chart N hN hd o p j
  unfold isTree treeP
  constructor
  · rintro ⟨h1, h2⟩
    dsimp only at h1 h2
    refine ⟨fun j hj => ?_, ?_⟩
    · try dsimp only at hj ⊢
      have := h1 j hj; have := h j; omega
    · have := h μ; omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · try dsimp only at hj ⊢
      have := h1 j hj; have := h j; omega
    · have := h μ; dsimp only; omega

theorem isEdge_chart (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (o : Cube.CS n' N) (p : ZP) (μ : Fin 3) :
    isEdge N (cellRoot N o + dsp n' p, μ) ↔ edgeP N p μ := by
  have h := fun j => rm_chart N hN hd o p j
  unfold isEdge edgeP
  constructor
  · rintro ⟨h1, h2⟩
    dsimp only at h1 h2
    refine ⟨fun j hj => ?_, ?_⟩
    · try dsimp only at hj ⊢
      have := h1 j hj; have := h j; omega
    · have := h μ; omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · try dsimp only at hj ⊢
      have := h1 j hj; have := h j; omega
    · have := h μ; dsimp only; omega

theorem isFree_chart (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (o : Cube.CS n' N) (p : ZP) (μ : Fin 3) :
    isFree N (cellRoot N o + dsp n' p, μ) ↔ freeP N p μ := by
  unfold isFree freeP
  rw [isTree_chart N hN hd, isEdge_chart N hN hd]

theorem cellAt_coord (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (o c : Cube.CS n' N) (j : Fin 3) (k : ℤ)
    (hc : c j = o j + ((k : ℤ) : ZMod (n' j / N))) :
    cellRoot N c j = cellRoot N o j + ((N * k : ℤ) : ZMod (n' j)) := by
  have := congrFun (cellRoot_cellAt N hN hd o (fun i => if i = j then k else 0)) j
  simp only [cellRoot, cellAt, Pi.add_apply, dsp, ite_true] at this
  simp only [cellRoot]
  rw [hc]
  convert this using 3

/-- **link in a closed cell, in chart coordinates** -/
theorem linkIn_chart (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (o c : Cube.CS n' N) (p : ZP) (μ : Fin 3) :
    linkInClosedCell N c (cellRoot N o + dsp n' p, μ) ↔
      ∃ k : ZP, c = cellAt N o k ∧ ∀ j, (N : ℤ) * k j ≤ p j ∧ p j + (if j = μ then 1 else 0) ≤ N * k j + N := by
  constructor
  · rintro ⟨κ, hκ, hl⟩
    have per : ∀ j, ∃ kj : ℤ, c j = o j + ((kj : ℤ) : ZMod (n' j / N)) ∧ p j = N * kj + κ j := by
      intro j
      obtain ⟨M, hM⟩ := hd j
      have hM' : n' j / N = M := by rw [hM]; exact Nat.mul_div_cancel_left M hN
      set d : ℤ := ((c j - o j).val : ℤ) with hdd
      have hcd : c j = o j + ((d : ℤ) : ZMod (n' j / N)) := by
        rw [hdd]; simp
      have r1 := cellAt_coord N hN hd o c j d hcd
      have e1 : cellRoot N o j + ((p j : ℤ) : ZMod (n' j)) = (((N * (c j).val + κ j : ℕ)) : ZMod (n' j)) := hl j
      have e2 : cellRoot N c j + ((κ j : ℕ) : ZMod (n' j)) = cellRoot N o j + ((p j : ℤ) : ZMod (n' j)) := by
        rw [e1]; simp [cellRoot]
      rw [r1, add_assoc] at e2
      have e3 : (((N * d + κ j : ℤ)) : ZMod (n' j)) = ((p j : ℤ) : ZMod (n' j)) := by
        have := add_left_cancel e2
        push_cast at this ⊢
        exact this
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e3
      obtain ⟨s, hs⟩ := e3
      refine ⟨d + M * s, ?_, ?_⟩
      · rw [hcd]; push_cast
        have : (M : ZMod (n' j / N)) = 0 := by rw [hM']; exact ZMod.natCast_self _
        simp [this]
      · have hn : (n' j : ℤ) = N * M := by rw [hM]; push_cast; ring
        rw [hn] at hs
        linarith [hs, mul_assoc (N : ℤ) (M : ℤ) s]
    choose k hk1 hk2 using per
    refine ⟨k, funext fun j => ?_, fun j => ?_⟩
    · rw [hk1 j]; rfl
    · have := hκ j; have h2 := hk2 j; dsimp only at this
      rcases eq_or_ne j μ with rfl | hj
      · simp only [ite_true] at this ⊢; constructor <;> omega
      · simp only [hj, ite_false] at this ⊢; constructor <;> omega
  · rintro ⟨k, rfl, hk⟩
    refine ⟨fun j => (p j - N * k j).toNat, fun j => ?_, fun j => ?_⟩
    · have := (hk j); dsimp only
      rcases eq_or_ne j μ with rfl | hj
      · simp only [ite_true] at this ⊢; omega
      · simp only [hj, ite_false] at this ⊢; omega
    · have := hk j
      have r1 := cellAt_coord N hN hd o (cellAt N o k) j (k j) rfl
      simp only [Pi.add_apply]
      rw [show (((N * (cellAt N o k j).val + (p j - N * k j).toNat : ℕ)) : ZMod (n' j)) =
          cellRoot N (cellAt N o k) j + (((p j - N * k j).toNat : ℕ) : ZMod (n' j)) from by simp [cellRoot], r1]
      have : (((p j - N * k j).toNat : ℕ) : ZMod (n' j)) = (((p j - N * k j : ℤ)) : ZMod (n' j)) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [this]; simp only [dsp, cellRoot]; push_cast; ring

end Blk
end Lat3
end UVLean
