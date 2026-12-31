/- Reply 29, T3 (cells): fields in `𝓧_S` for `S` inside the chart are `SuppBox` fields, and `push` maps `𝓧_S₁` to `𝓧_S₂`.
No `sorry`. -/
import LongTable.S12i3
import LongTable.S12h1

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G)

/-- the cells `o + k`, `k ∈ K` -/
def cellSet {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (o : Cube.CS n' N) (K : Finset ZP) :
    Finset (Cube.CS n' N) := K.image (cellAt N o)

section one

variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]

theorem XSL_supp (R Wc : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hNR : R + 2 ≤ N) (o : Cube.CS n' N) (K : Finset ZP)
    (hK : ∀ k ∈ K, ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2) (x : Link n' → Lg.𝔤)
    (hx : XSL Lg N (cellSet N o K) x) :
    Ext.SuppBox Lg R (N * Wc) (cellRoot N o) x := by
  intro z μ hne
  obtain ⟨c, hc⟩ := cell_exists N hN hd (z, μ)
  have hcS : c ∈ cellSet N o K := by
    by_contra hnot
    exact hne (hx.2 c hnot (z, μ) hc)
  obtain ⟨k, hkK, rfl⟩ := Finset.mem_image.1 hcS
  obtain ⟨κ, hκ, hl⟩ := hc
  refine ⟨fun j => N * k j + κ j, fun j => ?_, ?_⟩
  · have h1 := hK k hkK j
    have h2 := hκ j
    have hN' : (R : ℤ) + 2 ≤ N := by exact_mod_cast hNR
    have h3 : (N : ℤ) * 1 ≤ N * k j := by nlinarith
    have h4 : (N : ℤ) * k j ≤ N * ((Wc : ℤ) - 2) := by nlinarith
    have h5 : (κ j : ℤ) ≤ N := by omega
    push_cast
    constructor <;> nlinarith
  · funext j
    have := hl j
    have r1 := cellAt_coord N hN hd o (cellAt N o k) j (k j) rfl
    simp only at this
    rw [this]
    simp only [Pi.add_apply, dsp]
    rw [show (((N * (cellAt N o k j).val + κ j : ℕ)) : ZMod (n' j)) =
      cellRoot N (cellAt N o k) j + ((κ j : ℕ) : ZMod (n' j)) from by simp [cellRoot], r1]
    push_cast; ring

end one

section two

variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] (N : ℕ) [∀ i, NeZero (n₁ i / N)]
  [∀ i, NeZero (n₂ i / N)]

theorem W_lt {n' : Tor} (Wc : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hside : ∀ j, Wc + 2 ≤ n' j / N) :
    ∀ j, N * Wc < n' j := by
  intro j
  obtain ⟨M, hM⟩ := hd j
  have : n' j / N = M := by rw [hM]; exact Nat.mul_div_cancel_left M hN
  have h := hside j; rw [this] at h
  rw [hM]; exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) hN) le_rfl

/-- range of the cell index of a chart link -/
theorem k_range (R Wc : ℕ) (hN : 0 < N) {p k : ZP} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ (N : ℤ) * Wc)
    (hk : ∀ j, (N : ℤ) * k j ≤ p j ∧ p j ≤ N * k j + N) : ∀ j, -1 ≤ k j ∧ k j ≤ (Wc : ℤ) := by
  intro j
  have hp' := hp j; have hk' := hk j
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  constructor
  · by_contra h
    have : k j ≤ -2 := by omega
    nlinarith
  · by_contra h
    have : (Wc : ℤ) + 1 ≤ k j := by omega
    nlinarith

theorem XSL_push (R Wc : ℕ) (hN : 0 < N) (hd₁ : ∀ i, N ∣ n₁ i) (hd₂ : ∀ i, N ∣ n₂ i)
    (hs₁ : ∀ j, Wc + 2 ≤ n₁ j / N) (hs₂ : ∀ j, Wc + 2 ≤ n₂ j / N) (hNR : R + 2 ≤ N)
    (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N) (K : Finset ZP)
    (hK : ∀ k ∈ K, ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2) (x : Link n₁ → Lg.𝔤)
    (hx : XSL Lg N (cellSet N o₁ K) x) :
    XSL Lg N (cellSet N o₂ K) (Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) x) := by
  have hW2 := W_lt N Wc hN hd₂ hs₂
  constructor
  · intro l hl
    by_cases h : ∃ q : ZP × Fin 3, InCube ((N * Wc : ℕ) : ℤ) q.1 q.2 ∧ (cellRoot N o₂ + dsp n₂ q.1, q.2) = l
    · obtain ⟨⟨q, μ⟩, hq, rfl⟩ := h
      rw [Ext.push_apply Lg _ hW2 _ _ _ q μ hq]
      apply hx.1
      rw [isFree_chart N hN hd₁]
      rw [isFree_chart N hN hd₂] at hl
      exact hl
    · exact Ext.push_zero Lg _ _ _ _ l h
  · intro c hc l hl
    by_cases h : ∃ q : ZP × Fin 3, InCube ((N * Wc : ℕ) : ℤ) q.1 q.2 ∧ (cellRoot N o₂ + dsp n₂ q.1, q.2) = l
    · obtain ⟨⟨q, μ⟩, hq, rfl⟩ := h
      rw [Ext.push_apply Lg _ hW2 _ _ _ q μ hq]
      by_contra hne
      apply hc
      obtain ⟨k, rfl, hk⟩ := (linkIn_chart N hN hd₂ o₂ c q μ).1 hl
      have hl1 : linkInClosedCell N (cellAt N o₁ k) (cellRoot N o₁ + dsp n₁ q, μ) :=
        (linkIn_chart N hN hd₁ o₁ _ q μ).2 ⟨k, rfl, hk⟩
      have hS1 : cellAt N o₁ k ∈ cellSet N o₁ K := by
        by_contra hnot; exact hne (hx.2 _ hnot _ hl1)
      obtain ⟨k', hk'K, e⟩ := Finset.mem_image.1 hS1
      have hq' : ∀ j, 0 ≤ q j ∧ q j ≤ (N : ℤ) * Wc := fun j => by
        have := hq.1 j; push_cast at this; exact this
      have hr := k_range N R Wc hN hq' (fun j => ⟨(hk j).1, by have := (hk j).2; split_ifs at this <;> omega⟩)
      have hkk : k' = k := by
        refine cellAt_inj N o₁ k' k (fun j => ?_) e
        have a := hK k' hk'K j; have b := hr j; have c := hs₁ j
        omega
      subst hkk
      exact Finset.mem_image.2 ⟨k', hk'K, rfl⟩
    · exact Ext.push_zero Lg _ _ _ _ l h

end two

end Blk
end Lat3
end UVLean
