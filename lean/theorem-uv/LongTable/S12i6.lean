/- Reply 29, T1: `Own` and `Sc` of chart links/cells agree on two tori under matching order. No `sorry`. -/
import LongTable.S12i5

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] (N : ℕ) [∀ i, NeZero (n₁ i / N)]
  [∀ i, NeZero (n₂ i / N)]

/-- the cell index box `[-1,Wc]³` -/
def IdxBox (Wc : ℕ) (k : ZP) : Prop := ∀ j, -1 ≤ k j ∧ k j ≤ (Wc : ℤ)

/-- matching of the orders on the cell indices of the chart box -/
def LabMatch (Wc : ℕ) (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N) (lab₁ : Cube.CS n₁ N → ℝ) (lab₂ : Cube.CS n₂ N → ℝ) : Prop :=
  ∀ k k' : ZP, IdxBox Wc k → IdxBox Wc k' → (lab₁ (cellAt N o₁ k) < lab₁ (cellAt N o₁ k') ↔ lab₂ (cellAt N o₂ k) < lab₂ (cellAt N o₂ k'))

theorem Own_chart (R Wc : ℕ) (hN : 0 < N) (ch : ChartOK R Wc N hN n₁ n₂) (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N)
    (lab₁ : Cube.CS n₁ N → ℝ) (lab₂ : Cube.CS n₂ N → ℝ) (hlm : LabMatch N Wc o₁ o₂ lab₁ lab₂)
    (k : ZP) (hk : IdxBox Wc k) (p : ZP) (μ : Fin 3) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ (N : ℤ) * Wc) :
    Own N lab₁ (cellAt N o₁ k) (cellRoot N o₁ + dsp n₁ p, μ) ↔ Own N lab₂ (cellAt N o₂ k) (cellRoot N o₂ + dsp n₂ p, μ) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  -- cell indices of cells containing the link
  have rng : ∀ k', (∀ j, (N : ℤ) * k' j ≤ p j ∧ p j + (if j = μ then 1 else 0) ≤ N * k' j + N) → IdxBox Wc k' := by
    intro k' hk'
    exact k_range N R Wc hN hp (fun j => ⟨(hk' j).1, by have := (hk' j).2; split_ifs at this <;> omega⟩)
  have inj1 : ∀ k', IdxBox Wc k' → cellAt N o₁ k = cellAt N o₁ k' → k = k' := fun k' hk' e =>
    cellAt_inj N o₁ k k' (fun j => by
      have a := hk j; have b := hk' j; have c := ch.hs₁ j
      omega) e
  have inj2 : ∀ k', IdxBox Wc k' → cellAt N o₂ k = cellAt N o₂ k' → k = k' := fun k' hk' e =>
    cellAt_inj N o₂ k k' (fun j => by
      have a := hk j; have b := hk' j; have c := ch.hs₂ j
      omega) e
  have free1 : isFree N (cellRoot N o₁ + dsp n₁ p, μ) ↔ isFree N (cellRoot N o₂ + dsp n₂ p, μ) := by
    rw [isFree_chart N hN ch.hd₁, isFree_chart N hN ch.hd₂]
  have in1 : linkInClosedCell N (cellAt N o₁ k) (cellRoot N o₁ + dsp n₁ p, μ) ↔
      (∀ j, (N : ℤ) * k j ≤ p j ∧ p j + (if j = μ then 1 else 0) ≤ N * k j + N) := by
    rw [linkIn_chart N hN ch.hd₁]
    constructor
    · rintro ⟨k', e, h⟩
      have := inj1 k' (rng k' h) e
      rwa [← this] at h
    · intro h; exact ⟨k, rfl, h⟩
  have in2 : linkInClosedCell N (cellAt N o₂ k) (cellRoot N o₂ + dsp n₂ p, μ) ↔
      (∀ j, (N : ℤ) * k j ≤ p j ∧ p j + (if j = μ then 1 else 0) ≤ N * k j + N) := by
    rw [linkIn_chart N hN ch.hd₂]
    constructor
    · rintro ⟨k', e, h⟩
      have := inj2 k' (rng k' h) e
      rwa [← this] at h
    · intro h; exact ⟨k, rfl, h⟩
  unfold Own
  rw [free1, in1, in2]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun H c' hc' => ?_, fun H c' hc' => ?_⟩)
  · obtain ⟨k', rfl, h⟩ := (linkIn_chart N hN ch.hd₂ o₂ c' p μ).1 hc'
    have hk' := rng k' h
    have := H (cellAt N o₁ k') ((linkIn_chart N hN ch.hd₁ o₁ _ p μ).2 ⟨k', rfl, h⟩)
    rw [← not_lt] at this ⊢
    exact fun hlt => this (((hlm k' k hk' hk).2 hlt))
  · obtain ⟨k', rfl, h⟩ := (linkIn_chart N hN ch.hd₁ o₁ c' p μ).1 hc'
    have hk' := rng k' h
    have := H (cellAt N o₂ k') ((linkIn_chart N hN ch.hd₂ o₂ _ p μ).2 ⟨k', rfl, h⟩)
    rw [← not_lt] at this ⊢
    exact fun hlt => this (((hlm k' k hk' hk).1 hlt))

end Blk
end Lat3
end UVLean
