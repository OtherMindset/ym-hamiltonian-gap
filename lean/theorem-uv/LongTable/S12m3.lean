/- Reply 30: matching of the cell-wise minimiser `x^♭` on two tori from matching of the fields on the chart. No `sorry`. -/
import LongTable.S12m2
import LongTable.S12i5
import LongTable.S12k8

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)

theorem Ball_eq_cellSet {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (r : ℕ)
    (hr : ∀ j, r ≤ (n' j / N) / 2) (o : Cube.CS n' N) (k : ZP) :
    Ball N r (cellAt N o k) = cellSet N o (boxK r k) := by
  apply Finset.Subset.antisymm (Ball_sub N r hr o k)
  intro c' hc'
  obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hc'
  rw [mem_Ball, cdc_cellAt N o k' k (fun j => by
    simp only [boxK, Fintype.mem_piFinset, Finset.mem_Icc] at hk'
    have := hk' j; have := hr j; omega)]
  refine Finset.sup_le fun j _ => ?_
  simp only [boxK, Fintype.mem_piFinset, Finset.mem_Icc] at hk'
  have := hk' j; omega

theorem hcoerS_of_cz {n' : Tor} [∀ i, NeZero (n' i)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ)
    [∀ i, NeZero (n' i / N)] (S : Finset (Cube.CS n' N)) {Cz : ℝ} (hCz : 0 < Cz)
    (hCoer : ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) → ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x) :
    ∀ y, XSL Lg N S y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y := by
  intro y hy hne
  have h1 := hCoer y hy.1
  have h2 : 0 < ∑ l, ‖y l‖ ^ 2 := by
    obtain ⟨l, hl⟩ : ∃ l, y l ≠ 0 := by
      by_contra h; push_neg at h; exact hne (funext h)
    exact Finset.sum_pos' (fun i _ => by positivity) ⟨l, Finset.mem_univ _, by positivity⟩
  by_contra hle
  push_neg at hle
  nlinarith

variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] (N : ℕ) [∀ i, NeZero (n₁ i / N)]
  [∀ i, NeZero (n₂ i / N)]

/-- the minimiser over `B_r(c)` on the second torus is the push of the one on the first -/
theorem xloc_transfer (R Wc r : ℕ) (hN : 0 < N) (ch : ChartOK R Wc N hN n₁ n₂)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N)
    (hU : ∀ p μ, InCube ((N * Wc : ℕ) : ℤ) p μ → U₁ (cellRoot N o₁ + dsp n₁ p, μ) = U₂ (cellRoot N o₂ + dsp n₂ p, μ))
    (P₁ : Pkg Lg R m g N r U₁) (P₂ : Pkg Lg R m g N r U₂) (k : ZP)
    (hk : ∀ j, (r : ℤ) + 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 - r) :
    xloc Lg R m g U₂ N r (cellAt N o₂ k) =
      Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) (xloc Lg R m g U₁ N r (cellAt N o₁ k)) := by
  have hr₁ : ∀ j, r ≤ (n₁ j / N) / 2 := fun j => by have := ch.hs₁ j; have := hk j; omega
  have hr₂ : ∀ j, r ≤ (n₂ j / N) / 2 := fun j => by have := ch.hs₂ j; have := hk j; omega
  have hK : ∀ k' ∈ boxK r k, ∀ j, 1 ≤ k' j ∧ k' j ≤ (Wc : ℤ) - 2 := by
    intro k' hk' j
    simp only [boxK, Fintype.mem_piFinset, Finset.mem_Icc] at hk'
    have := hk' j; have := hk j; omega
  have e₁ := (P₁.ex (cellAt N o₁ k))
  have s₁ : DirStat Lg R m g U₁ N (cellSet N o₁ (boxK r k)) (xloc Lg R m g U₁ N r (cellAt N o₁ k)) := by
    unfold xloc; rw [dif_pos e₁, ← Ball_eq_cellSet N r hr₁]
    exact Classical.choose_spec e₁
  have t := DirStat_transfer Lg N R Wc hN ch m g U₁ U₂ o₁ o₂ hU (boxK r k) hK _ s₁
  have e₂ := (P₂.ex (cellAt N o₂ k))
  have s₂ : DirStat Lg R m g U₂ N (cellSet N o₂ (boxK r k)) (xloc Lg R m g U₂ N r (cellAt N o₂ k)) := by
    unfold xloc; rw [dif_pos e₂, ← Ball_eq_cellSet N r hr₂]
    exact Classical.choose_spec e₂
  obtain ⟨Cz, hCz, -, hCo⟩ := P₂.cz
  exact DirStat_unique Lg R m g U₂ N _ (hcoerS_of_cz Lg R m U₂ N _ hCz hCo) _ _ s₂ t

/-- `x^♭` matches on the links of the chart whose root cell is `r` cells inside -/
theorem xfl_match (R Wc r : ℕ) (hN : 0 < N) (ch : ChartOK R Wc N hN n₁ n₂)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N)
    (hU : ∀ p μ, InCube ((N * Wc : ℕ) : ℤ) p μ → U₁ (cellRoot N o₁ + dsp n₁ p, μ) = U₂ (cellRoot N o₂ + dsp n₂ p, μ))
    (P₁ : Pkg Lg R m g N r U₁) (P₂ : Pkg Lg R m g N r U₂) (p : ZP) (μ : Fin 3)
    (hp : ∀ j, ((r : ℤ) + 1) * N ≤ p j ∧ p j < ((Wc : ℤ) - 1 - r) * N) :
    xfl Lg R m g U₁ N r (cellRoot N o₁ + dsp n₁ p, μ) = xfl Lg R m g U₂ N r (cellRoot N o₂ + dsp n₂ p, μ) := by
  have hNp : (0 : ℤ) < N := by exact_mod_cast hN
  set k : ZP := fun j => p j / N with hkdef
  have hk : ∀ j, (r : ℤ) + 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 - r := by
    intro j
    have h1 := hp j
    constructor
    · exact (Int.le_ediv_iff_mul_le hNp).2 h1.1
    · have : p j / N < (Wc : ℤ) - 1 - r := (Int.ediv_lt_iff_lt_mul hNp).2 h1.2
      have hkj : k j = p j / N := rfl
      omega
  have c₁ : csS (n := cn n₁ N) N (cellRoot N o₁ + dsp n₁ p) = cellAt N o₁ k := by
    funext j; rw [csS_chart N hN ch.hd₁ o₁ p j]; rfl
  have c₂ : csS (n := cn n₂ N) N (cellRoot N o₂ + dsp n₂ p) = cellAt N o₂ k := by
    funext j; rw [csS_chart N hN ch.hd₂ o₂ p j]; rfl
  have hin : InCube ((N * Wc : ℕ) : ℤ) p μ := by
    refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
    · have := (hp j).1; have : (0:ℤ) ≤ ((r : ℤ) + 1) * N := by positivity
      omega
    · have := (hp j).2; push_cast; nlinarith [Nat.zero_le r]
    · have := (hp μ).2; push_cast; nlinarith [Nat.zero_le r]
  unfold xfl
  simp only [c₁, c₂]
  rw [xloc_transfer Lg N R Wc r hN ch m g U₁ U₂ o₁ o₂ hU P₁ P₂ k hk]
  rw [Ext.push_apply Lg (N * Wc) (W_lt N Wc hN ch.hd₂ ch.hs₂) _ _ _ p μ hin]

end Blk
end Lat3
end UVLean
