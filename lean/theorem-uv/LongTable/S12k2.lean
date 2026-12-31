/- Reply 29, T4/T6: `Σ_c E_c` of matching fields agrees at deep chart links (so `𝔅` is local). No `sorry`. -/
import LongTable.S12j7
import LongTable.S11r1
import LongTable.S11r9
import LongTable.S12j7

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)
variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]

theorem ball_idx (r : ℕ) (hr : ∀ j, r ≤ (n' j / N) / 2) (o : Cube.CS n' N) (c' : Cube.CS n' N) (kv : ZP)
    (h : Cube.cdc c' (cellAt N o kv) ≤ r) :
    ∃ k' : ZP, c' = cellAt N o k' ∧ ∀ j, (k' j - kv j).natAbs ≤ r := by
  have key : cellAt N o (fun j => kv j + ((c' j - cellAt N o kv j).valMinAbs : ℤ)) = c' := by
    funext j
    have h := ZMod.coe_valMinAbs (c' j - cellAt N o kv j)
    simp only [cellAt] at h ⊢
    rw [Int.cast_add, ← add_assoc, h]; ring
  refine ⟨fun j => kv j + ((c' j - cellAt N o kv j).valMinAbs : ℤ), key.symm, fun j => ?_⟩
  have h1 : Cube.cd (n' j / N) (c' j - cellAt N o kv j) ≤ r := by
    have := Finset.le_sup (f := fun j => Cube.cd (n' j / N) (c' j - cellAt N o kv j)) (Finset.mem_univ j)
    exact this.trans h
  have h2 : ((c' j - cellAt N o kv j).valMinAbs).natAbs ≤ r := h1
  simp only [add_sub_cancel_left]
  exact h2

variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (lab : Cube.CS n' N → ℝ) (r : ℕ)

/-- far from the chart cell, `E_c ν` vanishes at a deep chart link -/
theorem Ec_vanish (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
    (Wc : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hr : ∀ j, r ≤ (n' j / N) / 2) (o : Cube.CS n' N)
    (p : ZP) (μ : Fin 3) (hp : ∀ j, (N : ℤ) * (2 * r + 2) ≤ p j ∧ p j ≤ (N : ℤ) * (Wc - 2 * r - 2))
    (c : Cube.CS n' N) (ν : Link n' → Lg.𝔤) (hne : Ec Lg R m U N lab r c ν (lk N o p μ) ≠ 0) :
    ∃ k' : ZP, c = cellAt N o k' ∧ ∀ j, (r : ℤ) + 1 ≤ k' j ∧ k' j ≤ (Wc : ℤ) - 2 - r := by
  obtain ⟨v, hv, -, hvl⟩ := Ec_support Lg R m U N lab r hcoer hN hd c ν _ hne
  rw [mem_Ball] at hv
  rw [lk, linkIn_chart N hN hd] at hvl
  obtain ⟨kv, hkv, hkp⟩ := hvl
  subst hkv
  obtain ⟨k', hk', hk'r⟩ := ball_idx N r hr o c kv (by rw [Cube.cdc_symm]; exact hv)
  refine ⟨k', hk', fun j => ?_⟩
  have a := hkp j; have b := hp j; have c := hk'r j
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have i0 : (0 : ℤ) ≤ (if j = μ then 1 else 0) := by split_ifs <;> omega
  have k1 : (2 * r + 1 : ℤ) ≤ kv j := by
    by_contra hh
    have : kv j ≤ 2 * r := by omega
    nlinarith [a.2, b.1]
  have k2 : kv j ≤ (Wc : ℤ) - 2 * r - 2 := by
    by_contra hh
    have : (Wc : ℤ) - 2 * r - 1 ≤ kv j := by omega
    nlinarith [a.1, b.2]
  omega


section two
variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] [∀ i, NeZero (n₁ i / N)] [∀ i, NeZero (n₂ i / N)]

/-- the cell index box of margin `r` -/
def Kbox (Wc r : ℕ) : Finset ZP := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc ((r : ℤ) + 1) ((Wc : ℤ) - 2 - r))

theorem mem_Kbox (Wc r : ℕ) (k : ZP) : k ∈ Kbox Wc r ↔ ∀ j, (r : ℤ) + 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 - r := by
  simp [Kbox, Fintype.mem_piFinset]

theorem sumEc_chart (Wc : ℕ) (hN : 0 < N) (ch : ChartOK R Wc N hN n₁ n₂)
    (U₁ : Conf n₁ G) (U₂ : Conf n₂ G) (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N)
    (hU : ∀ p μ, InCube ((N * Wc : ℕ) : ℤ) p μ → U₁ (cellRoot N o₁ + dsp n₁ p, μ) = U₂ (cellRoot N o₂ + dsp n₂ p, μ))
    (lab₁ : Cube.CS n₁ N → ℝ) (lab₂ : Cube.CS n₂ N → ℝ) (hlm : LabMatch N Wc o₁ o₂ lab₁ lab₂)
    (hr₁ : ∀ j, r ≤ (n₁ j / N) / 2) (hr₂ : ∀ j, r ≤ (n₂ j / N) / 2)
    (hcoer₁ : ∀ c : Cube.CS n₁ N, ∀ y, XSL Lg N (Sc N lab₁ r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₁ y y)
    (hcoer₂ : ∀ c : Cube.CS n₂ N, ∀ y, XSL Lg N (Sc N lab₂ r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₂ y y)
    (ν₁ : Link n₁ → Lg.𝔤) (ν₂ : Link n₂ → Lg.𝔤)
    (hν : Ext.MatchLink Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) ν₁ ν₂)
    (p : ZP) (μ : Fin 3) (hp : ∀ j, (N : ℤ) * (2 * r + 2) ≤ p j ∧ p j ≤ (N : ℤ) * (Wc - 2 * r - 2)) :
    ∑ c, Ec Lg R m U₂ N lab₂ r c ν₂ (lk N o₂ p μ) = ∑ c, Ec Lg R m U₁ N lab₁ r c ν₁ (lk N o₁ p μ) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hW2 := W_lt N Wc hN ch.hd₂ ch.hs₂
  have hin : InCube ((N * Wc : ℕ) : ℤ) p μ := by
    refine ⟨fun j => ?_, ?_⟩
    · have := hp j
      push_cast
      constructor <;> nlinarith [Nat.zero_le r]
    · have := hp μ
      push_cast
      nlinarith [Nat.zero_le r]
  have hK0 : ∀ k ∈ Kbox Wc r, ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 := fun k hk j => by
    have := (mem_Kbox Wc r k).1 hk j; omega
  have hz₁ : ∑ c, Ec Lg R m U₁ N lab₁ r c ν₁ (lk N o₁ p μ) =
      ∑ c ∈ (Kbox Wc r).image (cellAt N o₁), Ec Lg R m U₁ N lab₁ r c ν₁ (lk N o₁ p μ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
    by_contra hne
    obtain ⟨k', hk', hk'b⟩ := Ec_vanish Lg N R m U₁ lab₁ r (hcoer₁) Wc hN ch.hd₁ hr₁ o₁ p μ hp c ν₁ hne
    exact hc (Finset.mem_image.2 ⟨k', (mem_Kbox Wc r k').2 hk'b, hk'.symm⟩)
  have hz₂ : ∑ c, Ec Lg R m U₂ N lab₂ r c ν₂ (lk N o₂ p μ) =
      ∑ c ∈ (Kbox Wc r).image (cellAt N o₂), Ec Lg R m U₂ N lab₂ r c ν₂ (lk N o₂ p μ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
    by_contra hne
    obtain ⟨k', hk', hk'b⟩ := Ec_vanish Lg N R m U₂ lab₂ r (hcoer₂) Wc hN ch.hd₂ hr₂ o₂ p μ hp c ν₂ hne
    exact hc (Finset.mem_image.2 ⟨k', (mem_Kbox Wc r k').2 hk'b, hk'.symm⟩)
  rw [hz₁, hz₂, Finset.sum_image (cellAt_inj_on N Wc ch.hs₁ o₁ _ hK0),
    Finset.sum_image (cellAt_inj_on N Wc ch.hs₂ o₂ _ hK0)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Ec_match Lg N R Wc r hN ch m U₁ U₂ o₁ o₂ hU lab₁ lab₂ hlm hr₁ hr₂ k ((mem_Kbox Wc r k).1 hk)
    (hcoer₁ _) (hcoer₂ _) ν₁ ν₂ hν]
  exact Ext.push_apply Lg _ hW2 _ _ _ p μ hin

end two

end Blk
end Lat3
end UVLean
