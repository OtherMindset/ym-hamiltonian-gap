/- Reply 29, T3: `E_c` commutes with `push` (uniqueness of the stationary point). No `sorry`. -/
import LongTable.S12i7

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G)

variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] (N : ℕ) [∀ i, NeZero (n₁ i / N)]
  [∀ i, NeZero (n₂ i / N)]

theorem ownVec_supp {n' : Tor} [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)] (R Wc : ℕ) (hN : 0 < N)
    (hd : ∀ i, N ∣ n' i) (hNR : R + 2 ≤ N) (o : Cube.CS n' N) (lab : Cube.CS n' N → ℝ) (k : ZP)
    (hk : ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2) (ζ : Link n' → Lg.𝔤) :
    Ext.SuppBox Lg R (N * Wc) (cellRoot N o) (ownVec Lg N lab (cellAt N o k) ζ) := by
  intro z μ hne
  have hO : Own N lab (cellAt N o k) (z, μ) := by
    by_contra h; apply hne; simp [ownVec, h]
  obtain ⟨κ, hκ, hl⟩ := hO.2.1
  refine ⟨fun j => N * k j + κ j, fun j => ?_, ?_⟩
  · have h1 := hk j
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

theorem Ec_push (R Wc r : ℕ) (hN : 0 < N) (ch : ChartOK R Wc N hN n₁ n₂)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N)
    (hU : ∀ p μ, InCube ((N * Wc : ℕ) : ℤ) p μ → U₁ (cellRoot N o₁ + dsp n₁ p, μ) = U₂ (cellRoot N o₂ + dsp n₂ p, μ))
    (lab₁ : Cube.CS n₁ N → ℝ) (lab₂ : Cube.CS n₂ N → ℝ) (hlm : LabMatch N Wc o₁ o₂ lab₁ lab₂)
    (hr₁ : ∀ j, r ≤ (n₁ j / N) / 2) (hr₂ : ∀ j, r ≤ (n₂ j / N) / 2)
    (k : ZP) (hk : ∀ j, (r : ℤ) + 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 - r)
    (hc₁ : ∀ y, XSL Lg N (Sc N lab₁ r (cellAt N o₁ k)) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₁ y y)
    (hc₂ : ∀ y, XSL Lg N (Sc N lab₂ r (cellAt N o₂ k)) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₂ y y)
    (ζ : Link n₁ → Lg.𝔤) :
    Ec Lg R m U₂ N lab₂ r (cellAt N o₂ k) (Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) ζ) =
      Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) (Ec Lg R m U₁ N lab₁ r (cellAt N o₁ k) ζ) := by
  have hW1 := W_lt N Wc hN ch.hd₁ ch.hs₁
  have hW2 := W_lt N Wc hN ch.hd₂ ch.hs₂
  have hkb : IdxBox Wc k := fun j => ⟨by have := hk j; omega, by have := hk j; omega⟩
  set K := ScIdx (fun k' => lab₁ (cellAt N o₁ k')) r k with hKdef
  have hK : ∀ k' ∈ K, ∀ j, 1 ≤ k' j ∧ k' j ≤ (Wc : ℤ) - 2 := by
    intro k' hk' j
    simp only [hKdef, ScIdx, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hk'
    have := hk'.1 j; have := hk j; omega
  have hK2 : ScIdx (fun k' => lab₂ (cellAt N o₂ k')) r k = K := by
    unfold ScIdx
    refine Finset.filter_congr fun k' hk' => ?_
    simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hk'
    have hkb' : IdxBox Wc k' := fun j => ⟨by have := hk' j; have := hk j; omega, by have := hk' j; have := hk j; omega⟩
    exact (hlm k k' hkb hkb').symm
  have S1 := Sc_eq N r hr₁ o₁ lab₁ k
  have S2 := Sc_eq N r hr₂ o₂ lab₂ k
  rw [hK2] at S2
  have ov := ownVec_push Lg N R Wc hN ch o₁ o₂ lab₁ lab₂ hlm k hkb ζ
  have hs1 := Ec_stat Lg R m U₁ N lab₁ r (cellAt N o₁ k) hc₁ ζ
  have hs2 := Ec_stat Lg R m U₂ N lab₂ r (cellAt N o₂ k) hc₂ (Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) ζ)
  rw [S1] at hs1
  have et := Estat_transfer Lg N R Wc hN ch m U₁ U₂ o₁ o₂ hU K hK _ _
    (ownVec_supp Lg N R Wc hN ch.hd₁ ch.hNR o₁ lab₁ k (fun j => by have := hk j; omega) ζ) hs1
  rw [← ov] at et
  rw [← S2] at et
  have uq := Estat_unique Lg R m U₂ N _ hc₂ _ _ _ hs2 et
  have e1 : Ec Lg R m U₁ N lab₁ r (cellAt N o₁ k) ζ =
      ownVec Lg N lab₁ (cellAt N o₁ k) ζ + (Ec Lg R m U₁ N lab₁ r (cellAt N o₁ k) ζ - ownVec Lg N lab₁ (cellAt N o₁ k) ζ) := by abel
  have e2 : Ec Lg R m U₂ N lab₂ r (cellAt N o₂ k) (Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) ζ) =
      ownVec Lg N lab₂ (cellAt N o₂ k) (Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) ζ) +
        (Ec Lg R m U₂ N lab₂ r (cellAt N o₂ k) (Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) ζ) -
          ownVec Lg N lab₂ (cellAt N o₂ k) (Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) ζ)) := by abel
  rw [e2, uq, ov, ← Ext.push_add Lg _ hW2]
  congr 1; abel

end Blk
end Lat3
end UVLean
