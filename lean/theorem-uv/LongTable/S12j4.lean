/- Reply 29, T4: `Ec` and the block form `a_c` depend on the field only through its values on the links owned by `c`;
transfer of `Ec` for fields that match on the chart cube.  No `sorry`. -/
import LongTable.S12j3
import LongTable.S11u10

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
variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] (N : ℕ) [∀ i, NeZero (n₁ i / N)]
  [∀ i, NeZero (n₂ i / N)]

theorem ownVec_match (R Wc : ℕ) (hN : 0 < N) (ch : ChartOK R Wc N hN n₁ n₂)
    (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N)
    (lab₁ : Cube.CS n₁ N → ℝ) (lab₂ : Cube.CS n₂ N → ℝ) (hlm : LabMatch N Wc o₁ o₂ lab₁ lab₂)
    (k : ZP) (hk : ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2)
    (ν₁ : Link n₁ → Lg.𝔤) (ν₂ : Link n₂ → Lg.𝔤)
    (hν : Ext.MatchLink Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) ν₁ ν₂) :
    ownVec Lg N lab₂ (cellAt N o₂ k) ν₂ =
      ownVec Lg N lab₂ (cellAt N o₂ k) (Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) ν₁) := by
  have hW2 := W_lt N Wc hN ch.hd₂ ch.hs₂
  funext l
  unfold ownVec
  by_cases hO : Own N lab₂ (cellAt N o₂ k) l
  · simp only [hO, if_true]
    obtain ⟨p, hp, hl⟩ := own_decode N hN ch.hd₂ lab₂ o₂ Wc ch.hs₂ k hk l hO
    have hN' : (0 : ℤ) < N := by exact_mod_cast hN
    have hin : InCube ((N * Wc : ℕ) : ℤ) p l.2 := by
      refine ⟨fun j => ?_, ?_⟩
      · have a := hp j; have b := hk j
        have i0 : (0 : ℤ) ≤ (if j = l.2 then 1 else 0) := by split_ifs <;> omega
        push_cast
        constructor <;> nlinarith
      · have a := hp l.2; have b := hk l.2
        simp only [if_true] at a
        push_cast
        nlinarith
    rw [hl, lk, Ext.push_apply Lg _ hW2 _ _ _ p l.2 hin]
    exact (hν p l.2 hin).symm
  · simp [hO]

theorem Ec_match (R Wc r : ℕ) (hN : 0 < N) (ch : ChartOK R Wc N hN n₁ n₂)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N)
    (hU : ∀ p μ, InCube ((N * Wc : ℕ) : ℤ) p μ → U₁ (cellRoot N o₁ + dsp n₁ p, μ) = U₂ (cellRoot N o₂ + dsp n₂ p, μ))
    (lab₁ : Cube.CS n₁ N → ℝ) (lab₂ : Cube.CS n₂ N → ℝ) (hlm : LabMatch N Wc o₁ o₂ lab₁ lab₂)
    (hr₁ : ∀ j, r ≤ (n₁ j / N) / 2) (hr₂ : ∀ j, r ≤ (n₂ j / N) / 2)
    (k : ZP) (hk : ∀ j, (r : ℤ) + 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 - r)
    (hc₁ : ∀ y, XSL Lg N (Sc N lab₁ r (cellAt N o₁ k)) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₁ y y)
    (hc₂ : ∀ y, XSL Lg N (Sc N lab₂ r (cellAt N o₂ k)) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₂ y y)
    (ν₁ : Link n₁ → Lg.𝔤) (ν₂ : Link n₂ → Lg.𝔤)
    (hν : Ext.MatchLink Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) ν₁ ν₂) :
    Ec Lg R m U₂ N lab₂ r (cellAt N o₂ k) ν₂ =
      Ext.push Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) (Ec Lg R m U₁ N lab₁ r (cellAt N o₁ k) ν₁) := by
  have hk' : ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 := fun j => by have := hk j; omega
  rw [← Ec_ownVec Lg R m U₂ N lab₂ r (cellAt N o₂ k) ν₂,
    ownVec_match Lg N R Wc hN ch o₁ o₂ lab₁ lab₂ hlm k hk' ν₁ ν₂ hν,
    Ec_ownVec Lg R m U₂ N lab₂ r (cellAt N o₂ k)]
  exact Ec_push Lg N R Wc r hN ch m U₁ U₂ o₁ o₂ hU lab₁ lab₂ hlm hr₁ hr₂ k hk hc₁ hc₂ ν₁


theorem SuppBox_add {n : Tor} (R W : ℕ) (x0 : Site n) (a b : Link n → Lg.𝔤) (ha : Ext.SuppBox Lg R W x0 a)
    (hb : Ext.SuppBox Lg R W x0 b) : Ext.SuppBox Lg R W x0 (a + b) := by
  intro z μ hne
  by_cases h : a (z, μ) = 0
  · exact hb z μ (fun h' => hne (by simp [h, h']))
  · exact ha z μ h

section one
variable {n' : Tor} [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (lab : Cube.CS n' N → ℝ) (r : ℕ)

theorem Ec_supp (Wc : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hNR : R + 2 ≤ N) (o : Cube.CS n' N)
    (hr : ∀ j, r ≤ (n' j / N) / 2) (k : ZP) (hk : ∀ j, (r : ℤ) + 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 - r)
    (hc : ∀ y, XSL Lg N (Sc N lab r (cellAt N o k)) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
    (ν : Link n' → Lg.𝔤) :
    Ext.SuppBox Lg R (N * Wc) (cellRoot N o) (Ec Lg R m U N lab r (cellAt N o k) ν) := by
  have hs := Ec_stat Lg R m U N lab r (cellAt N o k) hc ν
  have S1 := Sc_eq N r hr o lab k
  rw [S1] at hs
  have hK : ∀ k' ∈ ScIdx (fun k' => lab (cellAt N o k')) r k, ∀ j, 1 ≤ k' j ∧ k' j ≤ (Wc : ℤ) - 2 := by
    intro k' hk' j
    simp only [ScIdx, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hk'
    have := hk'.1 j; have := hk j; omega
  have h1 := XSL_supp Lg N R Wc hN hd hNR o _ hK _ hs.1
  have h2 := ownVec_supp Lg N R Wc hN hd hNR o lab k (fun j => by have := hk j; omega) ν
  have := SuppBox_add Lg R _ _ _ _ h2 h1
  simpa using this

/-- the block form `a_c`, as `Hb` of `E_c` of a field -/
theorem aBlock_eq_Hb (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (c : Cube.CS n' N) (ζ : Fr N n' → Lg.𝔤) :
    aBlock Lg R m U N lab r hN hd hlab c (fun f => ζ f.1) =
      Ext.Hb Lg R m U (Ec Lg R m U N lab r c (extZ Lg N ζ)) (Ec Lg R m U N lab r c (extZ Lg N ζ)) := by
  unfold aBlock
  have h : extZ Lg N (extF Lg N lab hN hd hlab c (fun f => ζ f.1)) = ownVec Lg N lab c (extZ Lg N ζ) := by
    funext l
    simp only [extZ, extF, ownVec, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hf : isFree N l
    · have hown : Own N lab c l ↔ ownerOf N lab hN hd ⟨l, hf⟩ = c := by
        constructor
        · intro ho
          exact (own_unique N lab hlab (ownerOf_own N lab hN hd ⟨l, hf⟩) ho)
        · intro e; rw [← e]; exact ownerOf_own N lab hN hd ⟨l, hf⟩
      by_cases he : ownerOf N lab hN hd ⟨l, hf⟩ = c
      · simp [hf, he, hown.2 he]
      · simp [hf, he, mt hown.1 he]
    · have : ¬ Own N lab c l := fun ho => hf ho.1
      simp [hf, this]
  rw [h, Ec_ownVec]

end one

end Blk
end Lat3
end UVLean
