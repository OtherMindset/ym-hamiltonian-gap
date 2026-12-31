/- Reply 33, `inst`, good layer (part 1): the per-site gauge `hk` of `C5_complete` from the per-cell coarse gauge.
No `sorry`. -/
import LongTable.S12s6
import LongTable.S11x15
import LongTable.S11bh1
import LongTable.S11be3

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)

theorem plaq_link_closed {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N)
    (hd : ∀ i, N ∣ n' i) (q : Site (cn n' N)) (z : ZP) (I : Fin 3) (hz : PlaqIn (N : ℤ) z I) (μ : Fin 3)
    (hμ : μ = (planeDirs I).1 ∨ μ = (planeDirs I).2) :
    linkInClosedCell N q (embSite N n' q + dsp n' z, μ) := by
  have h0 : ∀ i, 0 ≤ z i ∧ z i ≤ N := hz.1
  refine ⟨fun i => (z i).toNat, fun i => ?_, fun i => ?_⟩
  · have := h0 i
    have ha := hz.2.1
    have hb := hz.2.2
    show (z i).toNat + (if i = μ then 1 else 0) ≤ N
    by_cases hi : i = μ
    · rw [if_pos hi]
      subst hi
      rcases hμ with h | h
      · rw [h]; omega
      · rw [h]; omega
    · rw [if_neg hi]; omega
  · simp only [Pi.add_apply, embSite, dsp]
    have := (h0 i).1
    push_cast
    have e : (((z i).toNat : ℕ) : ℤ) = z i := Int.toNat_of_nonneg this
    rw [show (((z i).toNat : ℕ) : ZMod (n' i)) = ((z i : ℤ) : ZMod (n' i)) by rw [← Int.cast_natCast, e]]


theorem hk_cell {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N)
    (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (r : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (Vc : Conf (cn n' N) G) (hcg : CellGauge Lg N r t Vc) :
    ∀ q : Site (cn n' N), ∃ k : Site n' → G, ∀ z I, PlaqIn (N : ℤ) z I →
      Lg.dist1 (gact k (Ucfg N (1 : Link n' → G) Vc) (embSite N n' q + dsp n' z, (planeDirs I).1)) ≤ t ∧
      Lg.dist1 (gact k (Ucfg N (1 : Link n' → G) Vc) (embSite N n' q + dsp n' z, (planeDirs I).2)) ≤ t := by
  intro q
  obtain ⟨kc, hkc⟩ := hcg q
  refine ⟨fun z => kc (csS (n := cn n' N) N z), fun z I hz => ?_⟩
  have hhn : ∀ i, n' i = N * cn n' N i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hgau : gact (fun z => kc (csS (n := cn n' N) N z)) (Ucfg N (1 : Link n' → G) Vc) =
      Ucfg N (1 : Link n' → G) (gact kc Vc) :=
    (Ext.Ucfg_one_gauge N hN hhn (fun i => Nat.pos_of_ne_zero (NeZero.ne _)) kc Vc).symm
  have key : ∀ μ : Fin 3, (μ = (planeDirs I).1 ∨ μ = (planeDirs I).2) →
      Lg.dist1 (gact (fun z => kc (csS (n := cn n' N) N z)) (Ucfg N (1 : Link n' → G) Vc)
        (embSite N n' q + dsp n' z, μ)) ≤ t := by
    intro μ hμ
    rw [hgau, Ucfg_one]
    split_ifs
    · have hcl := csS_closed N hN hd h4 q _ (plaq_link_closed N hN hd q z I hz μ hμ)
      exact hkc _ (mem_boxLinks N q (r + 8) _ (le_trans (Nat.add_le_add_right hcl 1) (by omega)))
    · rw [Lg.dist1_one]; exact ht
  exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩

end Blk
end Lat3
end UVLean
