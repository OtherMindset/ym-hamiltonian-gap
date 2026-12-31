/- Reply 33, `inst`, small layer (part 2): the per-cell coarse gauge gives the fine gauge condition used by `C3_full`,
`B2_grad`.  No `sorry`. -/
import LongTable.S12s1
import LongTable.S11be6
import LongTable.S11bh1
import LongTable.S11aa5
import LongTable.S10a6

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
variable {E : LieEst Lg} {E3 : LieEst3 Lg} {hρ : 1 ≤ Lg.ρ}

/-- **the per-cell gauge hypothesis** (reply 33): for every cell `c` there is a coarse gauge in which all coarse
links of the box of radius `ρ = r + 8` about `c` are within `t` of `1` -/
def CellGauge {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (r : ℕ) (t : ℝ)
    (Vc : Conf (cn n' N) G) : Prop :=
  ∀ c : Cube.CS n' N, ∃ k : Site (cn n' N) → G, ∀ b ∈ boxLinks N c (r + 8), Lg.dist1 (gact k Vc b) ≤ t

theorem good_fine {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N)
    (hd : ∀ i, N ∣ n' i) (h2 : ∀ i, 2 ≤ n' i / N) (R r : ℕ) (hRN : R + 1 ≤ N) (t : ℝ) (ht : 0 ≤ t)
    (Vc : Conf (cn n' N) G) (kc : Cube.CS n' N → Site (cn n' N) → G)
    (hk : ∀ c, ∀ b ∈ boxLinks N c (r + 8), Lg.dist1 (gact (kc c) Vc b) ≤ t)
    (lab : Cube.CS n' N → ℝ) (c : Cube.CS n' N) (l : Link n') (hl' : ∀ c', c' ∉ Sc N lab r c → ¬ linkInClosedCell N c' l)
    (e' : ZP) (he : e' ∈ Bx (R + 1)) (ν : Fin 3) :
    Lg.dist1 (gact (fun z => kc c (csS (n := cn n' N) N z)) (Ucfg N (1 : Link n' → G) Vc) (l.1 + dsp n' e', ν)) ≤ t := by
  have hhn : ∀ i, n' i = N * cn n' N i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hgau : gact (fun z => kc c (csS (n := cn n' N) N z)) (Ucfg N (1 : Link n' → G) Vc) =
      Ucfg N (1 : Link n' → G) (gact (kc c) Vc) :=
    (Ext.Ucfg_one_gauge N hN hhn (fun i => Nat.pos_of_ne_zero (NeZero.ne _)) (kc c) Vc).symm
  rw [hgau, Ucfg_one]
  split_ifs
  · -- the coarse link lies in the box
    have hc1 : csS (n := cn n' N) N l.1 ∈ Sc N lab r c := by
      by_contra hcon
      exact hl' _ hcon (own_link N hN hd l)
    have hc2 : Cube.cdc (csS (n := cn n' N) N l.1) c ≤ r := by
      have := (Finset.mem_filter.1 hc1).1
      exact (mem_Ball N r c _).1 this
    have hfl : l ∈ flS N c (r + 5) := Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    exact hk c _ (G_Gg hN hd h2 R hRN c r l hfl e' he ν)
  · rw [Lg.dist1_one]; exact ht


/-- the constant `δ₀` of `C3_full` -/
noncomputable def delta0C (N r : ℕ) (κ W' : ℝ) (ρ : ℝ) : ℝ :=
  ((2 * Real.sqrt (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
          (8 * Real.pi * ρ * (N : ℝ) ^ 2) ^ 4) * Real.exp (-((r : ℝ) - 3) / W') * (48 * (κ + 1 / (4 * κ)))) *
        Real.sqrt (3 * (2 * ((r + 2) * N) + 1) ^ 3) * (48 * (κ + 1 / (4 * κ))) *
        Real.sqrt (2 * (1 + (36 * (8 * Real.pi * ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (4 * κ / 3)) *
          (48 * (κ + 1 / (4 * κ)))))) *
        (2 * (2 * (r : ℝ) + 4) + 1) ^ 3 *
        (36 * (8 * Real.pi * ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (4 * κ / 3))

/-- the smallness condition on the gauge parameter `t` in `C3_full`/`B2_grad` -/
def TSmall (R N : ℕ) (κ M t E_C ρ : ℝ) : Prop :=
  8 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * ρ * (N : ℝ) ^ 2) ^ 4) *
      (432 * M * ((Cube7.Bx R).card : ℝ) * E_C * (t + 3 * R * t)) ^ 2 * (3 * (2 * ((R : ℝ) + 2) + 1) ^ 3) ^ 2 ≤ 1 / 2

section c3

theorem hC3_Ucfg (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (R : ℕ)
      (m : Fin 3 → Fin 3 → ZP → ℝ) (s : ℝ) (Ns : NumS Lg E E3 hρ R m N s), ∀ (hN2 : 2 ≤ N) (hd : ∀ i, N ∣ n' i)
      (hn4 : ∀ i, 4 ≤ n' i / N) (hR1 : 1 ≤ R) (hRN : R ^ 4 ≤ N) (hRN2 : R + 2 ≤ N) (hn2 : ∀ i, R + 2 ≤ n' i / 2)
      (hnW : ∀ i, Ns.W + R + 1 ≤ n' i) (M : ℝ) (hM0 : 0 ≤ M) (hmM : ∀ I J d, |m I J d| ≤ M)
      (Vc : Conf (cn n' N) G) (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s) (t : ℝ) (ht : 0 ≤ t) (r : ℕ) (hr : 4 ≤ r)
      (hbig : ∀ i, 2 * ((r + 1) * N) ≤ n' i)
      (hk : CellGauge Lg N r t Vc)
      (hsm : TSmall R N Ns.κ M t Ns.E.C Lg.ρ) (W' : ℝ) (hW' : 0 < W') (hW'' : C0 * Ns.κ ^ 2 * Real.log (2 * N) ≤ W')
      (lab : Cube.CS n' N → ℝ) (hlab : Function.Injective lab)
      (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 →
        0 < Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc) y y) (ζ : Fr N n' → Lg.𝔤),
      |Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc) (extZ Lg N (Bmap Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r hcoer ζ))
          (extZ Lg N (Bmap Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r hcoer ζ)) -
        sForm Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r ζ| ≤
        delta0C N r Ns.κ W' Lg.ρ * sForm Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r ζ := by
  obtain ⟨C0, hC0, hB⟩ := C3_full Lg E E3 hρ
  refine ⟨C0, hC0, ?_⟩
  intro n' _ N _ R m s Ns hN2 hd hn4 hR1 hRN hRN2 hn2 hnW M hM0 hmM Vc hs t ht r hr hbig hk hsm W' hW' hW'' lab hlab hcoer ζ
  have hN : 0 < N := by omega
  have hh : ∀ i, n' i = N * cn n' N i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have h2 : ∀ i, 2 ≤ n' i / N := fun i => by have := hn4 i; omega
  choose kc hkc using hk
  have hgood : ∀ c : Cube.CS n' N, ∀ l : Link n', isFree N l → (∀ c', c' ∉ Sc N lab r c → ¬ linkInClosedCell N c' l) →
      ∀ e' ∈ Bx (R + 1), ∀ ν, Lg.dist1 (gact (fun z => kc c (csS (n := cn n' N) N z)) (Ucfg N (1 : Link n' → G) Vc)
        (l.1 + dsp n' e', ν)) ≤ t := by
    intro c l _ hl' e' he ν
    exact good_fine Lg N hN hd h2 R r (by omega) t ht Vc kc hkc lab c l hl' e' he ν
  have key := hB (cn n' N) n' N hN2 hh hn4 R hR1 hRN hRN2 hn2 Ns.κ Ns.hκ m Ns.hm Ns.W Ns.hW1 Ns.hW hnW M hM0 hmM Vc s
    Ns.hs0 hs Ns.hsmall s Ns.hs0 Ns.hs' (fine_plaq_small Lg N hN hh (fun i => Nat.pos_of_ne_zero (NeZero.ne _)) Vc s Ns.hs0 hs)
    (fun c z => kc c (csS (n := cn n' N) N z)) t ht lab hlab r hr hbig hgood hsm W' hW' hW'' hcoer ζ
  have e : ∑ c, Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc) (Ec Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r c (extZ Lg N ζ))
      (Ec Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r c (extZ Lg N ζ)) = sForm Lg R m (Ucfg N (1 : Link n' → G) Vc) N lab r ζ := rfl
  rw [e] at key
  exact key

end c3

end Blk
end Lat3
end UVLean
