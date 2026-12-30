/- Reply 29, B3 (hypotheses of `B3_final`), part 2: `Σ‖x‖² ≤ X2` for the Dirichlet minimiser on `B_r(c0)`, from `Hb_le_qbb`,
locality of `L0 x`, the holonomy of `Ucfg N 1 V` and coercivity. No `sorry`. -/
import LongTable.S11bi1
import LongTable.S11bh4

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

theorem shift_eq_dsp {n : Tor} (μ : Fin 3) (z : Site n) :
    shift μ z = z + dsp n (fun i => if i = μ then 1 else 0) := by
  funext i
  rw [shift_coord]
  by_cases h : i = μ <;> simp [dsp, h]

theorem cdc_shift_root (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h2 : ∀ i, 2 ≤ n' i / N)
    (μ : Fin 3) (z : Site n') :
    Cube.cdc (csS (n := cn n' N) N (shift μ z)) (csS (n := cn n' N) N z) ≤ 1 := by
  rw [shift_eq_dsp]
  exact cdc_csS_dsp N hN hd h2 z _ (fun i => by
    by_cases h : i = μ <;> simp [h] <;> omega)

theorem xsupp_cell (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (r : ℕ) (c0 : CS n' N)
    (x : Link n' → Lg.𝔤) (hx : XSL Lg N (Ball N r c0) x) (l : Link n') (hl : x l ≠ 0) :
    Cube.cdc (csS (n := cn n' N) N l.1) c0 ≤ r := by
  by_contra hc
  have hn : csS (n := cn n' N) N l.1 ∉ Ball N r c0 := fun h => hc ((mem_Ball N r c0 _).1 h)
  exact hl (hx.2 _ hn l (own_link N hN hd l))

theorem L0_cell (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h2 : ∀ i, 2 ≤ n' i / N)
    (r : ℕ) (c0 : CS n' N) (U : Conf n' G) (x : Link n' → Lg.𝔤) (hx : XSL Lg N (Ball N r c0) x)
    (z : Site n') (I : Fin 3) (hz : Ext.L0 Lg U x z I ≠ 0) :
    Cube.cdc (csS (n := cn n' N) N z) c0 ≤ r + 1 := by
  have hs := xsupp_cell Lg N hN hd r c0 x hx
  have k1 := cdc_shift_root N hN hd h2 (planeDirs I).1 z
  have k2 := cdc_shift_root N hN hd h2 (planeDirs I).2 z
  have t1 := Cube.cdc_tri (csS (n := cn n' N) N z) (csS (n := cn n' N) N (shift (planeDirs I).1 z)) c0
  have t2 := Cube.cdc_tri (csS (n := cn n' N) N z) (csS (n := cn n' N) N (shift (planeDirs I).2 z)) c0
  have s1 := Cube.cdc_symm (csS (n := cn n' N) N z) (csS (n := cn n' N) N (shift (planeDirs I).1 z))
  have s2 := Cube.cdc_symm (csS (n := cn n' N) N z) (csS (n := cn n' N) N (shift (planeDirs I).2 z))
  by_contra hc
  apply hz
  have a1 : x (z, (planeDirs I).1) = 0 := by
    by_contra h; have := hs _ h; simp only at this; omega
  have a2 : x (z, (planeDirs I).2) = 0 := by
    by_contra h; have := hs _ h; simp only at this; omega
  have a3 : x (shift (planeDirs I).1 z, (planeDirs I).2) = 0 := by
    by_contra h; have := hs _ h; simp only at this; omega
  have a4 : x (shift (planeDirs I).2 z, (planeDirs I).1) = 0 := by
    by_contra h; have := hs _ h; simp only at this; omega
  simp only [Ext.L0]
  rw [a1, a2, a3, a4]; simp

end Blk
end Lat3
end UVLean
