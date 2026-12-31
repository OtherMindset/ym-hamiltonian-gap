/- Reply 33, `inst`, small layer (part 6): `hrtb` for `Ucfg N 1 V_c` from `rt_bound`.  No `sorry`. -/
import LongTable.S12s5
import LongTable.S10h5
import LongTable.S10j1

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

/-- `‖φ‖ ≤ N³` for the plaquette field of `Ucfg N 1 V_c` from `g⁻¹ (πρ/2) s ≤ N³` -/
theorem hphi_Ucfg {n n' : Tor} [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (Vc : Conf n G) (s g : ℝ) (hg : 0 < g) (hs0 : 0 ≤ s)
    (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s) (hs24 : s ≤ 1 / 24)
    (hφ : g⁻¹ * (Real.pi * Lg.ρ / 2 * s) ≤ (N : ℝ) ^ 3) (z : Site n') (I : Fin 3) :
    ‖Ext.phiC Lg g (Ucfg N (1 : Link n' → G) Vc) z I‖ ≤ (N : ℝ) ^ 3 := by
  have hpl := fine_plaq_small Lg N hN h hn Vc s hs0 hs z I
  have hlt : Lg.dist1 (hol (Ucfg N (1 : Link n' → G) Vc) z I) < 1 / 4 := lt_of_le_of_lt hpl (by linarith)
  unfold Ext.phiC
  rw [norm_smul, Fhol_eq Lg hlt]
  have h1 := Log_le_dist Lg _ hlt
  have hρ := Lg.ρ_pos
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg)]
  refine le_trans (mul_le_mul_of_nonneg_left (h1.trans ?_) (inv_pos.2 hg).le) hφ
  exact mul_le_mul_of_nonneg_left hpl (by positivity)


theorem hrtb_Ucfg {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (R : ℕ)
    (m : Fin 3 → Fin 3 → ZP → ℝ) (s : ℝ) (Ns : NumS Lg E E3 hρ R m N s) (r : ℕ)
    (hN16 : 16 ≤ N) (hd : ∀ i, N ∣ n' i) (hn2 : ∀ i, 2 ≤ n' i / N) (hCN : Ns.E.C ≤ N) (hκN : Ns.κ ≤ N)
    (hRN : (R : ℝ) ≤ N) (ω : (CubeLink R → G) → ℝ) (η₀ : ℝ) (hη : 0 ≤ η₀) (hω : ∀ c, |ω c| ≤ η₀)
    (jf : Lg.𝔤 → ℝ) (hj : ∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → |Real.log (jf y)| ≤ ‖y‖ ^ 2)
    (g : ℝ) (hg : 0 < g) (hg40 : g * (N : ℝ) ^ 40 ≤ 1 / 100)
    (hφ : g⁻¹ * (Real.pi * Lg.ρ / 2 * s) ≤ (N : ℝ) ^ 3)
    (Vc : Conf (cn n' N) G) (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s) (y : Fr N n' → Lg.𝔤) (z : Site n') :
    |Ext.rtz Lg N jf m ω g (Ucfg N (1 : Link n' → G) Vc) (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y) z| ≤
      (N : ℝ) ^ 24 * (g + η₀) := by
  have hN : 0 < N := by omega
  have hh : ∀ i, n' i = N * cn n' N i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hn : ∀ i, 0 < cn n' N i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  have hs24 := NumS_s_small Lg R m N hN s Ns
  have hpl := fine_plaq_small Lg N hN hh hn Vc s Ns.hs0 hs
  refine Ext.rt_bound Lg Ns.E Ns.E3 Ns.hρ g hg N hN16 hCN Ns.κ hκN hRN m Ns.hm ω η₀ hη hω jf hj hg40
    (Ucfg N (1 : Link n' → G) Vc) (fun z I => lt_of_le_of_lt (hpl z I) (by linarith))
    (fun z I => hphi_Ucfg Lg N hN hh hn Vc s g hg Ns.hs0 hs hs24 hφ z I) _ ?_ z
  intro l hl
  simp [xfl_free Lg R m g N r _ l hl, extZ_nonfree Lg N y l hl]

end Blk
end Lat3
end UVLean
