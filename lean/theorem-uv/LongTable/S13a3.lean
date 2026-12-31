/- Reply 31, item 1:  with positivity and integrability.  No `sorry`. -/
import LongTable.S12s14
import LongTable.S13a2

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

section c9

set_option maxHeartbeats 6400000 in
theorem theoremF_final_pos (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C0 C0' C1 : ℝ, 0 < C0 ∧ 0 < C0' ∧ 0 < C1 ∧
    ∀ (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [NeZero N] [∀ i, NeZero (n' i / N)] (R : ℕ)
      (m : Fin 3 → Fin 3 → ZP → ℝ) (s : ℝ) (Ns : NumS Lg E E3 hρ R m N s) (r k0 ϱ : ℕ) (g : ℝ) (hg : 0 < g)
      (Fm : ℝ) (hFm0 : 0 ≤ Fm) (P : ℝ) (hP : g⁻¹ * Fm ≤ P) (hN16 : 16 ≤ N) (hd : ∀ i, N ∣ n' i) (hRN4 : 4 * R + 4 ≤ N) (hR1 : 1 ≤ R) (hRN : R ^ 4 ≤ N)
      (hn2 : ∀ i, R + 2 ≤ n' i / 2) (hnW : ∀ i, Ns.W + R + 1 ≤ n' i)
      (hϱ : k0 * (2 * r + 4) + 3 * r + 12 ≤ ϱ) (hsϱ : ∀ j, 2 * ϱ + 3 ≤ n' j / N)
      (Ns0 : NumS Lg E E3 hρ R m N (4 * (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s)))
      (hnW0 : ∀ i, Ns0.W + R + 1 ≤ tor0 N ϱ i)
      (M : ℝ) (hM0 : 0 ≤ M) (hmM : ∀ I J d, |m I J d| ≤ M)
      (Vc : Conf (cn n' N) G) (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s)
      (hFv : ∀ z I, ‖Fhol Lg (hol Vc z I)‖ ≤ Fm) (t : ℝ) (ht : 0 ≤ t)
      (hr : 5 ≤ r) (hbig : ∀ i, 2 * ((r + 1) * N) ≤ n' i) (hbox : ∀ i, 2 * (r + 8) < n' i / N)
      (hk : CellGauge Lg N r t Vc)
      (hsm : TSmall R N Ns.κ M t Ns.E.C Lg.ρ)
      (W' : ℝ) (hW' : 0 < W') (hW'' : C0 * Ns.κ ^ 2 * Real.log (2 * N) ≤ W')
      (hW''' : C0' * Ns.κ ^ 2 * Real.log (2 * N) ≤ W')
      (hCN : Ns.E.C ≤ N) (hκN : Ns.κ ≤ N) (hRNr : (R : ℝ) ≤ N)
      (jf : Lg.𝔤 → ℝ) (hjf : ∀ h X, jf (Lg.Ad h X) = jf X) (hjm : Measurable jf)
      (hj : ∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → |Real.log (jf y)| ≤ ‖y‖ ^ 2)
      (ω : (CubeLink R → G) → ℝ) (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (hωm : Measurable ω)
      (η₀ : ℝ) (hη₀ : 0 ≤ η₀) (hωb : ∀ c, |ω c| ≤ η₀) (E2 : LieEst2 Lg)
      (hg40 : g * (N : ℝ) ^ 40 ≤ 1 / 100) (hφ : g⁻¹ * (Real.pi * Lg.ρ / 2 * s) ≤ (N : ℝ) ^ 3)
      (T : ℝ) (hT : 0 ≤ T)
      (hδ : Real.sqrt (((Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
            (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (Fintype.card (Link n') : ℝ)) * CzOf Lg R m N s Ns *
            (1 + delta0C N r Ns.κ W' Lg.ρ)) / 2 + delta0C N r Ns.κ W' Lg.ρ / 2 ≤ 1 / 8)
      (hδ0h : delta0C N r Ns.κ W' Lg.ρ ≤ 1 / 2)
      (hη : (Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) *
          Real.exp (2 * ((Fintype.card (Site n') : ℝ) * ((N : ℝ) ^ 24 * (g + η₀))) + 1 - T / 8) ≤ 1 / 2)
      (hδ1 : (N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀)) ≤ 1 / 10)
      (hb : 3 * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))) * (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2 ≤ 1 / 4)
      (ebar : ℝ)
      (hη' : (Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) *
          Real.exp (2 * ((Fintype.card (Site n') : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) + Real.log 2) + 1 - T / 8) ≤ 1 / 2)
      (hebar : (Real.sqrt (((Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
            (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (Fintype.card (Link n') : ℝ)) * CzOf Lg R m N s Ns *
            (1 + delta0C N r Ns.κ W' Lg.ρ)) / 2 + delta0C N r Ns.κ W' Lg.ρ / 2) * (1 + T) +
          2 * ((Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) *
            Real.exp (2 * ((Fintype.card (Site n') : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) + Real.log 2) + 1 - T / 8)) ≤ ebar)
      (p sC : ℝ) (hp : 0 ≤ p) (hsC0 : 0 ≤ sC) (hsC : (finrank ℝ Lg.𝔤 : ℝ) * sC ^ 2 ≤ (p / 4) ^ 2)
      (hsmall' : 2 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * Ns.E.C * t ≤ 1 / 2)
      (hxN : 2 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * (p / 2 + P) ≤ (N : ℝ) ^ 4)
      (hS : g * (4 * (N : ℝ) ^ 4 + P) ≤ 1 / 100)
      (hcurv : Ns.E.C * g * (4 * (N : ℝ) ^ 4 + P) ^ 2 ≤ p / 2)
      -- the data of `Hpt` (from `B3_complete`)
      (sB : ℝ) (hsB : 2 * (2 * ((r + 8 : ℕ) : ℝ)) * s ≤ sB) (hsB' : sB ≤ 1 / 400)
      (Bh εh : ℝ) (hB0 : 0 ≤ Bh) (hε0 : 0 ≤ εh)
      (hεh : g⁻¹ * ((16 * Ns.E.C + 2 * Ns.E.C * (Real.pi * Lg.ρ / 2)) * sB ^ 2) ≤ εh)
      (hBh : (g⁻¹ * Fm + g⁻¹ * ((16 * Ns.E.C + 2 * Ns.E.C * (Real.pi * Lg.ρ / 2) +
          2 * Ns.E.C * (Real.pi * Lg.ρ / 2)) * sB ^ 2)) / Real.sqrt N ≤ Bh)
      (Wh : ℝ) (hWh : 0 < Wh) (hWC : C1 * Ns.κ ^ 2 * Real.log (2 * N) ≤ Wh)
      (hbigW : (2 * (r : ℝ) + 7) ^ 3 * (3 * ((N : ℝ) + 1) ^ 3) *
          (4 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * (4 * Bh + Real.sqrt N * Bh) + Real.sqrt N * Bh) ^ 2 *
            Real.exp (-(2 * ((r : ℝ) - 1) / Wh)) ≤ Wh ^ 3 * Bh ^ 2)
      (K : ℝ) (hK : 1 ≤ K) (hCK : Ns.E.C ≤ K) (hCzK : CzOf Lg R m N s Ns ≤ K) (hMK : M ≤ K)
      (hBxK : ((Cube7.Bx R).card : ℝ) ≤ K) (hRK : (R : ℝ) ≤ K)
      (hXK : (3 * ((N : ℝ) ^ 3 * (2 * (r : ℝ) + 1) ^ 3)) *
        (CzOf Lg R m N s Ns * (M * (3 * ((Cube7.Bx R).card : ℝ) *
          (((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * Fm)) *
          (((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * Fm))))) ≤ K ^ 2)
      (hAK : (3 * ((N : ℝ) ^ 3 * (2 * ((r + 5 : ℕ) : ℝ) + 1) ^ 3)) * (g⁻¹ * (Real.pi * Lg.ρ / 2 * sB)) ≤ K)
      (hZK : (N : ℝ) ^ 3 * (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 3 ≤ K)
      (hSK : 3 * ((N : ℝ) ^ 3 * (2 * ((r + 5 : ℕ) : ℝ) + 1) ^ 3) ≤ K)
      (hPK : 81 * ((N : ℝ) + 1) ^ 3 ≤ K)
      (hTB : TSmall R N Ns.κ M sB Ns.E.C Lg.ρ)
      (hHB : HptBound N R r Ns.κ Lg.ρ M g Fm Wh Bh εh K sB (CzOf Lg R m N s Ns) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
          (finrank ℝ Lg.𝔤) ≤ (p / 4) ^ 2)
      (hθ : (Real.exp (2 * ebar) - 1 +
        ((Fintype.card (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)) : ℝ) *
          Real.exp (2 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))))) *
          (2 * Real.exp (-(sC ^ 2) / (4 * Ns.κ)))) * Real.exp (2 * ebar)) ≤ 1 / 2),
    GoodPos Lg R m g N r p jf ω (Ucfg N (1 : Link n' → G) Vc) Vc ∧
    ∃ ε : ℝ, |ε| ≤ epsF N r k0
        ((Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
            (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (Fintype.card (Link n') : ℝ))
        (CzOf Lg R m N s Ns) (delta0C N r Ns.κ W' Lg.ρ) T
        ((Fintype.card (Site n') : ℝ) * ((N : ℝ) ^ 24 * (g + η₀))) ((N : ℝ) ^ 24 * (g + η₀))
        (finrank ℝ (Fr N n' → Lg.𝔤)) (Fintype.card (Cube.CS n' N)) +
        2 * ((Real.exp (2 * ebar) - 1 +
        ((Fintype.card (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)) : ℝ) *
          Real.exp (2 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))))) *
          (2 * Real.exp (-(sC ^ 2) / (4 * Ns.κ)))) * Real.exp (2 * ebar))) ∧
      -Real.log (∫ y : Fr N n' → Lg.𝔤, (if xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y ∈
          GsetL (n' := n') Lg N Vc p g then (1 : ℝ) else 0) *
        (Real.exp (-((1 / 2) * Ext.Qf Lg R m g (Ucfg N (1 : Link n' → G) Vc)
            (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g (Ucfg N (1 : Link n' → G) Vc)
            (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y) z)))) =
        (1 / 2) * Ext.Qf Lg R m g (Ucfg N (1 : Link n' → G) Vc) (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r) +
          (Fintype.card (Cube.CS n' N) : ℝ) * cOneK Lg N ϱ R r k0 m jf ω g
            (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s) (by have := Ns.hs0; positivity)
            (SmallFamK_Ucfg Lg N ϱ R m g _ (by have := Ns.hs0; positivity) r Ns0 hnW0) +
          ∑ c : Cube.CS n' N, psiK Lg N ϱ R r k0 m jf ω g (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s)
            (by have := Ns.hs0; positivity)
            (SmallFamK_Ucfg Lg N ϱ R m g _ (by have := Ns.hs0; positivity) r Ns0 hnW0) Vc (cellOut N ϱ c) + ε := by
  obtain ⟨C0, C0', hC0, hC0', hF⟩ := theoremF_Ucfg Lg E E3 hρ
  obtain ⟨C0g, C0g', hC0g, hC0g', hG⟩ := good_Ucfg_pos Lg E E3 hρ
  obtain ⟨C1, hC1, hH⟩ := Hpt_Ucfg Lg E E3 hρ
  refine ⟨max C0 C0g, max C0' C0g', C1, lt_max_of_lt_left hC0, lt_max_of_lt_left hC0', hC1, ?_⟩
  intro n' _ N _ _ R m s Ns r k0 ϱ g hg Fm hFm0 P hP hN16 hd hRN4 hR1 hRN hn2 hnW hϱ hsϱ Ns0 hnW0 M hM0 hmM Vc hs hFv t ht hr hbig hbox hk hsm W' hW' hW'' hW'''
    hCN hκN hRNr jf hjf hjm hj ω hω hωm η₀ hη₀ hωb E2 hg40 hφ T hT hδ hδ0h hη hδ1 hb ebar hη' hebar p sC hp hsC0 hsC
    hsmall' hxN hS hcurv sB hsB hsB' Bh εh hB0 hε0 hεh hBh Wh hWh hWC hbigW K hK hCK hCzK hMK hBxK hRK hXK hAK hZK hSK hPK
    hTB hHB hθ
  have hlog : 0 ≤ Ns.κ ^ 2 * Real.log (2 * N) := by
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have : (1 : ℝ) ≤ 2 * N := by linarith
    exact mul_nonneg (sq_nonneg _) (Real.log_nonneg this)
  have hW1 : C0 * Ns.κ ^ 2 * Real.log (2 * N) ≤ W' :=
    le_trans (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hW''
  have hW2 : C0' * Ns.κ ^ 2 * Real.log (2 * N) ≤ W' :=
    le_trans (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hW'''
  have hW1g : C0g * Ns.κ ^ 2 * Real.log (2 * N) ≤ W' :=
    le_trans (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hlog) hW''
  have hW2g : C0g' * Ns.κ ^ 2 * Real.log (2 * N) ≤ W' :=
    le_trans (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hlog) hW'''
  have hN : 0 < N := by omega
  have hh : ∀ i, n' i = N * cn n' N i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hn : ∀ i, 0 < cn n' N i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  have h4 : ∀ i, 4 ≤ n' i / N := fun i => by have := hsϱ i; omega
  have h2 : ∀ i, 2 ≤ n' i / N := fun i => by have := hsϱ i; omega
  have hRN2 : R + 2 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hFK := hF n' N R m s Ns r k0 ϱ g hg Fm hFm0 hN16 hd hRN4 hR1 hRN hn2 hnW hϱ hsϱ Ns0 hnW0 M hM0 hmM Vc hs hFv t ht hr hbig hk hsm W' hW' hW1 hW2 hCN hκN hRNr
    jf hjf hjm hj ω hω hωm η₀ hη₀ hωb E2 hg40 hφ T hT hδ hη hδ1 hb
  obtain ⟨ε1, hε1, he1⟩ := hFK
  have hHpt := hH n' N R m s Ns g hg Fm hFm0 hN2 hd h4 hR1 hRN hRN2 hn2 hnW M hM0 hmM Vc hs hFv r hr hbig hbox sB hsB hsB' Bh εh hB0 hε0 hεh hBh Wh hWh hWC
    hbigW K hK hCK hCzK hMK hBxK hRK hXK hAK hZK hSK hPK hTB
  exact hG n' N R m s Ns g hg Fm hFm0 P hP hN16 hd h4 hR1 hRN hRN4 hn2 hnW M hM0 hmM Vc hs hFv t ht r hr hbig hbox hk hsm W' hW' hW1g hW2g hCN hκN hRNr ω hωm η₀ hη₀ hωb
    jf hjm hj E2 hg40 hφ T hT hδ hδ0h ebar hη' hebar p sC hp hsC0 hsC hsmall' hxN hS hcurv
    ⟨_, hHB, fun z I => hHpt z I⟩ hθ ⟨ε1, hε1, he1⟩

end c9

end Blk
end Lat3
end UVLean
