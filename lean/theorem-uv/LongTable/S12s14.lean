/- Reply 33, `inst`, final assembly (part 2): Theorem F (full integral) for `Ucfg N 1 V_c`.  No `sorry`. -/
import LongTable.S12s13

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

section c8

set_option maxHeartbeats 6400000 in
/-- **Theorem F for `V = Ucfg N 1 V_c`**, full integral. -/
theorem theoremF_Ucfg (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C0 C0' : ℝ, 0 < C0 ∧ 0 < C0' ∧
    ∀ (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [NeZero N] [∀ i, NeZero (n' i / N)] (R : ℕ)
      (m : Fin 3 → Fin 3 → ZP → ℝ) (s : ℝ) (Ns : NumS Lg E E3 hρ R m N s) (r k0 ϱ : ℕ) (g : ℝ) (hg : 0 < g)
      (Fm : ℝ) (hFm0 : 0 ≤ Fm) (hN16 : 16 ≤ N) (hd : ∀ i, N ∣ n' i) (hRN4 : 4 * R + 4 ≤ N) (hR1 : 1 ≤ R) (hRN : R ^ 4 ≤ N)
      (hn2 : ∀ i, R + 2 ≤ n' i / 2) (hnW : ∀ i, Ns.W + R + 1 ≤ n' i)
      (hϱ : k0 * (2 * r + 4) + 3 * r + 12 ≤ ϱ) (hsϱ : ∀ j, 2 * ϱ + 3 ≤ n' j / N)
      (Ns0 : NumS Lg E E3 hρ R m N (4 * (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s)))
      (hnW0 : ∀ i, Ns0.W + R + 1 ≤ tor0 N ϱ i)
      (M : ℝ) (hM0 : 0 ≤ M) (hmM : ∀ I J d, |m I J d| ≤ M)
      (Vc : Conf (cn n' N) G) (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s)
      (hFv : ∀ z I, ‖Fhol Lg (hol Vc z I)‖ ≤ Fm) (t : ℝ) (ht : 0 ≤ t)
      (hr : 5 ≤ r) (hbig : ∀ i, 2 * ((r + 1) * N) ≤ n' i) (hk : CellGauge Lg N r t Vc)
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
      (hη : (Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) *
          Real.exp (2 * ((Fintype.card (Site n') : ℝ) * ((N : ℝ) ^ 24 * (g + η₀))) + 1 - T / 8) ≤ 1 / 2)
      (hδ1 : (N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀)) ≤ 1 / 10)
      (hb : 3 * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))) * (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2 ≤ 1 / 4),
    ∃ ε : ℝ, |ε| ≤ epsF N r k0
        ((Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
            (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (Fintype.card (Link n') : ℝ))
        (CzOf Lg R m N s Ns) (delta0C N r Ns.κ W' Lg.ρ) T
        ((Fintype.card (Site n') : ℝ) * ((N : ℝ) ^ 24 * (g + η₀))) ((N : ℝ) ^ 24 * (g + η₀))
        (finrank ℝ (Fr N n' → Lg.𝔤)) (Fintype.card (Cube.CS n' N)) ∧
      -Real.log (∫ y, Real.exp (-((1 / 2) * Ext.Qf Lg R m g (Ucfg N (1 : Link n' → G) Vc)
            (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g (Ucfg N (1 : Link n' → G) Vc)
            (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y) z))) =
        (1 / 2) * Ext.Qf Lg R m g (Ucfg N (1 : Link n' → G) Vc) (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r) +
          (Fintype.card (Cube.CS n' N) : ℝ) * cOneK Lg N ϱ R r k0 m jf ω g
            (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s) (by have := Ns.hs0; positivity)
            (SmallFamK_Ucfg Lg N ϱ R m g _ (by have := Ns.hs0; positivity) r Ns0 hnW0) +
          ∑ c : Cube.CS n' N, psiK Lg N ϱ R r k0 m jf ω g (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s)
            (by have := Ns.hs0; positivity)
            (SmallFamK_Ucfg Lg N ϱ R m g _ (by have := Ns.hs0; positivity) r Ns0 hnW0) Vc (cellOut N ϱ c) + ε := by
  obtain ⟨C0, hC0, hC3⟩ := hC3_Ucfg Lg E E3 hρ
  obtain ⟨C0', hC0', hJ⟩ := hJ_Ucfg Lg E E3 hρ
  refine ⟨C0, C0', hC0, hC0', ?_⟩
  intro n' _ N _ _ R m s Ns r k0 ϱ g hg Fm hFm0 hN16 hd hRN4 hR1 hRN hn2 hnW hϱ hsϱ Ns0 hnW0 M hM0 hmM Vc hs hFv t ht hr hbig hk hsm W' hW' hW'' hW''' hCN hκN hRNr jf hjf hjm hj ω hω hωm η₀ hη₀ hωb E2 hg40 hφ T hT hδ hη hδ1 hb
  have hN : 0 < N := by omega
  have hh : ∀ i, n' i = N * cn n' N i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hn : ∀ i, 0 < cn n' N i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  have h4 : ∀ i, 4 ≤ n' i / N := fun i => by have := hsϱ i; omega
  have h2 : ∀ i, 2 ≤ n' i / N := fun i => by have := hsϱ i; omega
  have h2c : ∀ i, 2 ≤ cn n' N i := fun i => h2 i
  have hN2 : 2 ≤ N := by omega
  have hRN2 : R + 2 ≤ N := by omega
  have hs0 : 0 ≤ 2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s := by have := Ns.hs0; positivity
  have hf := SmallFamK_Ucfg Lg N ϱ R m g _ hs0 r Ns0 hnW0
  have PV : Pkg Lg R m g N r (Ucfg N (1 : Link n' → G) Vc) := Pkg_Ucfg Lg N R m s Ns g r hN hh hn h2c hnW Vc hs
  have hCz := CzOf_pos Lg R m N hN s Ns
  have hcz := Hb_cz_Ucfg Lg N R m s Ns hN hh hn h2c hnW Vc hs
  have hPnn := Hb_nonneg_Ucfg Lg N R m s Ns hN hh hn hnW Vc hs
  have hsmall : ∀ c : Cube.CS n' N, Small Lg (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s) (Vhat (boxLF Vc (cellOut N ϱ c)) (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N))) := by
    intro c
    refine Small_Vhat Lg Ns.E Vc (cellOut N ϱ c) (2 * ϱ + 1) (fun i => ?_) (fun i => ?_) s Ns.hs0
      (fun a b c' _ _ _ => hs _ _) (fun a b c' _ _ _ => hs _ _) (fun a b c' _ _ _ => hs _ _) _
    · have := hsϱ i; show 2 * ϱ + 1 < n' i / N; omega
    · show 2 * ϱ + 1 < tor0 N ϱ i / N; rw [tor0_div]; omega
  have hδ00 : 0 ≤ delta0C N r Ns.κ W' Lg.ρ :=
    delta0C_nonneg Lg N R m s Ns r W' Lg.ρ Ns.hκ (lt_of_lt_of_le one_pos Ns.hρ) hW'
  have hj2 : 0 ≤ (Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
            (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (Fintype.card (Link n') : ℝ) := by positivity
  have hb1 : 0 ≤ (N : ℝ) ^ 24 * (g + η₀) := by positivity
  have hJ' := hJ n' N R m s Ns g hg Fm hFm0 hN2 hd h4 hR1 hRN hRN2 hn2 hnW M hM0 hmM Vc hs hFv t ht r hr hk hsm W' hW' hW'''
  exact theoremFK Lg N R r k0 ϱ m jf hjf hjm ω hω hωm E2 g _ hs0 hf hRN4 hϱ hd hsϱ Vc _ rfl PV hsmall hCz hPnn hcz hδ00
    (fun σ ζ => hC3 n' N R m s Ns hN2 hd h4 hR1 hRN hRN2 hn2 hnW M hM0 hmM Vc hs t ht r (by omega) hbig hk hsm W' hW' hW''
      (labσ N σ) (labσ_inj N σ) (PV.coer _ (labσ_inj N σ)) ζ)
    hj2 hJ' hT hb1
    (fun y z => hrtb_Ucfg Lg N R m s Ns r hN16 hd h2 hCN hκN hRNr ω η₀ hη₀ hωb jf hj g hg hg40 hφ Vc hs y z)
    le_rfl hδ hη hδ1 hb

end c8

end Blk
end Lat3
end UVLean
