/- Reply 29: **Theorem F with `Num` and `good`**: the numeric hypotheses of `theoremF_final` are replaced by one hypothesis `Num ...`
(with the torus bound `A4` instead of the cards, and `N ∣ side`, `N (2ϱ+3) ≤ side`).  No `sorry`. -/
import LongTable.S12t2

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

theorem hnW0_of (N ϱ W R : ℕ) (h : W + R + 1 ≤ N) : ∀ i, W + R + 1 ≤ tor0 N ϱ i := by
  intro i
  unfold tor0
  have : N ≤ N * (2 * ϱ + 6) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem side_facts (n' : Tor) (N R r k0 ϱ : ℕ) (hN : 16 ≤ N) (hϱ : k0 * (2 * r + 4) + 3 * r + 12 ≤ ϱ) (hRN4 : 4 * R + 4 ≤ N)
    (hside : ∀ i, N ∣ n' i ∧ N * (2 * ϱ + 3) ≤ n' i) (i : Fin 3) :
    2 * ϱ + 3 ≤ n' i / N ∧ R + 2 ≤ n' i / 2 ∧ N ≤ n' i ∧ 2 * ((r + 1) * N) ≤ n' i ∧ 2 * (r + 8) < n' i / N := by
  have h1 : 2 * ϱ + 3 ≤ n' i / N := (Nat.le_div_iff_mul_le (by omega)).2 (by have := (hside i).2; linarith)
  have h2 : N * (2 * ϱ + 3) ≤ n' i := (hside i).2
  have h3 : N ≤ N * (2 * ϱ + 3) := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : N * 3 ≤ N * (2 * ϱ + 3) := Nat.mul_le_mul_left _ (by omega)
  have h5 : N * (2 * (r + 1)) ≤ N * (2 * ϱ + 3) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨h1, ?_, by omega, ?_, by omega⟩
  · omega
  · have : (r + 1) * N * 2 = N * (2 * (r + 1)) := by ring
    omega

set_option maxHeartbeats 6400000 in
theorem theoremF_num (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C0 C0' C1 : ℝ, 0 < C0 ∧ 0 < C0' ∧ 0 < C1 ∧
    ∀ (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [NeZero N] [∀ i, NeZero (n' i / N)] (R : ℕ)
      (m : Fin 3 → Fin 3 → ZP → ℝ) (s : ℝ) (Ns : NumS Lg E E3 hρ R m N s) (r k0 ϱ A4 : ℕ) (g : ℝ)
      (Fm P M t W' Wh K T p sC ebar sB Bh εh η₀ : ℝ)
      (hNum : Num Lg.ρ Ns.E.C Ns.κ M (finrank ℝ Lg.𝔤) Ns.W R N r k0 ϱ A4 g η₀ Fm P s t sB Bh εh W' Wh K T p sC ebar C0 C0' C1)
      (hside : ∀ i, N ∣ n' i ∧ N * (2 * ϱ + 3) ≤ n' i)
      (hAs : Fintype.card (Site n') ≤ A4) (hAl : Fintype.card (Link n') ≤ A4)
      (hAf : finrank ℝ (Fr N n' → Lg.𝔤) ≤ A4) (hAc : Fintype.card (Cube.CS n' N) ≤ A4)
      (hAd : Fintype.card (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)) ≤ A4)
      (hmM : ∀ I J d, |m I J d| ≤ M)
      (Vc : Conf (cn n' N) G) (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s)
      (hFv : ∀ z I, ‖Fhol Lg (hol Vc z I)‖ ≤ Fm)
      (hk : CellGauge Lg N r t Vc)
      (jf : Lg.𝔤 → ℝ) (hjf : ∀ h X, jf (Lg.Ad h X) = jf X) (hjm : Measurable jf)
      (hj : ∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → |Real.log (jf y)| ≤ ‖y‖ ^ 2)
      (ω : (CubeLink R → G) → ℝ) (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (hωm : Measurable ω)
      (hωb : ∀ c, |ω c| ≤ η₀) (E2 : LieEst2 Lg),
    ∃ ε : ℝ, |ε| ≤ epsFA N r k0 Lg.ρ Ns.κ W' M g η₀ Fm T R A4 + 2 * thetaA N r Ns.κ g η₀ ebar sC A4 ∧
      -Real.log (∫ y : Fr N n' → Lg.𝔤, (if xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y ∈
          GsetL (n' := n') Lg N Vc p g then (1 : ℝ) else 0) *
        (Real.exp (-((1 / 2) * Ext.Qf Lg R m g (Ucfg N (1 : Link n' → G) Vc)
            (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g (Ucfg N (1 : Link n' → G) Vc)
            (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y) z)))) =
        (1 / 2) * Ext.Qf Lg R m g (Ucfg N (1 : Link n' → G) Vc) (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r) +
          (Fintype.card (Cube.CS n' N) : ℝ) * cOneK Lg N ϱ R r k0 m jf ω g
            (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s) (by have := Ns.hs0; positivity)
            (SmallFamK_Ucfg Lg N ϱ R m g _ (by have := Ns.hs0; positivity) r (Ns.mk0 Lg _ hNum.ns0)
              (hnW0_of N ϱ Ns.W R hNum.hWN)) +
          ∑ c : Cube.CS n' N, psiK Lg N ϱ R r k0 m jf ω g (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s)
            (by have := Ns.hs0; positivity)
            (SmallFamK_Ucfg Lg N ϱ R m g _ (by have := Ns.hs0; positivity) r (Ns.mk0 Lg _ hNum.ns0)
              (hnW0_of N ϱ Ns.W R hNum.hWN)) Vc (cellOut N ϱ c) + ε := by
  obtain ⟨C0, C0', C1, hC0, hC0', hC1, hF⟩ := theoremF_final Lg E E3 hρ
  refine ⟨C0, C0', C1, hC0, hC0', hC1, ?_⟩
  intro n' _ N _ _ R m s Ns r k0 ϱ A4 g Fm P M t W' Wh K T p sC ebar sB Bh εh η₀ hNum hside hAs hAl hAf hAc hAd hmM Vc hs hFv hk jf hjf hjm hj ω hω hωm hωb E2
  have hsf := fun i => side_facts n' N R r k0 ϱ hNum.hN16 hNum.hϱ hNum.hRN4 hside i
  have hd : ∀ i, N ∣ n' i := fun i => (hside i).1
  have hWN := hNum.hWN
  have hCard1 : (Fintype.card (Site n') : ℝ) ≤ A4 := by exact_mod_cast hAs
  have hCard2 : (Fintype.card (Link n') : ℝ) ≤ A4 := by exact_mod_cast hAl
  have hCard3 : (Fintype.card (Cube.CS n' N) : ℝ) ≤ A4 := by exact_mod_cast hAc
  have hCard4 : (Fintype.card (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)) : ℝ) ≤ A4 := by exact_mod_cast hAd
  have hb10 : 0 ≤ (N : ℝ) ^ 24 * (g + η₀) := by have := hNum.hg; have := hNum.hη₀; positivity
  have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hpowf : (Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) ≤ (Real.sqrt 2) ^ A4 := pow_le_pow_right₀ hsq2 hAf
  have hexp1 : ∀ c : ℝ, Real.exp (2 * ((Fintype.card (Site n') : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) + c) + 1 - T / 8) ≤
      Real.exp (2 * ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) + c) + 1 - T / 8) := by
    intro c; apply Real.exp_le_exp.2; have := mul_le_mul_of_nonneg_right hCard1 hb10; linarith
  have hexp0 : Real.exp (2 * ((Fintype.card (Site n') : ℝ) * ((N : ℝ) ^ 24 * (g + η₀))) + 1 - T / 8) ≤
      Real.exp (2 * ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀))) + 1 - T / 8) := by
    apply Real.exp_le_exp.2; have := mul_le_mul_of_nonneg_right hCard1 hb10; linarith
  have hKK : ((Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
        (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (Fintype.card (Link n') : ℝ)) ≤
      ((Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
        (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (A4 : ℝ)) :=
    mul_le_mul_of_nonneg_left hCard2 (sq_nonneg _)
  have hKK0 : 0 ≤ (Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
        (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (Fintype.card (Link n') : ℝ) := by positivity
  have hCz0 : 0 ≤ CzOf Lg R m N s Ns := (CzOf_pos Lg R m N (by have := hNum.hN16; omega) s Ns).le
  have hδ00 : 0 ≤ delta0C N r Ns.κ W' Lg.ρ :=
    delta0C_nonneg Lg N R m s Ns r W' Lg.ρ Ns.hκ (lt_of_lt_of_le one_pos hNum.hρ) hNum.hW'0
  have hsqrt : Real.sqrt ((Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
        (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (Fintype.card (Link n') : ℝ) * CzOf Lg R m N s Ns *
        (1 + delta0C N r Ns.κ W' Lg.ρ)) ≤
      Real.sqrt ((Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
        (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (A4 : ℝ) * CzOf Lg R m N s Ns *
        (1 + delta0C N r Ns.κ W' Lg.ρ)) :=
    Real.sqrt_le_sqrt (by
      have h1 : 0 ≤ 1 + delta0C N r Ns.κ W' Lg.ρ := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKK hCz0) h1)
  have hth : (Real.exp (2 * ebar) - 1 +
        ((Fintype.card (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)) : ℝ) *
          Real.exp (2 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))))) *
          (2 * Real.exp (-(sC ^ 2) / (4 * Ns.κ)))) * Real.exp (2 * ebar)) ≤
      thetaA N r Ns.κ g η₀ ebar sC A4 := by
    unfold thetaA
    have hx : 0 ≤ Real.exp (2 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))))) *
          (2 * Real.exp (-(sC ^ 2) / (4 * Ns.κ))) := by positivity
    have := mul_le_mul_of_nonneg_right hCard4 hx
    have h5 : 0 ≤ Real.exp (2 * ebar) := (Real.exp_pos _).le
    nlinarith
  have hhalf := add_le_add (div_le_div_of_nonneg_right hsqrt (by norm_num : (0:ℝ) ≤ 2))
    (le_refl (delta0C N r Ns.κ W' Lg.ρ / 2))
  obtain ⟨ε, hε, heq⟩ := hF n' N R m s Ns r k0 ϱ g hNum.hg Fm hNum.hFm0 P hNum.hP hNum.hN16 hd hNum.hRN4 hNum.hR1 hNum.hRN
    (fun i => by have := (hsf i).2.1; have := (hsf i).2.2.1; omega)
    (fun i => by have := (hsf i).2.2.1; omega) hNum.hϱ (fun j => (hsf j).1)
    (Ns.mk0 Lg _ hNum.ns0) (hnW0_of N ϱ Ns.W R hNum.hWN) M hNum.hM0 hmM Vc hs hFv t hNum.ht hNum.hr
    (fun i => (hsf i).2.2.2.1) (fun i => (hsf i).2.2.2.2) hk hNum.hsm W' hNum.hW'0 hNum.hW'' hNum.hW''' hNum.hCN hNum.hκN hNum.hRNr
    jf hjf hjm hj ω hω hωm η₀ hNum.hη₀ hωb E2 hNum.hg40 hNum.hφ T hNum.hT
    (hhalf.trans (by have h := hNum.hδ; unfold CupR at h; exact h))
    hNum.hδ0h
    (le_trans (mul_le_mul hpowf hexp0 (Real.exp_pos _).le (pow_nonneg (Real.sqrt_nonneg _) _)) hNum.hη)
    hNum.hδ1 hNum.hb ebar
    (le_trans (mul_le_mul hpowf (hexp1 (Real.log 2)) (Real.exp_pos _).le (pow_nonneg (Real.sqrt_nonneg _) _)) hNum.hη')
    (by
      refine le_trans ?_ hNum.hebar
      have h2 := mul_le_mul hpowf (hexp1 (Real.log 2)) (Real.exp_pos _).le (pow_nonneg (Real.sqrt_nonneg _) _)
      have h4 := mul_le_mul_of_nonneg_right hhalf (by linarith [hNum.hT] : (0:ℝ) ≤ 1 + T)
      exact le_trans (add_le_add h4 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2))) (le_of_eq rfl))
    p sC hNum.hp hNum.hsC0 hNum.hsC hNum.hsmall' hNum.hxN hNum.hS hNum.hcurv sB hNum.hsB hNum.hsB' Bh εh hNum.hB0 hNum.hε0 hNum.hεh hNum.hBh
    Wh hNum.hWh0 hNum.hWC hNum.hbigW K hNum.hK hNum.hCK hNum.hCzK hNum.hMK hNum.hBxK hNum.hRK hNum.hXK hNum.hAK hNum.hZK hNum.hSK hNum.hPK
    hNum.hTB hNum.hHB (hth.trans hNum.hθ)
  refine ⟨ε, ?_, heq⟩
  refine hε.trans ?_
  have hep := epsF_mono N r k0
    ((Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
        (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (Fintype.card (Link n') : ℝ))
    ((Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
        (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (A4 : ℝ))
    (CzOf Lg R m N s Ns) (delta0C N r Ns.κ W' Lg.ρ) T
    ((Fintype.card (Site n') : ℝ) * ((N : ℝ) ^ 24 * (g + η₀))) ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)))
    ((N : ℝ) ^ 24 * (g + η₀))
    (finrank ℝ (Fr N n' → Lg.𝔤)) A4 (Fintype.card (Cube.CS n' N)) A4
    hKK hKK0 hCz0 hδ00 hNum.hT (mul_le_mul_of_nonneg_right hCard1 hb10) hAf hAc hb10
  exact add_le_add hep (mul_le_mul_of_nonneg_left hth (by norm_num : (0:ℝ) ≤ 2))

end Blk
end Lat3
end UVLean
