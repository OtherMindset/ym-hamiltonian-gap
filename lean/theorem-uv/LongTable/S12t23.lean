/- Reply 29, `Num_sat`, part 20 (layer B, 6): `Num_sat_ev`.  No `sorry`. -/
import LongTable.S12t22

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk UVLean.Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000

theorem Num_sat_ev (K0 : ℕ) (θ' : ℝ) (hθ' : 0 < θ') (dm : ℕ)
    (ρ EC Cs CA c0 c0' c1 : ℝ) (hρ : 1 ≤ ρ) (hEC : 1 ≤ EC) (hCs : 0 ≤ Cs) (hCA : 0 < CA)
    (hc0 : 0 < c0) (hc0' : 0 < c0') (hc1 : 0 < c1)
    (κ Mf pp p : ℝ → ℝ) (R : ℝ → ℕ)
    (hκ : PL κ) (hM : PL Mf) (hpp : PL pp) (hp : PL p) (hR : PL (fun a => (R a : ℝ)))
    (hκ1 : ∀ a, 0 < a → a < 1 → 1 ≤ κ a) (hM0 : ∀ a, 0 < a → a < 1 → 0 ≤ Mf a)
    (hpp0 : ∀ a, 0 < a → a < 1 → 0 ≤ pp a) (hR1 : ∀ a, 0 < a → a < 1 → 1 ≤ R a)
    (hpmin : ∀ a, 0 < a → a < 1 →
      pminf dm K0 κ (Whf (1 + c0 + c0' + c1) κ) (fun a => pp a + 1) a ≤ p a) :
    Ev (fun a => ∀ (g η₀ : ℝ), 0 < g → 0 ≤ η₀ → (NN a : ℝ) ^ 2000 * (g + η₀) ≤ a ^ θ' →
      ∀ (W r k0 ϱ A4 : ℕ) (sq Fm P s t sB Bh εh W' Wh K T sC ebar : ℝ),
        sq = Real.sqrt (NN a) → Fm = pp a * sq * g → P = pp a * sq → s = Cs * (pp a * sq * g) →
        t = 4 * ((r : ℝ) + 8) * (Cs * (pp a * sq * g)) → sB = t →
        εh = (16 * EC + 2 * EC * (Real.pi * ρ / 2)) * g * (4 * ((r : ℝ) + 8) * (Cs * (pp a * sq))) ^ 2 →
        Bh = pp a + 1 → K = (NN a : ℝ) ^ 60 → T = (1 / a) ^ 6 → W' = Wh →
        Wh = (1 + c0 + c0' + c1) * (κ a ^ 2 * Real.log (2 * (NN a : ℝ))) →
        sC = p a / (4 * Real.sqrt ((dm : ℝ) + 1)) →
        W = Wf κ R a → r = rf K0 (Whf (1 + c0 + c0' + c1) κ) a → k0 = k0f K0 θ' →
        ϱ = varrho k0 r → A4 = A4f CA a →
        ebar = (Real.sqrt (((Kgrad (NN a) (R a) (κ a) ρ W' (r - 2) (CupR (κ a))
            (BnOf (NN a) (R a) r (CzR ρ (κ a) (NN a)) (Mf a) g Fm)) ^ 2 * (A4 : ℝ)) * CzR ρ (κ a) (NN a) *
            (1 + delta0C (NN a) r (κ a) W' ρ)) / 2 + delta0C (NN a) r (κ a) W' ρ / 2) * (1 + T) +
          2 * ((Real.sqrt 2) ^ A4 * Real.exp (2 * ((A4 : ℝ) * (((NN a : ℕ) : ℝ) ^ 24 * (g + η₀)) + Real.log 2) + 1 - T / 8)) →
        Num ρ EC (κ a) (Mf a) dm W (R a) (NN a) r k0 ϱ A4 g η₀ Fm P s t sB Bh εh W' Wh K T (p a) sC ebar c0 c0' c1 ∧
          epsFA (NN a) r k0 ρ (κ a) W' (Mf a) g η₀ Fm T (R a) A4 + 2 * thetaA (NN a) r (κ a) g η₀ ebar sC A4 ≤ a ^ (K0 + 1)) := by

  have hY := PL_Yf (ρ := ρ) (EC := EC) (Cs := Cs) (CA := CA) (K0 := K0) (θ' := θ') (c := 1 + c0 + c0' + c1)
    (by linarith) hκ hM hpp hp hR
  have E1 := Ev.Y_pow hY
  have E2 := Ev.N_ge ((2 : ℝ) ^ 256 + CA + 1)
  have E3 := Ev.large (max 2 (Real.log (16 * ((K0 : ℝ) + 105) + 100)))
  refine (E1.and (E2.and E3)).mono (fun a ha ha1 hE => ?_)
  obtain ⟨hY5, hNg, hL⟩ := hE
  intro g η₀ hg hη hgη W r k0 ϱ A4 sq Fm P s t sB Bh εh W' Wh K T sC ebar hsq hFm hP hs ht hsB hεh hBh hK hT hWW hWh hsC hW hr hk0 hϱ hA4 hebar
  have hL2 : 2 ≤ Real.log (1 / a) := le_trans (le_max_left _ _) hL
  have hLb : Real.log (16 * ((K0 : ℝ) + 105) + 100) ≤ Real.log (1 / a) := le_trans (le_max_right _ _) hL
  have hNr : (2 : ℝ) ^ 256 ≤ (NN a : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (NN a : ℝ) := le_trans (by norm_num) hNr
  have hcc : (1:ℝ) ≤ 1 + c0 + c0' + c1 := by linarith
  have hLnn : 0 ≤ Real.log (1 / a) := by linarith
  have hWh' : Wh = Whf (1 + c0 + c0' + c1) κ a := by rw [hWh]; rfl
  have hWhnn : 0 ≤ Wh := by rw [hWh']; exact Whf_nonneg (by linarith) ha ha1 (by linarith)
  have hWh3 : 3 ≤ Wh := by rw [hWh]; exact Whf_ge3 hNr (hκ1 a ha ha1) hcc
  have hpm := hpmin a ha ha1
  have hpge2 : 2 ≤ p a := by
    unfold pminf at hpm
    have := Real.sqrt_nonneg (Hmain dm (κ a) ((Whf (1 + c0 + c0' + c1) κ) a) (((fun a => pp a + 1)) a))
    have := Real.sqrt_nonneg (κ a * ((dm : ℝ) + 1) * ((K0 : ℝ) + 105) * Real.log (1 / a))
    linarith
  have hp' : 4 * Real.sqrt (Hmain dm (κ a) Wh Bh) + 8 * Real.sqrt (κ a * ((dm : ℝ) + 1) * ((K0 : ℝ) + 105) * Real.log (1 / a)) + 2 ≤ p a := by
    rw [hWh', hBh]; unfold pminf at hpm; exact hpm
  -- the bound Y
  have hr5 : 5 ≤ r := by rw [hr]; unfold rf; omega
  have hW1 : 1 ≤ W := by rw [hW]; unfold Wf; omega
  have hRn := hR1 a ha ha1
  have hRr : (1:ℝ) ≤ (R a : ℝ) := by exact_mod_cast hRn
  have hrr : (5:ℝ) ≤ (r : ℝ) := by exact_mod_cast hr5
  have hWw : (1:ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
  have hϱnn : (0:ℝ) ≤ (ϱ : ℝ) := Nat.cast_nonneg _
  have hκa := hκ1 a ha ha1
  have hMa := hM0 a ha ha1
  have hppa := hpp0 a ha ha1
  have hYe : Yf ρ EC Cs CA κ Mf pp p R (1 + c0 + c0' + c1) K0 θ' a =
      200 + ρ + EC + κ a + Mf a + pp a + Cs + CA + (R a : ℝ) + (r : ℝ) + (W : ℝ) + (ϱ : ℝ) + Wh + p a := by
    unfold Yf; rw [hϱ, hk0, hr, hWh', hW]
  set Y := Yf ρ EC Cs CA κ Mf pp p R (1 + c0 + c0' + c1) K0 θ' a with hYdef
  have hY200 : 200 ≤ Y := by rw [hYe]; linarith
  have hYN : Y ^ 500 ≤ (NN a : ℝ) := by
    have := hY5; rwa [abs_of_nonneg (by linarith : 0 ≤ Y)] at this
  have hρY : ρ ≤ Y := by rw [hYe]; linarith
  have hECY : EC ≤ Y := by rw [hYe]; linarith
  have hκY : κ a ≤ Y := by rw [hYe]; linarith
  have hMY : Mf a ≤ Y := by rw [hYe]; linarith
  have hppY : pp a ≤ Y := by rw [hYe]; linarith
  have hCsY : Cs ≤ Y := by rw [hYe]; linarith
  have hCAY : CA ≤ Y := by rw [hYe]; linarith
  have hRY : (R a : ℝ) ≤ Y := by rw [hYe]; linarith
  have hrY : (r : ℝ) ≤ Y := by rw [hYe]; linarith
  have hWY : (W : ℝ) ≤ Y := by rw [hYe]; linarith
  have hϱY : (ϱ : ℝ) ≤ Y := by rw [hYe]; linarith
  have hWhY : Wh ≤ Y := by rw [hYe]; linarith
  have hpY : p a ≤ Y := by rw [hYe]; linarith
  obtain ⟨h40, h3, h120, h4⟩ := YN hY200 hYN
  -- g
  have hapow : a ^ θ' ≤ 1 := Real.rpow_le_one ha.le ha1.le hθ'.le
  have hgη1 : (NN a : ℝ) ^ 2000 * (g + η₀) ≤ 1 := le_trans hgη hapow
  have hgN : g * (NN a : ℝ) ^ 2000 ≤ 1 := by
    have h0 : 0 ≤ (NN a : ℝ) ^ 2000 := by positivity
    have := mul_le_mul_of_nonneg_right (show g ≤ g + η₀ by linarith) h0
    linarith
  have hgN' : (g + η₀) * (NN a : ℝ) ^ 2000 ≤ 1 := by linarith
  have hat : AtC (NN a) (R a) r W ϱ ρ EC (κ a) (Mf a) (pp a) Cs sq g := by
    rw [hsq]
    exact atoms_of_Y hY200 hYN hNr rfl hρ hρY hEC hECY hκa hκY hMa hMY hppa hppY hCs hCsY hRn hRY hr5 hrY hW1 hWY hϱY hg hgN
  have hat' : AtC (NN a) (R a) r W ϱ ρ EC (κ a) (Mf a) (pp a) Cs sq (g + η₀) := by
    rw [hsq]
    exact atoms_of_Y hY200 hYN hNr rfl hρ hρY hEC hECY hκa hκY hMa hMY hppa hppY hCs hCsY hRn hRY hr5 hrY hW1 hWY hϱY (by linarith) hgN'
  -- the remaining size facts
  have hNb : (NN a : ℝ) ≤ 1 / a := NN_le_inv ha ha1 hL2
  have hA41 : 1 ≤ A4 := by
    rw [hA4]; unfold A4f; exact Nat.ceil_pos.mpr (by positivity)
  have hbb1 : (1:ℝ) ≤ (1 / a) ^ 4 := one_le_pow₀ (by
    have := le_trans hN1 hNb; exact this)
  have hA4N : (A4 : ℝ) ≤ (NN a : ℝ) * (1 / a) ^ 4 := by
    rw [hA4]; unfold A4f
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ CA * (1 / a) ^ 4 by positivity)
    have h2 : (CA + 1) * (1 / a) ^ 4 ≤ (NN a : ℝ) * (1 / a) ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hWd : 24 * κ a ^ 2 * (R a : ℝ) * Cov.cR (R a) ≤ (W : ℝ) := by
    rw [hW]; unfold Wf
    have := Nat.le_ceil (24 * κ a ^ 2 * (R a : ℝ) * Cov.cR (R a))
    push_cast; linarith
  have hE : Real.exp (-((r : ℝ) - 3) / Wh) * (1 / a) ^ (K0 + 1000) ≤ 1 := by
    apply hE_aux ha (by linarith)
    rw [hr]; unfold rf; rw [← hWh']
    have := Nat.le_ceil (((K0 : ℝ) + 1000) * Wh * Real.log (1 / a))
    push_cast; linarith
  have hCu : CupR (κ a) ≤ (NN a : ℝ) ^ 2 := by
    unfold CupR
    have h1 : 1 / (4 * κ a) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h2 := le_self_pow₀ hN1 (show 2 ≠ 0 by norm_num)
    have h3 := mul_le_mul_of_nonneg_right hY200 (by linarith : (0:ℝ) ≤ Y)
    linarith
  have hprod : ρ * Cs * pp a ≤ (NN a : ℝ) := by
    have h1 : ρ * Cs ≤ Y * Y := mul_le_mul hρY hCsY hCs (by linarith)
    have h2 : ρ * Cs * pp a ≤ Y * Y * Y := mul_le_mul h1 hppY hppa (by positivity)
    have e : Y * Y * Y = Y ^ 3 := by ring
    linarith
  have hsqN : sq ≤ (NN a : ℝ) := by
    rw [hsq]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by have := le_self_pow₀ hN1 (show 2 ≠ 0 by norm_num); linarith⟩
  have hsq0 : 0 ≤ sq := hat.sq0.le
  have hWN : Wh * 20 + 20 ≤ (NN a : ℝ) := by linarith
  have hxs : ρ * (p a / 2 + P) * 60 ≤ (NN a : ℝ) ^ 2 := by
    have hP1 : P ≤ Y * (NN a : ℝ) := by rw [hP]; exact mul_le_mul hppY hsqN hsq0 (by linarith)
    have hYN1 : Y ≤ Y * (NN a : ℝ) := le_mul_of_one_le_right (by linarith) hN1
    have h5 : p a / 2 + P ≤ 2 * Y * (NN a : ℝ) := by linarith
    have hP0 : 0 ≤ P := by rw [hP]; positivity
    have h6 : ρ * (p a / 2 + P) ≤ Y * (2 * Y * (NN a : ℝ)) :=
      mul_le_mul hρY h5 (by linarith) (by linarith)
    have h7 := mul_le_mul_of_nonneg_right h120 (by linarith : (0:ℝ) ≤ (NN a : ℝ))
    have e : (NN a : ℝ) ^ 2 = (NN a : ℝ) * (NN a : ℝ) := by ring
    nlinarith [h6, h7, e]
  have hk0' : 2 * ((K0 : ℝ) + 100) ≤ θ' * ((k0 : ℝ) + 1) := by
    rw [hk0]; unfold k0f
    have h1 := Nat.le_ceil (((K0 : ℝ) + 100) / (θ' / 2))
    have h2 : ((K0 : ℝ) + 100) / (θ' / 2) * θ' = 2 * ((K0 : ℝ) + 100) := by field_simp
    have h3 := mul_le_mul_of_nonneg_right h1 hθ'.le
    have h4 : (0:ℝ) ≤ θ' * ((⌈((K0 : ℝ) + 100) / (θ' / 2)⌉₊ : ℝ)) := by positivity
    linarith
  have hgauss : ((K0 : ℝ) + 105) * Real.log (1 / a) ≤ sC ^ 2 / (4 * κ a) := by
    refine gauss_aux (by linarith) (by positivity) (by positivity) hLnn ?_ hsC
    have := Real.sqrt_nonneg (Hmain dm (κ a) Wh Bh)
    linarith
  have hbig : (16 * ((K0 : ℝ) + 105) + 100 : ℝ) ≤ 1 / a := log_ge_of_le (by positivity) ha hLb
  have hR4 : (R a : ℝ) ^ 4 ≤ (NN a : ℝ) := by
    have := pow_le_pow_left₀ (by linarith) hRY 4
    linarith
  exact num_of_atoms (dm := dm) K0 θ' hθ' ha ha1 hat hat' hη hgη rfl hsq hFm hP hs ht hsB hεh hBh hK hT hWW hWh hsC hp'
    hebar hc0 hc0' hc1 hρ hEC hMa hRn hr5 hA41 hW1 hWd hR4 (by rw [hϱ]; unfold varrho; omega) hNb hWh3 hWN hE hCu hA4N hprod hxs hk0' hgauss hbig

end NumSat
end UVLean
