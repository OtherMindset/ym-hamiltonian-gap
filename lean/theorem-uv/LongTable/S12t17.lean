/- Reply 29, `Num_sat`, part 14 (layer A): from the size hypotheses on concrete numbers to `Num` and the final bound.
   Every field is one `exact` of a field lemma.  No `sorry`. -/
import LongTable.S12t16

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

theorem Bs_le {N : ℝ} {Q x ϑ : ℝ} (hN : (2:ℝ) ^ 256 ≤ N) (hQ1 : 1 ≤ Q) (hQ : Q ≤ N ^ 3) (hx : 0 ≤ x)
    (hϑ : N ^ 2000 * x ≤ ϑ) : 8 * (Q + 1) * (3 * (N ^ 3 * (N ^ 24 * x)) * Q ^ 2) ≤ ϑ := by
  have hN1 : (1:ℝ) ≤ N := le_trans (by norm_num) hN
  have hN0 : 0 < N := by linarith
  have h1 : Q + 1 ≤ 2 * N ^ 3 := by
    have : (1:ℝ) ≤ N ^ 3 := one_le_pow₀ hN1
    linarith
  have h2 : Q ^ 2 ≤ (N ^ 3) ^ 2 := pow_le_pow_left₀ (by linarith) hQ 2
  have h3 : 8 * (Q + 1) * (3 * (N ^ 3 * (N ^ 24 * x)) * Q ^ 2) ≤ 8 * (2 * N ^ 3) * (3 * (N ^ 3 * (N ^ 24 * x)) * (N ^ 3) ^ 2) := by
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 8 * (2 * N ^ 3) * (3 * (N ^ 3 * (N ^ 24 * x)) * (N ^ 3) ^ 2) = 48 * (N ^ 36 * x) := by ring
  have h5 : (48:ℝ) ≤ N ^ 1964 := by
    calc (48:ℝ) ≤ 2 ^ 256 := by norm_num
      _ ≤ N := hN
      _ = N ^ 1 := (pow_one _).symm
      _ ≤ N ^ 1964 := pow_le_pow_right₀ hN1 (by norm_num)
  have h6 : 48 * (N ^ 36 * x) ≤ N ^ 2000 * x := by
    have : N ^ 2000 = N ^ 1964 * N ^ 36 := by rw [← pow_add]
    rw [this]
    have hh : 0 ≤ N ^ 36 * x := by positivity
    nlinarith
  linarith

theorem num_of_atoms {N R r W ϱ k0 A4 dm : ℕ} {a ρ EC κ Mm pp Cs sq g η₀ Fm P s t sB Bh εh W' Wh K T p sC ebar c0 c0' c1 : ℝ}
    (K0 : ℕ) (θ' : ℝ) (hθ' : 0 < θ')
    (ha0 : 0 < a) (ha1 : a < 1)
    (h : AtC N R r W ϱ ρ EC κ Mm pp Cs sq g) (h' : AtC N R r W ϱ ρ EC κ Mm pp Cs sq (g + η₀))
    (hη₀ : 0 ≤ η₀) (hgη : (N : ℝ) ^ 2000 * (g + η₀) ≤ a ^ θ')
    (hbdef : (1 / a) = 1 / a)
    -- the definitions of the parameters
    (hsq : sq = Real.sqrt N) (hFm : Fm = pp * sq * g) (hP : P = pp * sq) (hs : s = Cs * (pp * sq * g))
    (ht : t = 4 * ((r : ℝ) + 8) * (Cs * (pp * sq * g))) (hsB : sB = t)
    (hεh : εh = (16 * EC + 2 * EC * (Real.pi * ρ / 2)) * g * (4 * ((r : ℝ) + 8) * (Cs * (pp * sq))) ^ 2)
    (hBh : Bh = pp + 1) (hK : K = (N : ℝ) ^ 60) (hT : T = (1 / a) ^ 6) (hWW : W' = Wh)
    (hWh : Wh = (1 + c0 + c0' + c1) * (κ ^ 2 * Real.log (2 * (N : ℝ))))
    (hsC : sC = p / (4 * Real.sqrt ((dm : ℝ) + 1)))
    (hp : 4 * Real.sqrt (Hmain dm κ Wh Bh) + 8 * Real.sqrt (κ * ((dm : ℝ) + 1) * ((K0 : ℝ) + 105) * Real.log (1 / a)) + 2 ≤ p)
    (hebar : ebar = (Real.sqrt (((Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) Mm g Fm)) ^ 2 * (A4 : ℝ)) * CzR ρ κ N *
        (1 + delta0C N r κ W' ρ)) / 2 + delta0C N r κ W' ρ / 2) * (1 + T) +
      2 * ((Real.sqrt 2) ^ A4 * Real.exp (2 * ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) + Real.log 2) + 1 - T / 8)))
    -- size facts about the parameters
    (hc0 : 0 < c0) (hc0' : 0 < c0') (hc1 : 0 < c1)
    (hρ : 1 ≤ ρ) (hEC : 1 ≤ EC) (hM0 : 0 ≤ Mm) (hR1 : 1 ≤ R) (hr5 : 5 ≤ r) (hA41 : 1 ≤ A4) (hW1 : 1 ≤ W)
    (hWd : 24 * κ ^ 2 * R * Cov.cR R ≤ W)
    (hR4 : (R : ℝ) ^ 4 ≤ N) (hϱ : k0 * (2 * r + 4) + 3 * r + 12 ≤ ϱ)
    (hNb : (N : ℝ) ≤ 1 / a) (hW3 : 3 ≤ Wh) (hWN : Wh * 20 + 20 ≤ (N : ℝ))
    (hE : Real.exp (-((r : ℝ) - 3) / Wh) * (1 / a) ^ (K0 + 1000) ≤ 1) (hCu : CupR κ ≤ (N : ℝ) ^ 2)
    (hA4N : (A4 : ℝ) ≤ (N : ℝ) * (1 / a) ^ 4) (hprod : ρ * Cs * pp ≤ (N : ℝ))
    (hxs : ρ * (p / 2 + P) * 60 ≤ (N : ℝ) ^ 2)
    (hk0 : 2 * ((K0 : ℝ) + 100) ≤ θ' * ((k0 : ℝ) + 1))
    (hgauss : ((K0 : ℝ) + 105) * Real.log (1 / a) ≤ sC ^ 2 / (4 * κ))
    (hbig : (16 * ((K0 : ℝ) + 105) + 100 : ℝ) ≤ 1 / a) :
    Num ρ EC κ Mm dm W R N r k0 ϱ A4 g η₀ Fm P s t sB Bh εh W' Wh K T p sC ebar c0 c0' c1 ∧
      epsFA N r k0 ρ κ W' Mm g η₀ Fm T R A4 + 2 * thetaA N r κ g η₀ ebar sC A4 ≤ a ^ (K0 + 1) := by
  -- basic facts
  have hNr : (2:ℝ) ^ 256 ≤ (N : ℝ) := h.hN
  have hN1 : (1:ℝ) ≤ (N : ℝ) := le_trans (by norm_num) hNr
  have hN0 : (0:ℝ) < (N : ℝ) := by linarith
  set bb : ℝ := 1 / a with hbbdef
  have hb1 : (2:ℝ) ^ 256 ≤ bb := le_trans hNr hNb
  have hbb0 : 0 < bb := by linarith [show (0:ℝ) < 2 ^ 256 by positivity]
  have hbb1 : 1 < bb := by linarith [show (1:ℝ) < 2 ^ 256 by norm_num]
  have hp2 : 2 ≤ p := by
    have := Real.sqrt_nonneg (Hmain dm κ Wh Bh)
    have := Real.sqrt_nonneg (κ * ((dm : ℝ) + 1) * ((K0 : ℝ) + 105) * Real.log (1 / a))
    linarith
  have hp4 : 4 * Real.sqrt (Hmain dm κ Wh Bh) ≤ p := by
    have := Real.sqrt_nonneg (κ * ((dm : ℝ) + 1) * ((K0 : ℝ) + 105) * Real.log (1 / a))
    linarith
  have hp0 : 0 ≤ p := by linarith
  have hW3' : 3 ≤ W' := by rw [hWW]; exact hW3
  have hWN' : W' * 20 + 20 ≤ (N : ℝ) := by rw [hWW]; exact hWN
  have hE' : Real.exp (-((r : ℝ) - 3) / W') * bb ^ (K0 + 1000) ≤ 1 := by rw [hWW]; exact hE
  have hsBt : sB = 4 * ((r : ℝ) + 8) * (Cs * (pp * sq * g)) := hsB.trans ht
  have hP0 : 0 ≤ P := by rw [hP]; have := h.pp0; have := h.sq0; positivity
  have hdn : 0 ≤ delta0C N r κ W' ρ := by
    have := h.kap0; have := h.rho0
    have hW0 : 0 < W' := by linarith
    unfold delta0C; positivity
  have hlog : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hκL : 0 ≤ κ ^ 2 * Real.log (2 * (N : ℝ)) := mul_nonneg (sq_nonneg _) hlog
  -- the analytic part
  have hδq := fld_hδq (A4 := A4) K0 h hFm hr5 hW3' hWN' hNb hE' hCu hA4N
  have hS0 : 0 ≤ Real.sqrt (((Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) Mm g Fm)) ^ 2 * (A4 : ℝ)) * CzR ρ κ N *
      (1 + delta0C N r κ W' ρ)) / 2 + delta0C N r κ W' ρ / 2 := by
    have := Real.sqrt_nonneg (((Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) Mm g Fm)) ^ 2 * (A4 : ℝ)) * CzR ρ κ N *
      (1 + delta0C N r κ W' ρ))
    linarith
  have hn : (16 * ((K0 + 101 : ℕ) : ℝ) + 100 : ℝ) ≤ bb := by push_cast; linarith
  have hη0t := fld_eta h' hA4N hNb hT (c := 0) le_rfl (by norm_num) (K0 + 101) hn
  rw [add_zero] at hη0t
  have hηlt := fld_eta h' hA4N hNb hT (c := Real.log 2) (Real.log_nonneg (by norm_num))
    (by have := Real.log_two_lt_d9; linarith) (K0 + 101) hn
  have hη0nn : 0 ≤ (Real.sqrt 2) ^ A4 * Real.exp (2 * ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀))) + 1 - T / 8) := by positivity
  have hηlnn : 0 ≤ (Real.sqrt 2) ^ A4 * Real.exp (2 * ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) + Real.log 2) + 1 - T / 8) := by positivity
  -- the `k0` term
  have hQ1 : 1 ≤ (((4 * r + 9) ^ 3 : ℕ) : ℝ) := by
    have : 1 ≤ (4 * r + 9) ^ 3 := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hQ3 : (((4 * r + 9) ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 := by
    push_cast
    have : 4 * (r : ℝ) + 9 ≤ N := by have := h.rrN; linarith
    exact pow_le_pow_left₀ (by positivity) this 3
  have hBs := Bs_le hNr hQ1 hQ3 (by have := h'.g0; positivity : (0:ℝ) ≤ g + η₀) hgη
  have hBs0 : 0 ≤ 8 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) + 1) * (3 * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))) *
      (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2) := by have := h'.g0; positivity
  have hA4b : (A4 : ℝ) ≤ a⁻¹ ^ 5 := by
    calc (A4 : ℝ) ≤ (N : ℝ) * bb ^ 4 := hA4N
      _ ≤ bb * bb ^ 4 := mul_le_mul_of_nonneg_right hNb (by positivity)
      _ = a⁻¹ ^ 5 := by rw [hbbdef, one_div]; ring
  have hkt := k0_term (A := (A4 : ℝ)) (Bs := 8 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) + 1) * (3 * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))) *
      (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2)) (k0 := k0) (K0 := K0) ha0 ha1 hk0 hBs0 hBs (Nat.cast_nonneg _) hA4b
  have hkt' : (A4 : ℝ) * (8 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) + 1) * (3 * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))) *
      (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2)) ^ (k0 + 1) ≤ 1 / bb ^ (K0 + 90) := by
    refine hkt.trans (le_of_eq ?_)
    rw [hbbdef, one_div_pow, one_div_one_div]
  -- theta
  have hZ := fld_hb h'
  have hgs := gauss_tail K0 hbb1 h.kap0 hgauss
  have hA5 : (A4 : ℝ) ≤ bb ^ 5 := by
    calc (A4 : ℝ) ≤ (N : ℝ) * bb ^ 4 := hA4N
      _ ≤ bb * bb ^ 4 := mul_le_mul_of_nonneg_right hNb (by positivity)
      _ = bb ^ 5 := by ring
  -- the combined arithmetic
  have heps : epsFA N r k0 ρ κ W' Mm g η₀ Fm T R A4 =
      (Real.sqrt (((Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) Mm g Fm)) ^ 2 * (A4 : ℝ)) * CzR ρ κ N *
        (1 + delta0C N r κ W' ρ)) / 2 + delta0C N r κ W' ρ / 2) * (1 + bb ^ 6) +
      2 * ((Real.sqrt 2) ^ A4 * Real.exp (2 * ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀))) + 1 - T / 8)) +
      (A4 : ℝ) * (8 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) + 1) * (3 * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))) *
        (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2)) ^ (k0 + 1) := by
    unfold epsFA epsF; rw [hT, hbbdef]
  have hebar' : ebar = (Real.sqrt (((Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) Mm g Fm)) ^ 2 * (A4 : ℝ)) * CzR ρ κ N *
        (1 + delta0C N r κ W' ρ)) / 2 + delta0C N r κ W' ρ / 2) * (1 + bb ^ 6) +
      2 * ((Real.sqrt 2) ^ A4 * Real.exp (2 * ((A4 : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) + Real.log 2) + 1 - T / 8)) := by
    rw [hebar, hT, hbbdef]
  have hkt0 : 0 ≤ (A4 : ℝ) * (8 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) + 1) * (3 * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))) *
      (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2)) ^ (k0 + 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hBs0 _)
  have hebar0 : 0 ≤ ebar := by rw [hebar']; positivity
  have hm0 : 0 ≤ 8 * ebar + 8 * (bb ^ 5 / bb ^ (K0 + 105)) := by positivity
  have hfa0 := final_arith (K0 := K0) (b := bb) (θ := 0) hb1 hS0 hδq hη0nn hη0t hηlnn hηlt hkt0 hkt' heps hebar' hm0
  obtain ⟨-, -, hebar4, -⟩ := hfa0
  have hθb := theta_le (N := N) (r := r) (A4 := A4) (κ := κ) (g := g) (η₀ := η₀) (e := ebar) (sC := sC) (b := bb) (K0 + 105)
    hbb1.le hebar0 hebar4 hA5 (by have := h'.g0; positivity) hZ hQ1 (by simpa using hgs)
  have hfa := final_arith (K0 := K0) (b := bb) (θ := thetaA N r κ g η₀ ebar sC A4) hb1 hS0 hδq hη0nn hη0t hηlnn hηlt hkt0 hkt' heps
    hebar' hθb
  obtain ⟨hfin, -, -, hθhalf⟩ := hfa
  refine ⟨?_, ?_⟩
  · -- `Num`
    have hCz := fld_hCzK h
    have hN60 : (N : ℝ) ≤ (N : ℝ) ^ 60 := by
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ 60 := pow_le_pow_right₀ hN1 (by norm_num)
    have hn16 : 16 ≤ N := by
      have : (16:ℝ) ≤ N := le_trans (by norm_num) hNr
      exact_mod_cast this
    have hRN4' : 4 * R + 4 ≤ N := by
      have := h.RRN
      have : ((4 * R + 4 : ℕ) : ℝ) ≤ N := by push_cast; linarith
      exact_mod_cast this
    have hRN' : R ^ 4 ≤ N := by exact_mod_cast hR4
    have hWN2 : W + R + 1 ≤ N := by
      have := h.WWN; have := h.RRN
      have : ((W + R + 1 : ℕ) : ℝ) ≤ N := by push_cast; linarith
      exact_mod_cast this
    have hδ := fld_hδ (A4 := A4) K0 h hFm hr5 hW3' hWN' hNb hE' hCu hA4N
    have hδ0h : delta0C N r κ W' ρ ≤ 1 / 2 := by
      have := Real.sqrt_nonneg (((Kgrad N R κ ρ W' (r - 2) (CupR κ) (BnOf N R r (CzR ρ κ N) Mm g Fm)) ^ 2 * (A4 : ℝ)) * CzR ρ κ N *
        (1 + delta0C N r κ W' ρ))
      linarith
    have ht0 : 0 ≤ t := by
      rw [ht]; have := h.Cs0; have := h.pp0; have := h.sq0; have := h.g0; have := h.rr0; positivity
    have hεnn : 0 ≤ εh := by
      rw [hεh]; have := h.Cs0; have := h.pp0; have := h.sq0; have := h.g0; have := h.rr0; have := h.EC0; have := h.rho0; positivity
    have hWdef' : Wh = (1 + c0 + c0' + c1) * (κ ^ 2 * Real.log (2 * (N : ℝ))) := hWh
    exact
      { hN16 := hn16, hR1 := hR1, hRN4 := hRN4', hRN := hRN', hWN := hWN2, hr := hr5, hϱ := hϱ, hA4 := hA41
        ns := fld_ns h hs hW1 hWd, ns0 := fld_ns0 h hs hW1 hWd, hρ := hρ, hEC := hEC, hM0 := hM0, hg := h.g0,
        hη₀ := hη₀, hFm0 := by rw [hFm]; have := h.pp0; have := h.sq0; have := h.g0; positivity,
        hP := fld_hP h.g0.ne' hFm hP, ht := ht0, hT := by rw [hT]; positivity, hp := hp0,
        hsC0 := by rw [hsC]; positivity, hW'0 := by linarith, hWh0 := by linarith,
        hW'' := by rw [hWW, hWdef']; calc c0 * κ ^ 2 * Real.log (2 * (N : ℝ)) = c0 * (κ ^ 2 * Real.log (2 * (N : ℝ))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hκL,
        hW''' := by rw [hWW, hWdef']; calc c0' * κ ^ 2 * Real.log (2 * (N : ℝ)) = c0' * (κ ^ 2 * Real.log (2 * (N : ℝ))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hκL,
        hWC := by rw [hWdef']; calc c1 * κ ^ 2 * Real.log (2 * (N : ℝ)) = c1 * (κ ^ 2 * Real.log (2 * (N : ℝ))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hκL,
        hCN := by have := h.ECN; linarith, hκN := by have := h.kapN; linarith, hRNr := by have := h.RRN; linarith,
        hg40 := fld_hg40 h, hφ := fld_hφ h hs hprod, hsm := fld_hTS h ht, hδ := hδ, hδ0h := hδ0h,
        hη := fld_hη h' hA4N hNb hT, hδ1 := fld_hδ1 h', hb := fld_hb h', hη' := fld_hη' h' hA4N hNb hT,
        hebar := le_of_eq hebar.symm, hsC := fld_hsC hsC, hsmall' := fld_hsmall' h ht,
        hxN := fld_hxN h.hN h.rho0 hP hp0 hP0 hxs, hS := fld_hS h hP, hcurv := fld_hcurv h hP hp2,
        hsB := by rw [hsB]; exact fld_hsB hs ht, hsB' := by rw [hsB]; exact fld_hsB' h ht,
        hB0 := by rw [hBh]; have := h.pp0; linarith, hε0 := hεnn, hεh := fld_hεh h hsBt hεh,
        hBh := fld_hBh h hsq hFm hsBt hBh, hbigW := fld_hbigW K0 h hsq hBh hW3 hWN hNb hE,
        hK := by rw [hK]; exact one_le_pow₀ hN1, hCK := by rw [hK]; have := h.ECN; linarith,
        hCzK := by rw [hK]; exact hCz, hMK := by rw [hK]; have := h.MmN; linarith,
        hBxK := by rw [hK]; exact fld_hBxK h, hRK := by rw [hK]; have := h.RRN; linarith,
        hXK := by rw [hK]; exact fld_hXK h hFm, hAK := by rw [hK]; exact fld_hAK h hsBt h.g0.ne',
        hZK := by rw [hK]; exact fld_hZK h, hSK := by rw [hK]; exact fld_hSK h, hPK := by rw [hK]; exact fld_hPK h,
        hTB := by rw [hsB]; exact fld_hTS h ht,
        hHB := fld_hHB K0 h hFm hr5 hW3 hWN hNb hE hCu hsBt hεh hK hp4, hθ := by linarith }
  · calc _ ≤ 1 / bb ^ (K0 + 1) := hfin
      _ = a ^ (K0 + 1) := by rw [hbbdef, one_div_pow, one_div_one_div]

end NumSat
end UVLean
