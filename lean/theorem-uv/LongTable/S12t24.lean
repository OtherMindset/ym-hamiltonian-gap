/- Reply 29, `Num_sat`, part 21 (layer B, 7): `Num_sat`, `pmin_exists`.  No `sorry`. -/
import LongTable.S12t23

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk UVLean.Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000

theorem Num_sat (K0 : ℕ) (θ' : ℝ) (hθ' : 0 < θ') (dm : ℕ)
    (ρ EC Cs CA c0 c0' c1 : ℝ) (hρ : 1 ≤ ρ) (hEC : 1 ≤ EC) (hCs : 0 ≤ Cs) (hCA : 0 < CA)
    (hc0 : 0 < c0) (hc0' : 0 < c0') (hc1 : 0 < c1)
    (κ Mf pp p : ℝ → ℝ) (R : ℝ → ℕ)
    (hκ : PL κ) (hM : PL Mf) (hpp : PL pp) (hp : PL p) (hR : PL (fun a => (R a : ℝ)))
    (hκ1 : ∀ a, 0 < a → a < 1 → 1 ≤ κ a) (hM0 : ∀ a, 0 < a → a < 1 → 0 ≤ Mf a)
    (hpp0 : ∀ a, 0 < a → a < 1 → 0 ≤ pp a) (hR1 : ∀ a, 0 < a → a < 1 → 1 ≤ R a)
    (hpmin : ∀ a, 0 < a → a < 1 →
      pminf dm K0 κ (Whf (1 + c0 + c0' + c1) κ) (fun a => pp a + 1) a ≤ p a) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ → ∀ (g η₀ : ℝ), 0 < g → 0 ≤ η₀ → (NN a : ℝ) ^ 2000 * (g + η₀) ≤ a ^ θ' →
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
          epsFA (NN a) r k0 ρ (κ a) W' (Mf a) g η₀ Fm T (R a) A4 + 2 * thetaA (NN a) r (κ a) g η₀ ebar sC A4 ≤ a ^ (K0 + 1) := by
  obtain ⟨a₀, ha₀, h⟩ := Ev_to_a0 (Num_sat_ev K0 θ' hθ' dm ρ EC Cs CA c0 c0' c1 hρ hEC hCs hCA hc0 hc0' hc1 κ Mf pp p R hκ hM hpp hp hR hκ1 hM0 hpp0 hR1 hpmin)
  exact ⟨a₀, ha₀, h⟩

theorem pmin_exists (K0 dm : ℕ) (c0 c0' c1 : ℝ) (hc0 : 0 < c0) (hc0' : 0 < c0') (hc1 : 0 < c1)
    (κ pp : ℝ → ℝ) (hκ : PL κ) (hpp : PL pp) :
    ∃ p : ℝ → ℝ, PL p ∧ ∀ a, 0 < a → a < 1 →
      pminf dm K0 κ (Whf (1 + c0 + c0' + c1) κ) (fun a => pp a + 1) a ≤ p a :=
  ⟨pminf dm K0 κ (Whf (1 + c0 + c0' + c1) κ) (fun a => pp a + 1),
    PL_pmin hκ (PL_Whf hκ) (PL.add hpp (PL.const 1)), fun a _ _ => le_rfl⟩

end NumSat
end UVLean
