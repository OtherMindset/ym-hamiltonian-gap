/- Reply 29, `Num_sat`, part 18 (layer B, 4): `Num_sat_ev`.  No `sorry`. -/
import LongTable.S12t20

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk UVLean.Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000

/-- the bound `Y` that dominates all the polylogarithmic parameters -/
noncomputable def Yf (ρ EC Cs CA : ℝ) (κ Mf pp p : ℝ → ℝ) (R : ℝ → ℕ) (c : ℝ) (K0 : ℕ) (θ' : ℝ) (a : ℝ) : ℝ :=
  200 + ρ + EC + κ a + Mf a + pp a + Cs + CA + (R a : ℝ) + (rf K0 (Whf c κ) a : ℝ) + (Wf κ R a : ℝ) +
    (varrho (k0f K0 θ') (rf K0 (Whf c κ) a) : ℝ) + Whf c κ a + p a

theorem Whf_nonneg {c : ℝ} {κ : ℝ → ℝ} (hc : 0 ≤ c) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (N1 : (1:ℝ) ≤ 2 * (NN a : ℝ)) :
    0 ≤ Whf c κ a := by
  unfold Whf
  have : 0 ≤ Real.log (2 * (NN a : ℝ)) := Real.log_nonneg N1
  positivity

theorem PL_Yf {ρ EC Cs CA c : ℝ} {κ Mf pp p : ℝ → ℝ} {R : ℝ → ℕ} {K0 : ℕ} {θ' : ℝ}
    (hc : 0 ≤ c) (hκ : PL κ) (hM : PL Mf) (hpp : PL pp) (hp : PL p) (hR : PL (fun a => (R a : ℝ))) :
    PL (Yf ρ EC Cs CA κ Mf pp p R c K0 θ') := by
  have hN1 : ∀ a, 0 < a → a < 1 → (1:ℝ) ≤ 2 * (NN a : ℝ) := by
    intro a ha ha1
    have := (NN_bounds ha ha1).1
    have h1 : (1:ℝ) ≤ Real.exp ((nn : ℝ) * Real.log (1 / a)) := by
      apply Real.one_le_exp
      have : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
      rw [nn_real]; positivity
    linarith
  have hWh : PL (Whf c κ) := PL_Whf hκ
  have hr : PL (fun a => (rf K0 (Whf c κ) a : ℝ)) := PL_rf hWh (fun a ha ha1 => Whf_nonneg hc ha ha1 (hN1 a ha ha1))
  have hW : PL (fun a => (Wf κ R a : ℝ)) := PL_Wf hκ hR
  have hv : PL (fun a => (varrho (k0f K0 θ') (rf K0 (Whf c κ) a) : ℝ)) := PL_varrho hr
  unfold Yf
  exact PL.add (PL.add (PL.add (PL.add (PL.add (PL.add (PL.add (PL.add (PL.add (PL.add (PL.add
    (PL.add (PL.add (PL.const 200) (PL.const ρ)) (PL.const EC)) hκ) hM) hpp) (PL.const Cs)) (PL.const CA)) hR) hr) hW) hv) hWh) hp

end NumSat
end UVLean
