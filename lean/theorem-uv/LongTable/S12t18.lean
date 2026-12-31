/- Reply 29, `Num_sat`, part 15 (layer B, 1): the parameters as functions of `a`, and that they are polylogarithmic.  No `sorry`. -/
import LongTable.S12t17

open scoped Classical

namespace UVLean
namespace NumSat
open Lat3 Blk UVLean.Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

theorem PL.of_cast_le {f g : ℝ → ℝ} (hg : PL g) (h0 : ∀ a, 0 < a → a < 1 → 0 ≤ f a) (h : ∀ a, 0 < a → a < 1 → f a ≤ g a) : PL f :=
  PL.of_le hg (Ev.of_all (fun a ha ha1 => by rw [abs_of_nonneg (h0 a ha ha1)]; exact (h a ha ha1).trans (le_abs_self _)))

theorem PL.sqrt {f : ℝ → ℝ} (hf : PL f) : PL (fun a => Real.sqrt (f a)) := by
  have hg : PL (fun a => |f a| + 1) := PL.add hf.abs (PL.const 1)
  refine PL.of_cast_le hg (fun a _ _ => Real.sqrt_nonneg _) (fun a _ _ => ?_)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg (f a), le_abs_self (f a)]

theorem PL.neg {f : ℝ → ℝ} (hf : PL f) : PL (fun a => - f a) := by
  have := PL.mul (PL.const (-1)) hf
  simpa using this

theorem PL.natcast_le {x : ℝ → ℕ} {g : ℝ → ℝ} (hg : PL g) (h : ∀ a, 0 < a → a < 1 → (x a : ℝ) ≤ g a) : PL (fun a => (x a : ℝ)) :=
  PL.of_cast_le hg (fun a _ _ => Nat.cast_nonneg _) h

theorem PL_logN : PL (fun a => Real.log (2 * (NN a : ℝ))) := by
  have hg : PL (fun a => 2 + Real.log (1 / a)) := PL.add (PL.const 2) PL.logInv
  refine PL.of_cast_le hg (fun a ha ha1 => ?_) (fun a ha ha1 => ?_)
  · apply Real.log_nonneg
    have := (NN_bounds ha ha1).1
    have h1 : (1:ℝ) ≤ Real.exp ((nn : ℝ) * Real.log (1 / a)) := by
      apply Real.one_le_exp
      have : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
      rw [nn_real]; positivity
    linarith
  · have hb := (NN_bounds ha ha1).2
    have hL : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
    have hE : 0 < Real.exp ((nn : ℝ) * Real.log (1 / a)) := Real.exp_pos _
    have h4 : 2 * (NN a : ℝ) ≤ 4 * Real.exp ((nn : ℝ) * Real.log (1 / a)) := by linarith
    have hpos : 0 < 2 * (NN a : ℝ) := by
      have := (NN_bounds ha ha1).1
      have := Real.exp_pos ((nn : ℝ) * Real.log (1 / a)); linarith
    calc Real.log (2 * (NN a : ℝ)) ≤ Real.log (4 * Real.exp ((nn : ℝ) * Real.log (1 / a))) := Real.log_le_log hpos h4
      _ = Real.log 4 + (nn : ℝ) * Real.log (1 / a) := by rw [Real.log_mul (by norm_num) hE.ne', Real.log_exp]
      _ ≤ 2 + Real.log (1 / a) := by
        have h1 : Real.log 4 ≤ 2 := by
          have : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          rw [this]; have := Real.log_two_lt_d9; linarith
        have h2 : (nn : ℝ) * Real.log (1 / a) ≤ Real.log (1 / a) := by
          rw [nn_real]; nlinarith
        linarith

noncomputable def Whf (c : ℝ) (κ : ℝ → ℝ) (a : ℝ) : ℝ := c * (κ a ^ 2 * Real.log (2 * (NN a : ℝ)))
noncomputable def Wf (κ : ℝ → ℝ) (R : ℝ → ℕ) (a : ℝ) : ℕ := ⌈24 * κ a ^ 2 * (R a : ℝ) * Cov.cR (R a)⌉₊ + 1
noncomputable def rf (K0 : ℕ) (Wh : ℝ → ℝ) (a : ℝ) : ℕ := ⌈((K0 : ℝ) + 1000) * Wh a * Real.log (1 / a)⌉₊ + 5
noncomputable def k0f (K0 : ℕ) (θ' : ℝ) : ℕ := ⌈((K0 : ℝ) + 100) / (θ' / 2)⌉₊
noncomputable def varrho (k0 : ℕ) (r : ℕ) : ℕ := k0 * (2 * r + 4) + 3 * r + 12
noncomputable def A4f (CA : ℝ) (a : ℝ) : ℕ := ⌈CA * (1 / a) ^ 4⌉₊
noncomputable def pminf (dm K0 : ℕ) (κ Wh Bh : ℝ → ℝ) (a : ℝ) : ℝ :=
  4 * Real.sqrt (Hmain dm (κ a) (Wh a) (Bh a)) + 8 * Real.sqrt (κ a * ((dm : ℝ) + 1) * ((K0 : ℝ) + 105) * Real.log (1 / a)) + 2

theorem PL_Whf {c : ℝ} {κ : ℝ → ℝ} (hκ : PL κ) : PL (Whf c κ) :=
  PL.mul (PL.const c) (PL.mul (PL.pow hκ 2) PL_logN)

theorem PL_Wf {κ : ℝ → ℝ} {R : ℝ → ℕ} (hκ : PL κ) (hR : PL (fun a => (R a : ℝ))) :
    PL (fun a => (Wf κ R a : ℝ)) := by
  have hg : PL (fun a => 24 * κ a ^ 2 * (R a : ℝ) * (3 * (2 * (R a : ℝ) + 1) ^ 3) + 2) := by
    have h1 : PL (fun a => 24 * κ a ^ 2 * (R a : ℝ)) := PL.mul (PL.mul (PL.const 24) (PL.pow hκ 2)) hR
    have h2 : PL (fun a => 3 * (2 * (R a : ℝ) + 1) ^ 3) :=
      PL.mul (PL.const 3) (PL.pow (PL.add (PL.mul (PL.const 2) hR) (PL.const 1)) 3)
    exact PL.add (PL.mul h1 h2) (PL.const 2)
  refine PL.natcast_le hg (fun a ha ha1 => ?_)
  unfold Wf Cov.cR
  have h0 : 0 ≤ 24 * κ a ^ 2 * (R a : ℝ) * (3 * (2 * (R a : ℝ) + 1) ^ 3) := by positivity
  have := Nat.ceil_lt_add_one h0
  push_cast
  linarith

theorem PL_rf {K0 : ℕ} {Wh : ℝ → ℝ} (hW : PL Wh) (hW0 : ∀ a, 0 < a → a < 1 → 0 ≤ Wh a) :
    PL (fun a => (rf K0 Wh a : ℝ)) := by
  have hg : PL (fun a => ((K0 : ℝ) + 1000) * Wh a * Real.log (1 / a) + 6) :=
    PL.add (PL.mul (PL.mul (PL.const _) hW) PL.logInv) (PL.const 6)
  refine PL.natcast_le hg (fun a ha ha1 => ?_)
  unfold rf
  have hL : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  have h0 : 0 ≤ ((K0 : ℝ) + 1000) * Wh a * Real.log (1 / a) := by
    have := hW0 a ha ha1; positivity
  have := Nat.ceil_lt_add_one h0
  push_cast
  linarith

theorem PL_varrho {k0 : ℕ} {r : ℝ → ℕ} (hr : PL (fun a => (r a : ℝ))) :
    PL (fun a => (varrho k0 (r a) : ℝ)) := by
  have : PL (fun a => (k0 : ℝ) * (2 * (r a : ℝ) + 4) + 3 * (r a : ℝ) + 12) :=
    PL.add (PL.add (PL.mul (PL.const _) (PL.add (PL.mul (PL.const 2) hr) (PL.const 4))) (PL.mul (PL.const 3) hr)) (PL.const 12)
  refine PL.of_cast_le this (fun a _ _ => Nat.cast_nonneg _) (fun a _ _ => le_of_eq ?_)
  unfold varrho; push_cast; ring

theorem PL_Hmain {dm : ℕ} {κ Wh Bh : ℝ → ℝ} (hκ : PL κ) (hW : PL Wh) (hB : PL Bh) :
    PL (fun a => Hmain dm (κ a) (Wh a) (Bh a)) := by
  unfold Hmain
  have h1 : PL (fun a => 4 * (dm : ℝ) * 810000 * (2 * κ a) ^ 4 * Wh a ^ 3 * Bh a ^ 2) :=
    PL.mul (PL.mul (PL.mul (PL.const _) (PL.pow (PL.mul (PL.const 2) hκ) 4)) (PL.pow hW 3)) (PL.pow hB 2)
  exact PL.add (PL.add h1 (PL.const _)) (PL.const 2)

theorem PL_pmin {dm K0 : ℕ} {κ Wh Bh : ℝ → ℝ} (hκ : PL κ) (hW : PL Wh) (hB : PL Bh) :
    PL (pminf dm K0 κ Wh Bh) := by
  unfold pminf
  have h1 := PL.sqrt (PL_Hmain (dm := dm) hκ hW hB)
  have h2 : PL (fun a => κ a * ((dm : ℝ) + 1) * ((K0 : ℝ) + 105) * Real.log (1 / a)) :=
    PL.mul (PL.mul (PL.mul hκ (PL.const _)) (PL.const _)) PL.logInv
  have h3 := PL.sqrt h2
  exact PL.add (PL.add (PL.mul (PL.const 4) h1) (PL.mul (PL.const 8) h3)) (PL.const 2)

end NumSat
end UVLean
