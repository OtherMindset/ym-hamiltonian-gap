/- Reply 30, item 2 (part 3): `NumS` from `Num.ns`, the side condition `2ϱ+3 ≤ n i`.  No `sorry`. -/
import LongTable.S12t27

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace NumSat
open Lat3 Blk UVLean.Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

instance NN_neZero (a : ℝ) : NeZero (NN a) := ⟨by unfold NN; exact pow_ne_zero _ (by norm_num)⟩

theorem one_le_two_NN {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : (1:ℝ) ≤ 2 * (NN a : ℝ) := by
  have := (NN_bounds ha ha1).1
  have h1 : (1:ℝ) ≤ Real.exp ((nn : ℝ) * Real.log (1 / a)) := by
    apply Real.one_le_exp
    have : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
    rw [nn_real]; positivity
  linarith

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- `NumS` from a kernel and the real inequalities `NumSReal` -/
def numS_of (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (N : ℕ) (s κ : ℝ) (W : ℕ) (hm : KernelOK κ R m) (hns : NumSReal Lg.ρ E.C κ W R N s) :
    NumS Lg E E3 hρ R m N s :=
  ⟨κ, hns.hκ, W, hm, hns.hW1, hns.hW, hns.hs0, hns.hsmall, hns.hs'⟩

theorem side_ev {ϱ : ℝ → ℕ} (hϱ : PL (fun a => (ϱ a : ℝ))) :
    Ev (fun a => 2 * (ϱ a : ℝ) + 3 ≤ a ^ (-(26 * (nn : ℝ)))) := by
  have h1 := hϱ (13 * (nn : ℝ)) (by rw [nn_real]; norm_num)
  have h2 := Ev.large (Real.log 3 / (13 * (nn : ℝ)))
  refine (h1.and h2).mono (fun a ha ha1 ⟨hb, hL⟩ => ?_)
  have hn13 : (0:ℝ) < 13 * (nn : ℝ) := by rw [nn_real]; norm_num
  have e : a ^ (-(26 * (nn : ℝ))) = Real.exp (13 * (nn : ℝ) * Real.log (1 / a)) ^ 2 := by
    rw [Real.rpow_def_of_pos ha, one_div, Real.log_inv, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : (3:ℝ) ≤ Real.exp (13 * (nn : ℝ) * Real.log (1 / a)) := by
    have : Real.log 3 ≤ 13 * (nn : ℝ) * Real.log (1 / a) := by
      rw [div_le_iff₀ hn13] at hL; linarith
    calc (3:ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr this
  rw [e]
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at hb
  nlinarith

end NumSat
end UVLean
