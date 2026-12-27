/- Section 7, job F (part 6): K2.  No `sorry`. -/
import LongTable.S7f5

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem Ei_zero (i : Fin 3) : Ei i (0 : ZP → ℝ) = 0 := by
  funext x; simp [Ei, lsum]

/-- the solution of K2: `a = δ₂⁻¹ E₀ r₁`, `b = δ₀⁻¹ (r₁ - E₀ r₁)`, `c = δ₀⁻¹ (r₂ - E₀ r₂)` -/
noncomputable def K2a (ε : ℤ) (r1 : ZP → ℝ) : ZP → ℝ := iv 2 ε (Ei 0 r1)
noncomputable def K2b (ε : ℤ) (r1 : ZP → ℝ) : ZP → ℝ := iv 0 ε (r1 - Ei 0 r1)

theorem Ei_proj_zero {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (i : Fin 3) : Ei i (f - Ei i f) = 0 := by
  rw [Ei_sub hf (Ei_sp hf i), Ei_idem]; funext x; simp

/-- K2: if `∑ δ_i r_i = 0` then `r = δ × s`, with `s = (a, c, -b)` -/
theorem K2 {R : ℕ} (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (r0 r1 r2 : ZP → ℝ)
    (h0 : Sp R r0) (h1 : Sp R r1) (h2 : Sp R r2)
    (hdiv : dl (ε • eZ 0) r0 + dl (ε • eZ 1) r1 + dl (ε • eZ 2) r2 = 0) :
    r0 = -dl (ε • eZ 1) (K2b ε r1) - dl (ε • eZ 2) (K2b ε r2) ∧
    r1 = dl (ε • eZ 2) (K2a ε r1) + dl (ε • eZ 0) (K2b ε r1) ∧
    r2 = dl (ε • eZ 0) (K2b ε r2) - dl (ε • eZ 1) (K2a ε r1) ∧
    Sp R (K2a ε r1) ∧ Sp R (K2b ε r1) ∧ Sp R (K2b ε r2) := by
  have hs1 : Sp R (Ei 0 r1) := Ei_sp h1 0
  have hs2 : Sp R (Ei 0 r2) := Ei_sp h2 0
  -- S1
  have S1 : dl (ε • eZ 1) (Ei 0 r1) + dl (ε • eZ 2) (Ei 0 r2) = 0 := by
    have e := congrArg (Ei 0) hdiv
    rw [Ei_add (sp_add (sp_dle h0 0 ε hε) (sp_dle h1 1 ε hε)) (sp_dle h2 2 ε hε),
      Ei_add (sp_dle h0 0 ε hε) (sp_dle h1 1 ε hε), Ei_dl_self h0 0 ε,
      Ei_dl_other h1 0 1 (by decide) ε, Ei_dl_other h2 0 2 (by decide) ε, Ei_zero] at e
    funext x
    have := congrFun e x
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
    linarith [this]
  -- S2
  have S2 : Ei 2 (Ei 0 r1) = 0 := by
    have e := congrArg (Ei 2) S1
    rw [Ei_add (sp_dle hs1 1 ε hε) (sp_dle hs2 2 ε hε), Ei_dl_other hs1 2 1 (by decide) ε,
      Ei_dl_self hs2 2 ε, Ei_zero] at e
    have e3 : dl (ε • eZ 1) (Ei 2 (Ei 0 r1)) = 0 := by
      funext x
      have := congrFun e x
      simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
      linarith [this]
    exact dl_inj (Ei_sp hs1 2) 1 ε hε e3
  have hlsa : ∀ x, lsum 2 (Ei 0 r1) x = 0 := lsum_zero_of_Ei S2
  have ha : dl (ε • eZ 2) (K2a ε r1) = Ei 0 r1 := dl_iv hs1 2 ε hε
  have hasp : Sp R (K2a ε r1) := iv_sp hs1 2 ε hε hlsa
  -- S4
  have S4 : Ei 0 r2 + dl (ε • eZ 1) (K2a ε r1) = 0 := by
    have hz : dl (ε • eZ 2) (Ei 0 r2 + dl (ε • eZ 1) (K2a ε r1)) = 0 := by
      rw [dl_add, dl_comm (ε • eZ 2) (ε • eZ 1), ha]
      funext x
      have := congrFun S1 x
      simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
      linarith [this]
    exact dl_inj (sp_add (sp_mono (Nat.le_succ R) hs2) (sp_dle hasp 1 ε hε)) 2 ε hε hz
  have hq1 : Ei 0 (r1 - Ei 0 r1) = 0 := Ei_proj_zero h1 0
  have hq2 : Ei 0 (r2 - Ei 0 r2) = 0 := Ei_proj_zero h2 0
  have hb : dl (ε • eZ 0) (K2b ε r1) = r1 - Ei 0 r1 := dl_iv (sp_sub h1 hs1) 0 ε hε
  have hc : dl (ε • eZ 0) (K2b ε r2) = r2 - Ei 0 r2 := dl_iv (sp_sub h2 hs2) 0 ε hε
  have hbsp : Sp R (K2b ε r1) := iv_sp (sp_sub h1 hs1) 0 ε hε (lsum_zero_of_Ei hq1)
  have hcsp : Sp R (K2b ε r2) := iv_sp (sp_sub h2 hs2) 0 ε hε (lsum_zero_of_Ei hq2)
  refine ⟨?_, ?_, ?_, hasp, hbsp, hcsp⟩
  · have hz : dl (ε • eZ 0) (r0 + dl (ε • eZ 1) (K2b ε r1) + dl (ε • eZ 2) (K2b ε r2)) = 0 := by
      rw [dl_add, dl_add, dl_comm (ε • eZ 0) (ε • eZ 1), dl_comm (ε • eZ 0) (ε • eZ 2), hb, hc,
        dl_sub, dl_sub]
      funext x
      have e1 := congrFun hdiv x
      have e2 := congrFun S1 x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e1 e2 ⊢
      linarith [e1, e2]
    have hsp : Sp (R + 1) (r0 + dl (ε • eZ 1) (K2b ε r1) + dl (ε • eZ 2) (K2b ε r2)) :=
      sp_add (sp_add (sp_mono (Nat.le_succ R) h0) (sp_dle hbsp 1 ε hε)) (sp_dle hcsp 2 ε hε)
    have := dl_inj hsp 0 ε hε hz
    funext x
    have e := congrFun this x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at e ⊢
    linarith [e]
  · rw [ha, hb]; funext x; simp
  · rw [hc]
    funext x
    have e := congrFun S4 x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e ⊢
    linarith [e]

end SymF
end Lat3
end UVLean
