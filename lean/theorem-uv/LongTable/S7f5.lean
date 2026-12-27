/- Section 7, job F (part 5): the division lemmas K1 and K2.  No `sorry`. -/
import LongTable.S7f4

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem supNorm_eps (i : Fin 3) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) : supNorm (ε • eZ i) ≤ 1 := by
  unfold supNorm
  apply Finset.sup_le
  intro k _
  rcases hε with rfl | rfl <;> by_cases h : k = i <;> simp [eZ, Pi.single_apply, h]

theorem sp_dle {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (i : Fin 3) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    Sp (R + 1) (dl (ε • eZ i) f) := sp_dl (supNorm_eps i ε hε) hf

theorem iv_dl {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (i : Fin 3) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    iv i ε (dl (ε • eZ i) f) = f := by
  have hg : Sp (R + 1) (dl (ε • eZ i) f) := sp_dle hf i ε hε
  have hs : Sp (R + 1) (iv i ε (dl (ε • eZ i) f)) :=
    iv_sp hg i ε hε (fun x => lsum_dl_self hf i ε x)
  have h0 : dl (ε • eZ i) (iv i ε (dl (ε • eZ i) f) - f) = 0 := by
    rw [dl_sub, dl_iv hg i ε hε]; funext x; simp
  have := dl_inj (sp_sub hs (sp_mono (Nat.le_succ R) hf)) i ε hε h0
  have h2 := sub_eq_zero.mp this
  exact h2

/-- K1: if `δ × v = 0` then `v = δ ρ`, with `ρ = δ₁⁻¹ v₁` -/
theorem K1 {R : ℕ} {B : ℝ} (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (v0 v1 v2 : ZP → ℝ)
    (h0 : Sp R v0) (h1 : Sp R v1) (h2 : Sp R v2)
    (c0 : dl (ε • eZ 1) v2 - dl (ε • eZ 2) v1 = 0)
    (c1 : dl (ε • eZ 2) v0 - dl (ε • eZ 0) v2 = 0)
    (c2 : dl (ε • eZ 0) v1 - dl (ε • eZ 1) v0 = 0) :
    v0 = dl (ε • eZ 0) (iv 0 ε v0) ∧ v1 = dl (ε • eZ 1) (iv 0 ε v0) ∧
      v2 = dl (ε • eZ 2) (iv 0 ε v0) ∧ Sp R (iv 0 ε v0) := by
  -- `E₀ v₀ = 0`
  have hE : Ei 0 v0 = 0 := by
    have e1 := congrArg (Ei 0) c2
    rw [Ei_sub (sp_dle h1 0 ε hε) (sp_dle h0 1 ε hε), Ei_dl_self h1 0 ε,
      Ei_dl_other h0 0 1 (by decide) ε] at e1
    have e2 : Ei 0 (0 : ZP → ℝ) = 0 := by funext x; simp [Ei, lsum]
    rw [e2] at e1
    have e3 : dl (ε • eZ 1) (Ei 0 v0) = 0 := by
      funext x
      have := congrFun e1 x
      simp only [Pi.sub_apply, Pi.zero_apply] at this ⊢
      linarith [this]
    exact dl_inj (Ei_sp h0 0) 1 ε hε e3
  have hls : ∀ x, lsum 0 v0 x = 0 := lsum_zero_of_Ei hE
  have hρ := dl_iv h0 0 ε hε
  have hρs : Sp R (iv 0 ε v0) := iv_sp h0 0 ε hε hls
  refine ⟨hρ.symm, ?_, ?_, hρs⟩
  · have hz : dl (ε • eZ 0) (v1 - dl (ε • eZ 1) (iv 0 ε v0)) = 0 := by
      rw [dl_sub, dl_comm, hρ]; rw [sub_eq_zero.mp c2]; simp
    have := dl_inj (sp_sub (sp_mono (Nat.le_succ R) h1) (sp_dle hρs 1 ε hε)) 0 ε hε hz
    exact (sub_eq_zero.mp this)
  · have hz : dl (ε • eZ 0) (v2 - dl (ε • eZ 2) (iv 0 ε v0)) = 0 := by
      rw [dl_sub, dl_comm, hρ]
      have := sub_eq_zero.mp c1
      rw [← this]; simp
    have := dl_inj (sp_sub (sp_mono (Nat.le_succ R) h2) (sp_dle hρs 2 ε hε)) 0 ε hε hz
    exact (sub_eq_zero.mp this)

end SymF
end Lat3
end UVLean
