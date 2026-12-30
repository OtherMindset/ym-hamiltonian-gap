/- Reply 27 §3, fact 1 (part 2): `r_z` and `r̃_z` depend only on `x` near `z`. No `sorry`. -/
import LongTable.S11w4

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {n : Tor} [∀ i, NeZero (n i)] (Lg : LieData G)

open Classical in
theorem rz_congr {R : ℕ} (N : ℕ) (jf : Lg.𝔤 → ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (ω : (CubeLink R → G) → ℝ) (g : ℝ) (v : Conf n G) (x x' : Link n → Lg.𝔤) (z : Site n)
    (hx : ∀ e ∈ Bx (R + 1), ∀ ν, x (z + dsp n e, ν) = x' (z + dsp n e, ν)) :
    rz Lg N jf m ω g v x z = rz Lg N jf m ω g v x' z := by
  have hU : ∀ e ∈ Bx (R + 1), ∀ ν, Uxv Lg g v x (z + dsp n e, ν) = Uxv Lg g v x' (z + dsp n e, ν) := by
    intro e he ν; simp only [Uxv, hx e he ν]
  have hUR : ∀ e ∈ Bx R, ∀ ν, Uxv Lg g v x (z + dsp n e, ν) = Uxv Lg g v x' (z + dsp n e, ν) :=
    fun e he ν => hU e (Bx_mono (Nat.le_succ R) he) ν
  have z0 : z + dsp n (0 : Fin 3 → ℤ) = z := by
    have : dsp n (0 : Fin 3 → ℤ) = 0 := by funext i; simp [dsp]
    rw [this, add_zero]
  have h0 : (0 : Fin 3 → ℤ) ∈ Bx R := by rw [mem_Bx]; intro k; simp
  have hF : ∀ I, Fch Lg (Uxv Lg g v x) z I = Fch Lg (Uxv Lg g v x') z I := fun I => by
    have := Fch_congr Lg R _ _ z 0 h0 I hU
    rwa [z0] at this
  have hL : ∀ e ∈ Bx R, ∀ I, Lc Lg g v x (z + dsp n e) I = Lc Lg g v x' (z + dsp n e) I := fun e he I => by
    simp only [Lc, L0_congr Lg R v x x' z e he I hx]
  have hL0 : ∀ I, Lc Lg g v x z I = Lc Lg g v x' z I := fun I => by
    have := hL 0 h0 I
    rwa [z0] at this
  have hom : omegaAt ω (Uxv Lg g v x) z = omegaAt ω (Uxv Lg g v x') z := by
    unfold omegaAt
    congr 1
    funext l
    have e1 : z + (fun i => ((l.1.1 i : ℕ) : ZMod (n i))) = z + dsp n (fun i => ((l.1.1 i : ℕ) : ℤ)) := by
      congr 1; funext i; simp [dsp]
    rw [e1]
    refine hU _ ?_ _
    rw [mem_Bx]; intro k
    have := l.2.1 k
    push_cast; omega
  have hj : ∀ μ, (if Blk.isFree N (z, μ) then Real.log (jf (g • x (z, μ))) else 0) =
      (if Blk.isFree N (z, μ) then Real.log (jf (g • x' (z, μ))) else 0) := fun μ => by
    have := hx 0 (by rw [mem_Bx]; intro k; simp only [Pi.zero_apply]; omega) μ
    rw [z0] at this
    rw [this]
  unfold rz
  rw [hom]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun d hd => ?_
      have hdR : d ∈ Bx R := hd
      rw [hF I, Fch_congr Lg R _ _ z d hdR J hU, Tst_congr R _ _ z d hdR hUR, hL0 I, hL d hdR J]
  · exact Finset.sum_congr rfl fun μ _ => hj μ

open Classical in
theorem rtz_congr {R : ℕ} (N : ℕ) (jf : Lg.𝔤 → ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (ω : (CubeLink R → G) → ℝ) (g : ℝ) (v : Conf n G) (x x' : Link n → Lg.𝔤) (z : Site n)
    (hx0 : ∀ l, ¬ Blk.isFree N l → x l = 0) (hx0' : ∀ l, ¬ Blk.isFree N l → x' l = 0)
    (hx : ∀ e ∈ Bx (4 * R + 4), ∀ ν, Blk.isFree N (z + dsp n e, ν) → x (z + dsp n e, ν) = x' (z + dsp n e, ν)) :
    rtz Lg N jf m ω g v x z = rtz Lg N jf m ω g v x' z := by
  have hxa : ∀ e ∈ Bx (4 * R + 4), ∀ ν, x (z + dsp n e, ν) = x' (z + dsp n e, ν) := by
    intro e he ν
    by_cases hf : Blk.isFree N (z + dsp n e, ν)
    · exact hx e he ν hf
    · rw [hx0 _ hf, hx0' _ hf]
  have hcond : (∀ e ∈ Bx (4 * R + 4), ∀ ν, Blk.isFree N (z + dsp n e, ν) → ‖x (z + dsp n e, ν)‖ ≤ (N : ℝ) ^ 4) ↔
      (∀ e ∈ Bx (4 * R + 4), ∀ ν, Blk.isFree N (z + dsp n e, ν) → ‖x' (z + dsp n e, ν)‖ ≤ (N : ℝ) ^ 4) := by
    constructor
    · intro h e he ν hf; rw [← hxa e he ν]; exact h e he ν hf
    · intro h e he ν hf; rw [hxa e he ν]; exact h e he ν hf
  unfold rtz
  by_cases hc : (∀ e ∈ Bx (4 * R + 4), ∀ ν, Blk.isFree N (z + dsp n e, ν) → ‖x (z + dsp n e, ν)‖ ≤ (N : ℝ) ^ 4)
  · rw [if_pos hc, if_pos (hcond.1 hc)]
    exact rz_congr Lg N jf m ω g v x x' z fun e he ν =>
      hxa e (Bx_mono (by omega) he) ν
  · have hc' : ¬ (∀ e ∈ Bx (4 * R + 4), ∀ ν, Blk.isFree N (z + dsp n e, ν) → ‖x' (z + dsp n e, ν)‖ ≤ (N : ℝ) ^ 4) := fun h => hc (hcond.2 h)
    rw [if_neg hc, if_neg hc']

end Ext
end Lat3
end UVLean
