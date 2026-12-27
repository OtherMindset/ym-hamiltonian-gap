/- Section 7, job C (part 3): pullback of a torus configuration to `ℤ³`.  No `sorry`. -/
import LongTable.S7c2

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G]

theorem dsp_add' (n : Tor) (a b : ZP) : dsp n (a + b) = dsp n a + dsp n b := by
  funext i; simp [dsp]

theorem dsp_sub' (n : Tor) (a b : ZP) : dsp n (a - b) = dsp n a - dsp n b := by
  funext i; simp [dsp]

theorem dsp_eZ (n : Tor) (μ : Fin 3) : dsp n (eZ μ) = ee n μ := by
  funext i
  by_cases h : i = μ
  · subst h; simp [dsp, ee, eZ_apply]
  · simp [dsp, ee, eZ_apply, h, Pi.single_eq_of_ne h]

theorem dsp_nsmul (n : Tor) (j : ℕ) (a : ZP) : dsp n (j • a) = j • dsp n a := by
  funext i; simp [dsp]

theorem dsp_zsmul (n : Tor) (j : ℤ) (a : ZP) : dsp n (j • a) = j • dsp n a := by
  funext i; simp [dsp]

/-- the configuration seen from the site `x`: `(pull x U)(p, μ) = U(x + p, μ)` -/
def pull (n : Tor) (x : Site n) (U : Conf n G) : ZC G := fun p μ => U (x + dsp n p, μ)

theorem pull_hol (n : Tor) (x : Site n) (U : Conf n G) (p : ZP) (I : Fin 3) :
    hol U (x + dsp n p) I = holZ (pull n x U) p I := by
  unfold hol holZ pull shift
  simp only [dsp_add', dsp_eZ, ← add_assoc]

theorem pull_seg (n : Tor) (x : Site n) (U : Conf n G) (w : ZP) (μ : Fin 3) (k : ℤ) :
    seg U (x + dsp n w) μ k = segZ (pull n x U) w μ k := by
  unfold seg segZ pull
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [dsp_add', dsp_nsmul, dsp_eZ, add_assoc]
  · simp only [hk, ↓reduceIte]
    congr 1
    apply List.map_congr_left
    intro j _
    rw [dsp_sub', dsp_nsmul, dsp_eZ, ← add_sub_assoc]

theorem pull_raw (n : Tor) (x : Site n) (U : Conf n G) (w d : ZP) :
    rawPath U (x + dsp n w) d = rawZ (pull n x U) w d := by
  unfold rawPath rawZ
  have e1 : x + dsp n w + d 0 • ee n 0 = x + dsp n (w + d 0 • eZ 0) := by
    rw [dsp_add', dsp_zsmul, dsp_eZ, add_assoc]
  have e2 : x + dsp n (w + d 0 • eZ 0) + d 1 • ee n 1 = x + dsp n (w + d 0 • eZ 0 + d 1 • eZ 1) := by
    rw [dsp_add' n (w + d 0 • eZ 0), dsp_zsmul, dsp_eZ, add_assoc]
  rw [pull_seg, e1, pull_seg, e2, pull_seg]

theorem pull_Tst (n : Tor) (x : Site n) (U : Conf n G) (w d : ZP) :
    Tst U (x + dsp n w) d = TstZ (pull n x U) w d := by
  classical
  unfold Tst TstZ
  by_cases h : lexPos d
  · simp only [h, ↓reduceIte]; exact pull_raw n x U w d
  · simp only [h, ↓reduceIte]
    rw [← pull_raw, dsp_add', add_assoc]

end Cube7
end Lat3
end UVLean
