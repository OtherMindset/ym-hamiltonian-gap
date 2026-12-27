/- Section 7, job E (part 20): from `ℤ³` to a large torus without wrap-around.  No `sorry`. -/
import LongTable.S7e19
import LongTable.ActionClass

open Finset UVLean.Lat3.Cube7 ComplexConjugate Filter Topology

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymE

/-- reduction of an integer point modulo `M` -/
def cs {M : ℕ} (y : ZP) : TZ M := fun l => ((y l : ℤ) : ZMod M)

theorem shZ_cs {M : ℕ} (d y : ZP) : shZ d (cs y : TZ M) = cs (y + d) := by
  funext l; simp [shZ, cs]

theorem cs_eq {M : ℕ} (B R : ℕ) (hM : 2 * B + R < M) (y y' d : ZP) (hy : y ∈ Bx B) (hy' : y' ∈ Bx B)
    (hd : d ∈ Bx R) (h : (cs y' : TZ M) = cs (y + d)) : y' = y + d := by
  rw [mem_Bx] at hy hy' hd
  funext l
  have h1 : ((y' l : ℤ) : ZMod M) = (((y + d) l : ℤ) : ZMod M) := congrFun h l
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have h2 := hy l; have h3 := hy' l; have h4 := hd l
  simp only [Pi.add_apply] at h1 ⊢
  have h5 : (y l + d l - y' l) = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd h1 ?_
    rw [abs_lt]; constructor <;> omega
  omega

/-- the pushforward of `φ` to the torus -/
def fM (M : ℕ) [NeZero M] (B : ℕ) (φ : ZP × Fin 3 →₀ ℝ) : TZ M → Fin 3 → ℝ :=
  fun z I => ∑ y ∈ Bx B, if (cs y : TZ M) = z then φ (y, I) else 0

theorem fM_cs (M : ℕ) [NeZero M] (B R : ℕ) (hM : 2 * B + R < M) (φ : ZP × Fin 3 →₀ ℝ)
    (hB : ∀ u ∈ φ.support, u.1 ∈ Bx B) (y d : ZP) (hy : y ∈ Bx B) (hd : d ∈ Bx R) (J : Fin 3) :
    fM M B φ (cs (y + d)) J = φ (y + d, J) := by
  unfold fM
  have : ∀ y' ∈ Bx B, (if (cs y' : TZ M) = cs (y + d) then φ (y', J) else 0)
      = if y' = y + d then φ (y', J) else 0 := by
    intro y' hy'
    by_cases h : y' = y + d
    · subst h; simp
    · have : ¬ ((cs y' : TZ M) = cs (y + d)) := fun hh => h (cs_eq B R hM y y' d hy hy' hd hh)
      simp [h, this]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (Bx B) (y + d)]
  by_cases hm : y + d ∈ Bx B
  · simp [hm]
  · have : φ (y + d, J) = 0 := by
      by_contra hne
      exact hm (hB _ (Finsupp.mem_support_iff.2 hne))
    simp [hm, this]

theorem sum_fM (M : ℕ) [NeZero M] (B : ℕ) (φ : ZP × Fin 3 →₀ ℝ) (I : Fin 3) (G : TZ M → ℝ) :
    ∑ z, fM M B φ z I * G z = ∑ y ∈ Bx B, φ (y, I) * G (cs y) := by
  unfold fM
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ (cs y)]
  simp

theorem pair_torus (M : ℕ) [NeZero M] (B R : ℕ) (hM : 2 * B + R < M) (φ : ZP × Fin 3 →₀ ℝ)
    (hB : ∀ u ∈ φ.support, u.1 ∈ Bx B) (d : ZP) (hd : d ∈ Bx R) (I J : Fin 3) :
    ∑ z, fM M B φ z I * fM M B φ (shZ d z) J = ∑ y ∈ Bx B, φ (y, I) * φ (y + d, J) := by
  rw [sum_fM M B φ I (fun z => fM M B φ (shZ d z) J)]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [shZ_cs, fM_cs M B R hM φ hB y d hy hd J]

end SymE
end Lat3
end UVLean
