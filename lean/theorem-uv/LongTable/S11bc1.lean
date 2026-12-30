/- Reply 28 (B3 lift), step 10: for `U = Ucfg N 1 Vb`, `L⁰_U a^♯` is supported on the far corners, where it is
the coarse `L⁰_{Vb} a`; and the fine plaquette holonomy is the coarse one there. No `sorry`. -/
import LongTable.S11bb9

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n n' : Tor}

theorem L0_Ucfg_asharpL (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (Vb : Conf n G) (a : Link n → Lg.𝔤) (z : Site n') (I : Fin 3) :
    Ext.L0 Lg (Ucfg N (1 : Link n' → G) Vb) (asharpL Lg N a) z I =
      if rm N z (planeDirs I).1 + 1 = N ∧ rm N z (planeDirs I).2 + 1 = N then
        Ext.L0 Lg Vb a (csS N z) I else 0 := by
  have hne := planeDirs_ne I
  set μ := (planeDirs I).1 with hμ
  set ν := (planeDirs I).2 with hν
  have rmμ : rm N (shift ν z) μ = rm N z μ := by
    rw [shift_rm N hN h hn]; simp [hne]
  have rmν : rm N (shift μ z) ν = rm N z ν := by
    rw [shift_rm N hN h hn]; simp [hne.symm]
  have cμ := csS_shift N hN h hn μ z
  have cν := csS_shift N hN h hn ν z
  unfold Ext.L0
  simp only [← hμ, ← hν]
  simp only [asharpL, Ucfg_one, cl, rmμ, rmν]
  have lt1 : ∀ x, rm N z x < N := fun x => Nat.mod_lt _ hN
  by_cases a1 : rm N z μ + 1 = N <;> by_cases b1 : rm N z ν + 1 = N
  · have a' : ¬ (rm N z μ + 1 < N) := by omega
    have b' : ¬ (rm N z ν + 1 < N) := by omega
    simp only [a1, b1, and_self, if_true, cμ, cν, a', b', if_false]
    simp only [lt_self_iff_false, ite_false]
  · have b' : (rm N z ν + 1 < N) := by have := lt1 ν; omega
    simp only [a1, b1, and_false, if_true, if_false, cν, b']
    simp
  · have a' : (rm N z μ + 1 < N) := by have := lt1 μ; omega
    simp only [a1, b1, false_and, if_true, if_false, cμ, a']
    simp
  · simp [a1, b1]

end Blk
end Lat3
end UVLean
