/- Section 7, job C (part 13): extension of a cube configuration to `ℤ³`, locality of `E`.
   No `sorry`. -/
import LongTable.S7c11
import LongTable.ActionClass

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

theorem planeDirs_ne (I : Fin 3) : (planeDirs I).1 ≠ (planeDirs I).2 := by
  fin_cases I <;> simp [planeDirs]

theorem holZ_congr (W : ℤ) (L L' : ZC G) (hL : ∀ p μ, InCube W p μ → L p μ = L' p μ)
    (z : ZP) (hz : Int1 W z) (I : Fin 3) : holZ L z I = holZ L' z I := by
  unfold holZ
  have hne := planeDirs_ne I
  have a1 : InCube W z (planeDirs I).1 := inCube_of_int1 hz _
  have a2 : InCube W z (planeDirs I).2 := inCube_of_int1 hz _
  have a3 : InCube W (z + eZ (planeDirs I).1) (planeDirs I).2 := by
    refine ⟨fun i => ?_, ?_⟩
    · have := hz i
      simp only [Pi.add_apply, eZ_apply]; split_ifs <;> omega
    · have := hz (planeDirs I).2
      simp only [Pi.add_apply, eZ_apply]; rw [if_neg (Ne.symm hne)]; omega
  have a4 : InCube W (z + eZ (planeDirs I).2) (planeDirs I).1 := by
    refine ⟨fun i => ?_, ?_⟩
    · have := hz i
      simp only [Pi.add_apply, eZ_apply]; split_ifs <;> omega
    · have := hz (planeDirs I).1
      simp only [Pi.add_apply, eZ_apply]; rw [if_neg hne]; omega
  rw [hL _ _ a1, hL _ _ a2, hL _ _ a3, hL _ _ a4]

theorem phiZ_congr (Lg : LieData G) (W : ℤ) (L L' : ZC G) (hL : ∀ p μ, InCube W p μ → L p μ = L' p μ)
    (z : ZP) (hz : Int1 W z) (i : Fin 3) : phiZ Lg L z i = phiZ Lg L' z i := by
  unfold phiZ; rw [holZ_congr W L L' hL z hz]

theorem PZ_congr (Lg : LieData G) (W : ℤ) (L L' : ZC G) (hL : ∀ p μ, InCube W p μ → L p μ = L' p μ)
    (z d : ZP) (hz : Int1 W z) (hzd : Int1 W (z + d)) (i j : Fin 3) :
    PZ Lg L z i j d = PZ Lg L' z i j d := by
  unfold PZ
  rw [phiZ_congr Lg W L L' hL z hz, phiZ_congr Lg W L L' hL (z + d) hzd,
    TstZ_congr W L L' hL z d (ptIn_of_int1 hz) (ptIn_of_int1 hzd)]

/-- **locality of `E`** -/
theorem EZ_congr (Lg : LieData G) (R : ℕ) (W : ℤ) (τ σ : Fin 3 → ZP → ℝ)
    (hτ : ∀ i d, τ i d ≠ 0 → d ∈ Bx R) (hσ : ∀ j d, σ j d ≠ 0 → d ∈ Bx R)
    (L L' : ZC G) (hL : ∀ p μ, InCube W p μ → L p μ = L' p μ) (q : ZP) (hq : Marg R W q) :
    EZ Lg τ σ L q = EZ Lg τ σ L' q := by
  unfold EZ
  rw [EP_box τ σ R _ q hτ hσ, EP_box τ σ R _ q hτ hσ]
  have i_q : Int1 W q := int1_near hq _ (by intro k; omega)
  have i_qe : ∀ j, Int1 W (q + eZ j) := fun j => int1_near hq _ (by
    intro k; simp only [Pi.add_apply, eZ_apply]; split_ifs <;> omega)
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun d hd => ?_))
    have hd' := (mem_Bx R d).1 hd
    have i_z : Int1 W (q - d) := int1_near hq _ (by
      intro k; have := hd' k; simp only [Pi.sub_apply]; omega)
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e1 : q - d + (d + eZ j) = q + eZ j := by abel
    have e2 : q - d + d = q := by abel
    rw [PZ_congr Lg W L L' hL _ _ i_z (by rw [e1]; exact i_qe j), PZ_congr Lg W L L' hL _ _ i_z (by rw [e2]; exact i_q)]
  · refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun d hd => ?_))
    have hd' := (mem_Bx R d).1 hd
    have i_d : Int1 W (q + d) := int1_near hq _ (by
      intro k; have := hd' k; simp only [Pi.add_apply]; omega)
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e1 : q + eZ i + (d - eZ i) = q + d := by abel
    rw [PZ_congr Lg W L L' hL _ _ (i_qe i) (by rw [e1]; exact i_d), PZ_congr Lg W L L' hL _ _ i_q i_d]

end Cube7
end Lat3
end UVLean
