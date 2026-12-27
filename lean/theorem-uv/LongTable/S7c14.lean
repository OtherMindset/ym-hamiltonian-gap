/- Section 7, job C (part 14): `extZ` and its relations with `holC`, the gauge action and the torus.
   No `sorry`. -/
import LongTable.S7c13

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

open Classical in
/-- extension of a cube configuration by `1` to all of `ℤ³` -/
noncomputable def extZ {R : ℕ} (c : CubeLink R → G) : ZC G := fun p μ =>
  if _ : (∀ i, 0 ≤ p i) then extC c ((fun i => (p i).toNat), μ) else 1

theorem extZ_of_nat {R : ℕ} (c : CubeLink R → G) (w : Fin 3 → ℕ) (p : ZP) (hp : ∀ i, p i = w i)
    (μ : Fin 3) : extZ c p μ = extC c (w, μ) := by
  have h : ∀ i, 0 ≤ p i := fun i => by rw [hp]; exact Int.natCast_nonneg _
  unfold extZ
  rw [dif_pos h]
  congr 2
  funext i; rw [hp]; simp

theorem cast_add_eZ (w : Fin 3 → ℕ) (μ i : Fin 3) :
    ((fun i => (w i : ℤ)) + eZ μ) i = ((((w + Pi.single μ (1 : ℕ) : Fin 3 → ℕ) i : ℕ)) : ℤ) := by
  simp only [Pi.add_apply, eZ_apply, Pi.single_apply]
  split_ifs <;> simp

theorem holZ_extZ {R : ℕ} (c : CubeLink R → G) (w : Fin 3 → ℕ) (I : Fin 3) :
    holZ (extZ c) (fun i => (w i : ℤ)) I = holC c w I := by
  unfold holZ holC
  rw [extZ_of_nat c w _ (fun i => rfl),
    extZ_of_nat c (w + Pi.single (planeDirs I).1 (1 : ℕ)) _ (cast_add_eZ w _),
    extZ_of_nat c (w + Pi.single (planeDirs I).2 (1 : ℕ)) _ (cast_add_eZ w _),
    extZ_of_nat c w _ (fun i => rfl)]

/-- gauge action on `ℤ³` coming from a gauge function of the cube -/
def Hz (h : (Fin 3 → ℕ) → G) (p : ZP) : G := h (fun i => (p i).toNat)

theorem extZ_gact {R : ℕ} (c : CubeLink R → G) (h : (Fin 3 → ℕ) → G) (p : ZP) (μ : Fin 3)
    (hin : InCube (R : ℤ) p μ) : extZ (gactC h c) p μ = gactZ (Hz h) (extZ c) p μ := by
  have hp : ∀ i, 0 ≤ p i := fun i => (hin.1 i).1
  have e1 : ∀ i, p i = (((fun i => (p i).toNat) i : ℕ) : ℤ) := fun i => by
    have := hp i; simp; omega
  have e2 : ∀ i, (p + eZ μ) i = ((((fun i => (p i).toNat) + Pi.single μ (1 : ℕ) : Fin 3 → ℕ) i : ℕ) : ℤ) := fun i => by
    have := hp i
    simp only [Pi.add_apply, eZ_apply, Pi.single_apply]
    split_ifs <;> simp <;> omega
  have hc : (∀ i, (fun i => (p i).toNat) i ≤ R) ∧ (fun i => (p i).toNat) μ < R := by
    refine ⟨fun i => ?_, ?_⟩
    · have := hin.1 i; simp; omega
    · have := hin.2; have := hp μ; simp; omega
  have e3 : (fun i => ((p + eZ μ) i).toNat) = (fun i => (p i).toNat) + Pi.single μ (1 : ℕ) := by
    funext i; have := e2 i
    omega
  unfold gactZ
  rw [extZ_of_nat _ _ p e1, extZ_of_nat c _ p e1]
  unfold extC
  simp only [dif_pos hc]
  simp only [gactC, Hz, e3]

end Cube7
end Lat3
end UVLean
