/- Section 7, job C (part 1): configurations on `ℤ³`, holonomies, standard paths, and their pullback
   from a torus.  No `sorry`. -/
import LongTable.S7b9
import LongTable.Lattice3

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G]

/-- positions of `ℤ³` -/
abbrev ZP := Fin 3 → ℤ

/-- link configurations on `ℤ³` -/
abbrev ZC (G : Type) := ZP → Fin 3 → G

def eZ (μ : Fin 3) : ZP := Pi.single μ 1

/-- holonomy of the plaquette `(z, I)` -/
def holZ (L : ZC G) (z : ZP) (I : Fin 3) : G :=
  L z (planeDirs I).1 * L (z + eZ (planeDirs I).1) (planeDirs I).2 *
    (L (z + eZ (planeDirs I).2) (planeDirs I).1)⁻¹ * (L z (planeDirs I).2)⁻¹

def segZ (L : ZC G) (w : ZP) (μ : Fin 3) (k : ℤ) : G :=
  if 0 ≤ k then ((List.range k.toNat).map fun j : ℕ => L (w + j • eZ μ) μ).prod
  else ((List.range (-k).toNat).map fun j : ℕ => (L (w - (j + 1) • eZ μ) μ)⁻¹).prod

def rawZ (L : ZC G) (z : ZP) (d : ZP) : G :=
  segZ L z 0 (d 0) * segZ L (z + (d 0) • eZ 0) 1 (d 1) *
    segZ L (z + (d 0) • eZ 0 + (d 1) • eZ 1) 2 (d 2)

open Classical in
noncomputable def TstZ (L : ZC G) (z : ZP) (d : ZP) : G :=
  if lexPos d then rawZ L z d else (rawZ L (z + d) (-d))⁻¹

/-- gauge action on `ℤ³` configurations -/
def gactZ (H : ZP → G) (L : ZC G) : ZC G := fun p μ => H p * L p μ * (H (p + eZ μ))⁻¹

/-! ### gauge covariance -/

theorem holZ_gact (H : ZP → G) (L : ZC G) (z : ZP) (I : Fin 3) :
    holZ (gactZ H L) z I = H z * holZ L z I * (H z)⁻¹ := by
  unfold holZ gactZ
  have e : z + eZ (planeDirs I).1 + eZ (planeDirs I).2 = z + eZ (planeDirs I).2 + eZ (planeDirs I).1 :=
    add_right_comm _ _ _
  rw [e]
  group

theorem prod_tele' (a b : ℕ → G) (N : ℕ) :
    ((List.range N).map fun j => a j * b j * (a (j + 1))⁻¹).prod =
      a 0 * ((List.range N).map b).prod * (a N)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    group

theorem segZ_gact (H : ZP → G) (L : ZC G) (w : ZP) (μ : Fin 3) (k : ℤ) :
    segZ (gactZ H L) w μ k = H w * segZ L w μ k * (H (w + k • eZ μ))⁻¹ := by
  unfold segZ
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    have e : ∀ j : ℕ, gactZ H L (w + j • eZ μ) μ =
        H (w + j • eZ μ) * L (w + j • eZ μ) μ * (H (w + (j + 1) • eZ μ))⁻¹ := by
      intro j
      unfold gactZ
      rw [add_assoc, ← succ_nsmul]
    simp only [e]
    rw [prod_tele' (fun j : ℕ => H (w + j • eZ μ)) (fun j : ℕ => L (w + j • eZ μ) μ)]
    simp only [zero_smul, add_zero]
    have hN : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk
    have : (k.toNat) • eZ μ = k • eZ μ := by
      calc (k.toNat) • eZ μ = ((k.toNat : ℤ)) • eZ μ := (natCast_zsmul _ _).symm
        _ = k • eZ μ := by rw [hN]
    rw [this]
  · simp only [hk, ↓reduceIte]
    have e : ∀ j : ℕ, (gactZ H L (w - (j + 1) • eZ μ) μ)⁻¹ =
        H (w - j • eZ μ) * (L (w - (j + 1) • eZ μ) μ)⁻¹ *
          (H (w - (j + 1) • eZ μ))⁻¹ := by
      intro j
      unfold gactZ
      have h1 : w - (j + 1) • eZ μ + eZ μ = w - j • eZ μ := by
        rw [succ_nsmul]; abel
      rw [h1]
      group
    simp only [e]
    rw [prod_tele' (fun j : ℕ => H (w - j • eZ μ)) (fun j : ℕ => (L (w - (j + 1) • eZ μ) μ)⁻¹)]
    simp only [zero_smul, sub_zero]
    have hN : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have : w - ((-k).toNat) • eZ μ = w + k • eZ μ := by
      have : ((-k).toNat) • eZ μ = (-k) • eZ μ := by
        calc ((-k).toNat) • eZ μ = ((((-k).toNat : ℕ) : ℤ)) • eZ μ := (natCast_zsmul _ _).symm
          _ = (-k) • eZ μ := by rw [hN]
      rw [this, neg_smul, sub_neg_eq_add]
    rw [this]

theorem rawZ_gact (H : ZP → G) (L : ZC G) (z d : ZP) :
    rawZ (gactZ H L) z d = H z * rawZ L z d * (H (z + d))⁻¹ := by
  unfold rawZ
  rw [segZ_gact, segZ_gact, segZ_gact]
  have e1 : z + (d 0) • eZ 0 + (d 1) • eZ 1 + (d 2) • eZ 2 = z + d := by
    funext i; fin_cases i <;> simp [eZ, Pi.single_apply]
  have e2 : z + (d 0) • eZ 0 + (d 1) • eZ 1 = z + (d 0) • eZ 0 + (d 1) • eZ 1 := rfl
  rw [e1]
  group

theorem TstZ_gact (H : ZP → G) (L : ZC G) (z d : ZP) :
    TstZ (gactZ H L) z d = H z * TstZ L z d * (H (z + d))⁻¹ := by
  classical
  unfold TstZ
  by_cases h : lexPos d
  · simp only [h, ↓reduceIte]
    exact rawZ_gact H L z d
  · simp only [h, ↓reduceIte]
    rw [rawZ_gact, show z + d + -d = z by abel]
    group

end Cube7
end Lat3
end UVLean
