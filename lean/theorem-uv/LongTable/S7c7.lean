/- Section 7, job C (part 7): the comb gauge on `ℤ³` configurations.  No `sorry`. -/
import LongTable.S7c6

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- the plaquette `(z, I)` lies in the cube `[0,W]³` -/
def PlaqIn (W : ℤ) (z : ZP) (I : Fin 3) : Prop :=
  PtIn W z ∧ z (planeDirs I).1 + 1 ≤ W ∧ z (planeDirs I).2 + 1 ≤ W

/-- a configuration of the cube as a field on `ℕ³` -/
def toLF (L : ZC G) : LF G := fun a b c μ => L (fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) μ

theorem toLF_eq (L : ZC G) (a b c : ℕ) (p : ZP) (h0 : p 0 = a) (h1 : p 1 = b) (h2 : p 2 = c) (μ : Fin 3) :
    toLF L a b c μ = L p μ := by
  unfold toLF
  have : (fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) = p := by
    funext i; fin_cases i <;> simp [h0, h1, h2]
  rw [this]

/-- the comb gauge function on `ℤ³` -/
def Hc (L : ZC G) (p : ZP) : G := hh (toLF L) (p 0).toNat (p 1).toNat (p 2).toNat

theorem comb_link (L : ZC G) (p : ZP) (hp : ∀ i, 0 ≤ p i) (μ : Fin 3) :
    gactZ (Hc L) L p μ = Lh (toLF L) (p 0).toNat (p 1).toNat (p 2).toNat μ := by
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  unfold gactZ Hc Lh gt
  rw [toLF_eq L (p 0).toNat (p 1).toNat (p 2).toNat p (by omega) (by omega) (by omega) μ]
  fin_cases μ
  · simp only [Fin.zero_eta, Pi.add_apply, eZ_apply]
    simp
    have e : (p 0 + 1).toNat = (p 0).toNat + 1 := by omega
    rw [e]
  · simp only [Fin.mk_one, Pi.add_apply, eZ_apply]
    simp
    have e : (p 1 + 1).toNat = (p 1).toNat + 1 := by omega
    rw [e]
  · simp only [Fin.reduceFinMk, Pi.add_apply, eZ_apply]
    simp
    have e : (p 2 + 1).toNat = (p 2).toNat + 1 := by omega
    rw [e]

theorem comb_gauge (Lg : LieData G) (E : LieEst Lg) (W : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (L : ZC G)
    (hpl : ∀ z I, PlaqIn (W : ℤ) z I → Lg.dist1 (holZ L z I) ≤ s) :
    ∀ p μ, InCube (W : ℤ) p μ → Lg.dist1 (gactZ (Hc L) L p μ) ≤ 2 * W * s := by
  have pl : ∀ (a b c : ℕ) (I : Fin 3), PlaqIn (W : ℤ) (fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) I →
      Lg.dist1 (holZ L (fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) I) ≤ s := fun a b c I h => hpl _ I h
  have h12 : ∀ a b c, a < W → b < W → c ≤ W → Lg.dist1 (P12 (toLF L) a b c) ≤ s := by
    intro a b c ha hb hc
    have := pl a b c 0 ⟨fun i => by fin_cases i <;> simp <;> omega, by simp [planeDirs] <;> omega,
      by simp [planeDirs] <;> omega⟩
    convert this using 2
    unfold P12 holZ
    simp only [planeDirs]
    rw [toLF_eq L a b c (fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) rfl rfl rfl 0,
      toLF_eq L (a + 1) b c ((fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) + eZ 0) (by simp [eZ_apply]) (by simp [eZ_apply]) (by simp [eZ_apply]) 1,
      toLF_eq L a (b + 1) c ((fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) + eZ 1) (by simp [eZ_apply]) (by simp [eZ_apply]) (by simp [eZ_apply]) 0,
      toLF_eq L a b c (fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) rfl rfl rfl 1]
  have h13 : ∀ a b c, a < W → b ≤ W → c < W → Lg.dist1 (P13 (toLF L) a b c) ≤ s := by
    intro a b c ha hb hc
    have := pl a b c 1 ⟨fun i => by fin_cases i <;> simp <;> omega, by simp [planeDirs] <;> omega,
      by simp [planeDirs] <;> omega⟩
    convert this using 2
    unfold P13 holZ
    simp only [planeDirs]
    rw [toLF_eq L a b c (fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) rfl rfl rfl 0,
      toLF_eq L (a + 1) b c ((fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) + eZ 0) (by simp [eZ_apply]) (by simp [eZ_apply]) (by simp [eZ_apply]) 2,
      toLF_eq L a b (c + 1) ((fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) + eZ 2) (by simp [eZ_apply]) (by simp [eZ_apply]) (by simp [eZ_apply]) 0,
      toLF_eq L a b c (fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) rfl rfl rfl 2]
  have h23 : ∀ a b c, a ≤ W → b < W → c < W → Lg.dist1 (P23 (toLF L) a b c) ≤ s := by
    intro a b c ha hb hc
    have := pl a b c 2 ⟨fun i => by fin_cases i <;> simp <;> omega, by simp [planeDirs] <;> omega,
      by simp [planeDirs] <;> omega⟩
    convert this using 2
    unfold P23 holZ
    simp only [planeDirs]
    rw [toLF_eq L a b c (fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) rfl rfl rfl 1,
      toLF_eq L a (b + 1) c ((fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) + eZ 1) (by simp [eZ_apply]) (by simp [eZ_apply]) (by simp [eZ_apply]) 2,
      toLF_eq L a b (c + 1) ((fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) + eZ 2) (by simp [eZ_apply]) (by simp [eZ_apply]) (by simp [eZ_apply]) 1,
      toLF_eq L a b c (fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) rfl rfl rfl 2]
  have lb := link_bound Lg E (toLF L) W s hs0 h12 h13 h23
  intro p μ hin
  obtain ⟨hp, hμ⟩ := hin
  have hp' : ∀ i, 0 ≤ p i := fun i => (hp i).1
  rw [comb_link L p hp' μ]
  refine lb ((p 0).toNat, (p 1).toNat, (p 2).toNat) μ ?_
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  unfold okLink stp
  fin_cases μ <;> simp at hμ ⊢ <;> omega

end Cube7
end Lat3
end UVLean
