/- Reply 18, Lemma 6.6 (iii): `|(dA')_P|² ≤ 256 log(2N) ‖dA‖²_c` for each face `P` of a cell `c`. -/
import LongTable.Coarse2

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

/-- the coarse shift `c + e_μ` -/
def cshift {n : Lat3.Tor} {N : ℕ} (μ : Fin 3) (c : CS n N) : CS n N :=
  fun j => c j + if j = μ then 1 else 0

/-- the coarse curl of a coarse link field `A'` on the coarse plaquette `(c, I)` -/
def dC {n : Lat3.Tor} {N : ℕ} (A' : CS n N × Fin 3 → ℝ) (p : CS n N × Fin 3) : ℝ :=
  A' (p.1, (Lat3.planeDirs p.2).1) + A' (cshift (Lat3.planeDirs p.2).1 p.1, (Lat3.planeDirs p.2).2) -
    A' (cshift (Lat3.planeDirs p.2).2 p.1, (Lat3.planeDirs p.2).1) - A' (p.1, (Lat3.planeDirs p.2).2)

/-- the coarse edge of the cell `c` through the corner `s` in direction `μ` -/
def cedge {n : Lat3.Tor} {N : ℕ} (c : CS n N) (μ : Fin 3) (s : Site) : CS n N × Fin 3 :=
  (fun j => c j + if j ≠ μ ∧ s j = N then 1 else 0, μ)

/-- `dec A = a` on the 12 edges of the closed cell `c` -/
def DecCell {n : Lat3.Tor} (N : ℕ) (c : CS n N) (A : Lat3.Link n → ℝ) (a : CS n N × Fin 3 → ℝ) : Prop :=
  ∀ μ s, s ∈ Vf N → (∀ j, j ≠ μ → s j = 0 ∨ s j = N) →
    ∑ k ∈ Finset.range N, A (iota N c (Function.update s μ (k : ℤ)), μ) = a (cedge c μ s)

/-- the direction normal to the plane `I` -/
def normal (I : Fin 3) : Fin 3 := Fin.rev I

theorem normal_ne1 (I : Fin 3) : normal I ≠ (Lat3.planeDirs I).1 := by
  fin_cases I <;> decide
theorem normal_ne2 (I : Fin 3) : normal I ≠ (Lat3.planeDirs I).2 := by
  fin_cases I <;> decide

theorem esumB_Xc {n : Lat3.Tor} {N : ℕ} (c : CS n N) (A : Lat3.Link n → ℝ) (μ : Fin 3) (s : Site)
    (hs : s ∈ Vf N) :
    esumB N (Xc N c A) μ s = ∑ k ∈ Finset.range N, A (iota N c (Function.update s μ (k : ℤ)), μ) := by
  unfold esumB
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  have hv : Function.update s μ (k : ℤ) ∈ Vf N := by
    rw [mem_Vf] at hs ⊢
    intro j
    by_cases hj : j = μ
    · subst hj; simp; omega
    · rw [Function.update_of_ne hj]; exact hs j
  unfold Xc
  rw [if_pos ⟨hv, by simpa using hk'⟩]

/-- the cell `c` shifted by one in the direction `ρ` iff `t = N` -/
def cfc {n : Lat3.Tor} {N : ℕ} (c : CS n N) (ρ : Fin 3) (t : ℤ) : CS n N :=
  fun j => c j + if j = ρ ∧ t = (N : ℤ) then 1 else 0

theorem f3_three : ∀ μ ν ρ j : Fin 3, μ ≠ ν → ρ ≠ μ → ρ ≠ ν → j = μ ∨ j = ν ∨ j = ρ := by decide

theorem cedges {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (c : CS n N) {μ ν ρ : Fin 3} (hμν : μ ≠ ν)
    (hρμ : ρ ≠ μ) (hρν : ρ ≠ ν) {t : ℤ} (ht : t = 0 ∨ t = N) :
    cedge c μ (Pi.single ρ t) = (cfc c ρ t, μ) ∧
    cedge c ν (Function.update (Pi.single ρ t : Site) μ (N : ℤ)) = (cshift μ (cfc c ρ t), ν) ∧
    cedge c μ (Function.update (Pi.single ρ t : Site) ν (N : ℤ)) = (cshift ν (cfc c ρ t), μ) ∧
    cedge c ν (Pi.single ρ t) = (cfc c ρ t, ν) := by
  have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
  have key : ∀ j, (j = ρ ∧ t = (N : ℤ)) ↔ (Pi.single ρ t : Site) j = N := by
    intro j
    by_cases hj : j = ρ
    · subst hj; simp
    · simp [Pi.single_apply, hj, hN0.ne', hN0.ne]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cedge cfc
    refine Prod.ext ?_ rfl
    funext j
    simp only
    by_cases hj : j = ρ
    · subst hj; simp [hρμ.symm, ← key] <;> (try split_ifs) <;> simp_all
    · simp [hj, ← key, hN0.ne, hN0.ne'] <;> (try split_ifs) <;> simp_all
  · unfold cedge cfc cshift
    refine Prod.ext ?_ rfl
    funext j
    simp only
    rcases f3_three μ ν ρ j hμν hρμ hρν with rfl | rfl | rfl
    · simp [hμν, hρμ.symm]
    · simp [hμν.symm, hρν.symm]
    · by_cases ht' : t = (N : ℤ)
      · simp [hρμ.symm, hρν.symm, hρμ, ht', hN0.ne', hN0.ne, Pi.single_apply] <;> (try split_ifs) <;> simp_all
      · simp [hρμ.symm, hρν.symm, hρμ, ht', hN0.ne, hN0.ne', Pi.single_apply] <;> (try split_ifs) <;> simp_all
  · unfold cedge cfc cshift
    refine Prod.ext ?_ rfl
    funext j
    simp only
    rcases f3_three μ ν ρ j hμν hρμ hρν with rfl | rfl | rfl
    · simp [hμν, hρμ.symm]
    · simp [hμν.symm, hρν.symm]
    · by_cases ht' : t = (N : ℤ)
      · simp [hρμ.symm, hρν.symm, hρμ, ht', hN0.ne', hN0.ne, Pi.single_apply] <;> (try split_ifs) <;> simp_all
      · simp [hρμ.symm, hρν.symm, hρμ, ht', hN0.ne, hN0.ne', Pi.single_apply] <;> (try split_ifs) <;> simp_all
  · unfold cedge cfc
    refine Prod.ext ?_ rfl
    funext j
    simp only
    by_cases hj : j = ρ
    · subst hj; simp [hρν.symm, ← key] <;> (try split_ifs) <;> simp_all
    · simp [hj, ← key, hN0.ne, hN0.ne'] <;> (try split_ifs) <;> simp_all

theorem face_bound6 {n : Lat3.Tor} {N : ℕ} (hN : 2 ≤ N) (c : CS n N) (A : Lat3.Link n → ℝ)
    (a : CS n N × Fin 3 → ℝ) (hdec : DecCell N c A a) (I : Fin 3) {t : ℤ} (htN : t = 0 ∨ t = N) :
    dC a (cfc c (normal I) t, I) ^ 2 ≤ 256 * N * Real.log (2 * N) * Ener N (Xc N c A) := by
  set μ := (Lat3.planeDirs I).1 with hμ
  set ν := (Lat3.planeDirs I).2 with hν
  set ρ := normal I with hρ
  have hμν : μ ≠ ν := Lat3.planeDirs_ne I
  have hρμ : ρ ≠ μ := normal_ne1 I
  have hρν : ρ ≠ ν := normal_ne2 I
  have hN0 : (0 : ℤ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlb := loop_bound hN (Xc_supL N c A) hμν hρμ hρν htN
  have hbox : ∀ s : Site, (∀ j, s j = 0 ∨ s j = N) → s ∈ Vf N := by
    intro s hs; rw [mem_Vf]; intro j; rcases hs j with h | h <;> rw [h] <;> simp
  have c0 : ∀ j, (Pi.single ρ t : Site) j = 0 ∨ (Pi.single ρ t : Site) j = N := by
    intro j; by_cases hj : j = ρ
    · subst hj; simpa using htN
    · left; simp [Pi.single_apply, hj]
  have cu : ∀ (i : Fin 3), ∀ j, (Function.update (Pi.single ρ t : Site) i (N : ℤ)) j = 0 ∨
      (Function.update (Pi.single ρ t : Site) i (N : ℤ)) j = N := by
    intro i j; by_cases hj : j = i
    · subst hj; right; simp
    · rw [Function.update_of_ne hj]; exact c0 j
  have e1 := esumB_Xc c A μ _ (hbox _ c0)
  have e2 := esumB_Xc c A ν _ (hbox _ (cu μ))
  have e3 := esumB_Xc c A μ _ (hbox _ (cu ν))
  have e4 := esumB_Xc c A ν _ (hbox _ c0)
  have d1 := hdec μ (Pi.single ρ t) (hbox _ c0) (fun j _ => c0 j)
  have d2 := hdec ν (Function.update (Pi.single ρ t : Site) μ (N : ℤ)) (hbox _ (cu μ)) (fun j _ => cu μ j)
  have d3 := hdec μ (Function.update (Pi.single ρ t : Site) ν (N : ℤ)) (hbox _ (cu ν)) (fun j _ => cu ν j)
  have d4 := hdec ν (Pi.single ρ t) (hbox _ c0) (fun j _ => c0 j)
  obtain ⟨ce1, ce2, ce3, ce4⟩ := cedges (by omega) c hμν hρμ hρν htN
  rw [e1, d1, ce1] at hlb
  rw [e2, d2, ce2] at hlb
  rw [e3, d3, ce3] at hlb
  rw [e4, d4, ce4] at hlb
  unfold dC
  exact hlb

end
end Cube
end UVLean
