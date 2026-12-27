/- Section 7, job F (part 27): linearity of the building blocks, and (a) with bounds.
   No `sorry`. -/
import LongTable.S7f26

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem K2a_add {R : ℕ} {r r' : ZP → ℝ} (hr : Sp R r) (hr' : Sp R r') (ε : ℤ) :
    K2a ε (r + r') = K2a ε r + K2a ε r' := by
  unfold K2a
  rw [Ei_add hr hr', iv_add (Ei_sp hr 0) (Ei_sp hr' 0)]

theorem K2a_smul {R : ℕ} {r : ZP → ℝ} (hr : Sp R r) (c : ℝ) (ε : ℤ) :
    K2a ε (c • r) = c • K2a ε r := by
  unfold K2a
  rw [Ei_smul hr, iv_smul (Ei_sp hr 0)]

theorem K2b_add {R : ℕ} {r r' : ZP → ℝ} (hr : Sp R r) (hr' : Sp R r') (ε : ℤ) :
    K2b ε (r + r') = K2b ε r + K2b ε r' := by
  unfold K2b
  have : r + r' - Ei 0 (r + r') = (r - Ei 0 r) + (r' - Ei 0 r') := by
    rw [Ei_add hr hr']; funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [this, iv_add (sp_sub hr (Ei_sp hr 0)) (sp_sub hr' (Ei_sp hr' 0))]

theorem K2b_smul {R : ℕ} {r : ZP → ℝ} (hr : Sp R r) (c : ℝ) (ε : ℤ) :
    K2b ε (c • r) = c • K2b ε r := by
  unfold K2b
  have : c • r - Ei 0 (c • r) = c • (r - Ei 0 r) := by
    rw [Ei_smul hr]; funext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [this, iv_smul (sp_sub hr (Ei_sp hr 0))]

theorem rgt_add_fun (g g' : Fin 3 → ZP → ℝ) (j : Fin 3) :
    rgt (fun l => g l + g' l) j = rgt g j + rgt g' j := by
  unfold rgt
  simp only [dl_add]
  funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring

theorem rgt_smul_fun (c : ℝ) (g : Fin 3 → ZP → ℝ) (j : Fin 3) :
    rgt (fun l => c • g l) j = c • rgt g j := by
  unfold rgt
  simp only [dl_smul]
  funext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

section partA

variable {R : ℕ} {n n' : Fin 3 → Fin 3 → ZP → ℝ}

theorem rhoA_add (hn : ∀ i j, Sp R (n i j)) (hn' : ∀ i j, Sp R (n' i j)) (l : Fin 3) :
    rhoA (fun i j => n i j + n' i j) l = rhoA n l + rhoA n' l := by
  unfold rhoA
  rw [rgt_add_fun (n 0) (n' 0) l]
  exact iv_add (rgt_sp (fun j => hn 0 j) l) (rgt_sp (fun j => hn' 0 j) l) 0 1

theorem rhoA_smul (hn : ∀ i j, Sp R (n i j)) (c : ℝ) (l : Fin 3) :
    rhoA (fun i j => c • n i j) l = c • rhoA n l := by
  unfold rhoA
  rw [rgt_smul_fun c (n 0) l]
  exact iv_smul (rgt_sp (fun j => hn 0 j) l) c 0 1

theorem sigA_add (hn : ∀ i j, Sp R (n i j)) (hn' : ∀ i j, Sp R (n' i j))
    (hρ : ∀ l, Sp (R + 1) (rhoA n l)) (hρ' : ∀ l, Sp (R + 1) (rhoA n' l)) (j : Fin 3) :
    sigA (fun i j => n i j + n' i j) j = sigA n j + sigA n' j := by
  fin_cases j
  · show K2a (-1) (rhoA (fun i j => n i j + n' i j) 1) = K2a (-1) (rhoA n 1) + K2a (-1) (rhoA n' 1)
    rw [rhoA_add hn hn', K2a_add (hρ 1) (hρ' 1)]
  · show K2b (-1) (rhoA (fun i j => n i j + n' i j) 2) = K2b (-1) (rhoA n 2) + K2b (-1) (rhoA n' 2)
    rw [rhoA_add hn hn', K2b_add (hρ 2) (hρ' 2)]
  · show -K2b (-1) (rhoA (fun i j => n i j + n' i j) 1) = -K2b (-1) (rhoA n 1) + -K2b (-1) (rhoA n' 1)
    rw [rhoA_add hn hn', K2b_add (hρ 1) (hρ' 1)]
    funext x; simp only [Pi.add_apply, Pi.neg_apply]; ring

theorem sigA_smul (hn : ∀ i j, Sp R (n i j)) (hρ : ∀ l, Sp (R + 1) (rhoA n l)) (c : ℝ) (j : Fin 3) :
    sigA (fun i j => c • n i j) j = c • sigA n j := by
  fin_cases j
  · show K2a (-1) (rhoA (fun i j => c • n i j) 1) = c • K2a (-1) (rhoA n 1)
    rw [rhoA_smul hn, K2a_smul (hρ 1)]
  · show K2b (-1) (rhoA (fun i j => c • n i j) 2) = c • K2b (-1) (rhoA n 2)
    rw [rhoA_smul hn, K2b_smul (hρ 2)]
  · show -K2b (-1) (rhoA (fun i j => c • n i j) 1) = c • -K2b (-1) (rhoA n 1)
    rw [rhoA_smul hn, K2b_smul (hρ 1)]
    funext x; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

theorem uA_add (hn : ∀ i j, Sp R (n i j)) (hn' : ∀ i j, Sp R (n' i j))
    (hρ : ∀ l, Sp (R + 1) (rhoA n l)) (hρ' : ∀ l, Sp (R + 1) (rhoA n' l)) (i j : Fin 3) :
    uA (fun i j => n i j + n' i j) i j = uA n i j + uA n' i j := by
  unfold uA
  rw [sigA_add hn hn' hρ hρ' j, dl_add]
  funext x; simp only [Pi.add_apply]; ring

theorem uA_smul (hn : ∀ i j, Sp R (n i j)) (hρ : ∀ l, Sp (R + 1) (rhoA n l)) (c : ℝ) (i j : Fin 3) :
    uA (fun i j => c • n i j) i j = c • uA n i j := by
  unfold uA
  rw [sigA_smul hn hρ c j, dl_smul]
  funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem tauA_add (hn : ∀ i j, Sp R (n i j)) (hn' : ∀ i j, Sp R (n' i j))
    (hρ : ∀ l, Sp (R + 1) (rhoA n l)) (hρ' : ∀ l, Sp (R + 1) (rhoA n' l))
    (hu : ∀ i j, Sp (R + 2) (uA n i j)) (hu' : ∀ i j, Sp (R + 2) (uA n' i j)) (i : Fin 3) :
    tauA (fun i j => n i j + n' i j) i = tauA n i + tauA n' i := by
  unfold tauA
  rw [uA_add hn hn' hρ hρ' i 0]
  exact iv_add (hu i 0) (hu' i 0) 0 (-1)

theorem tauA_smul (hn : ∀ i j, Sp R (n i j)) (hρ : ∀ l, Sp (R + 1) (rhoA n l))
    (hu : ∀ i j, Sp (R + 2) (uA n i j)) (c : ℝ) (i : Fin 3) :
    tauA (fun i j => c • n i j) i = c • tauA n i := by
  unfold tauA
  rw [uA_smul hn hρ c i 0]
  exact iv_smul (hu i 0) c 0 (-1)

theorem lemma73a_bd (hn : ∀ i j, Sp R (n i j)) (hQ : ∀ k l, Qm n k l = 0)
    {N : ℝ} (hN : 0 ≤ N) (hb : ∀ i j, Bd N (n i j)) :
    (∀ i, Bd (17 * (2 * ((R + 2 : ℕ) : ℝ) + 1) ^ 4 * N) (tauA n i)) ∧
    (∀ j, Bd (17 * (2 * ((R + 2 : ℕ) : ℝ) + 1) ^ 4 * N) (sigA n j)) := by
  obtain ⟨-, -, hσs, hρs, huS⟩ := lemma73a_core hn hQ
  set R' : ℕ := R + 2 with hR'
  set w : ℝ := 2 * (R' : ℝ) + 1 with hw
  have hw1 : 1 ≤ w := by rw [hw]; have : (0:ℝ) ≤ R' := Nat.cast_nonneg _; linarith
  have P : ∀ a b : ℕ, a ≤ b → w ^ a * N ≤ w ^ b * N := fun a b h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw1 h) hN
  have P0 := P 0 1 (by norm_num)
  have P1 := P 1 2 (by norm_num)
  have P2 := P 2 3 (by norm_num)
  have P3 := P 3 4 (by norm_num)
  have hrg : ∀ i l, Bd (4 * N) (rgt (n i) l) := by
    intro i l
    have h := bd_sub (bd_dl (-eZ (l + 2)) (hb i (l + 1))) (bd_dl (-eZ (l + 1)) (hb i (l + 2)))
    exact bd_mono (by linarith) h
  have hρb : ∀ l, Bd (4 * w * N) (rhoA n l) := by
    intro l
    have h : Bd (w * (4 * N)) (rhoA n l) :=
      iv_bd (sp_mono (by omega) (rgt_sp (fun j => hn 0 j) l)) (hrg 0 l) 0 1
    exact bd_mono (by linarith) h
  have hρs' : ∀ l, Sp R' (rhoA n l) := fun l => sp_mono (by omega) (hρs l)
  have hσb : ∀ j, Bd (8 * w ^ 3 * N) (sigA n j) := by
    intro j
    have a1 := K2a_bd (hρs' 1) (hρb 1) (-1)
    have b1 := K2b_bd (hρs' 2) (hρb 2) (-1)
    have b2 := K2b_bd (hρs' 1) (hρb 1) (-1)
    fin_cases j
    · exact bd_mono (by nlinarith [P0, P1, P2, P3]) a1
    · exact bd_mono (by nlinarith [P0, P1, P2, P3]) b1
    · exact bd_mono (by nlinarith [P0, P1, P2, P3]) (bd_neg b2)
  have hub : ∀ i j, Bd (17 * w ^ 3 * N) (uA n i j) := by
    intro i j
    have h := bd_add (hb i j) (bd_dl (eZ i) (hσb j))
    exact bd_mono (by nlinarith [P0, P1, P2, P3]) h
  have htb : ∀ i, Bd (17 * w ^ 4 * N) (tauA n i) := by
    intro i
    have h : Bd (w * (17 * w ^ 3 * N)) (tauA n i) :=
      iv_bd (sp_mono (le_refl _) (huS i 0)) (hub i 0) 0 (-1)
    exact bd_mono (by nlinarith [P0, P1, P2, P3]) h
  exact ⟨htb, fun j => bd_mono (by nlinarith [P0, P1, P2, P3]) (hσb j)⟩

end partA

end SymF
end Lat3
end UVLean
