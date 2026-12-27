/- Section 7, job F (part 10): Lemma 7.3 (a), the null kernels.  No `sorry`. -/
import LongTable.S7f9

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem fe1 : (0 : Fin 3) + 1 = 1 := rfl
theorem fe2 : (0 : Fin 3) + 2 = 2 := rfl
theorem fe3 : (1 : Fin 3) + 1 = 2 := rfl
theorem fe4 : (1 : Fin 3) + 2 = 0 := rfl
theorem fe5 : (2 : Fin 3) + 1 = 0 := rfl
theorem fe6 : (2 : Fin 3) + 2 = 1 := rfl

theorem lft_conds (nn : Fin 3 → ZP → ℝ) (h : ∀ k, lft nn k = 0) :
    dl (eZ 1) (nn 2) - dl (eZ 2) (nn 1) = 0 ∧ dl (eZ 2) (nn 0) - dl (eZ 0) (nn 2) = 0 ∧
      dl (eZ 0) (nn 1) - dl (eZ 1) (nn 0) = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [lft, fe1, fe2, fe3, fe4, fe5, fe6] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [← neg_sub, h0, neg_zero]
  · rw [← neg_sub, h1, neg_zero]
  · rw [← neg_sub, h2, neg_zero]

theorem rgt_conds (nn : Fin 3 → ZP → ℝ) (h : ∀ k, rgt nn k = 0) :
    dl (-eZ 1) (nn 2) - dl (-eZ 2) (nn 1) = 0 ∧ dl (-eZ 2) (nn 0) - dl (-eZ 0) (nn 2) = 0 ∧
      dl (-eZ 0) (nn 1) - dl (-eZ 1) (nn 0) = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [rgt, fe1, fe2, fe3, fe4, fe5, fe6] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [← neg_sub, h0, neg_zero]
  · rw [← neg_sub, h1, neg_zero]
  · rw [← neg_sub, h2, neg_zero]

theorem rgt_div (g : Fin 3 → ZP → ℝ) :
    dl (-eZ 0) (rgt g 0) + dl (-eZ 1) (rgt g 1) + dl (-eZ 2) (rgt g 2) = 0 := by
  simp only [rgt, fe1, fe2, fe3, fe4, fe5, fe6, dl_sub]
  rw [dl_comm (-eZ 0) (-eZ 2), dl_comm (-eZ 0) (-eZ 1), dl_comm (-eZ 1) (-eZ 0),
    dl_comm (-eZ 1) (-eZ 2), dl_comm (-eZ 2) (-eZ 1), dl_comm (-eZ 2) (-eZ 0)]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
  ring

theorem rgt_add_dl (u : ZP) (g h : Fin 3 → ZP → ℝ) (l : Fin 3) :
    rgt (fun j => g j + dl u (h j)) l = rgt g l + dl u (rgt h l) := by
  unfold rgt
  simp only [dl_add, dl_sub]
  rw [dl_comm u (-eZ (l + 2)), dl_comm u (-eZ (l + 1))]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- the data of the construction in (a) -/
noncomputable def rhoA (n : Fin 3 → Fin 3 → ZP → ℝ) (l : Fin 3) : ZP → ℝ :=
  iv 0 1 (rgt (n 0) l)

noncomputable def sigA (n : Fin 3 → Fin 3 → ZP → ℝ) : Fin 3 → ZP → ℝ :=
  ![K2a (-1) (rhoA n 1), K2b (-1) (rhoA n 2), -K2b (-1) (rhoA n 1)]

noncomputable def uA (n : Fin 3 → Fin 3 → ZP → ℝ) (i j : Fin 3) : ZP → ℝ :=
  n i j + dl (eZ i) (sigA n j)

noncomputable def tauA (n : Fin 3 → Fin 3 → ZP → ℝ) (i : Fin 3) : ZP → ℝ :=
  iv 0 (-1) (uA n i 0)

theorem sigA0 (n : Fin 3 → Fin 3 → ZP → ℝ) : sigA n 0 = K2a (-1) (rhoA n 1) := rfl
theorem sigA1 (n : Fin 3 → Fin 3 → ZP → ℝ) : sigA n 1 = K2b (-1) (rhoA n 2) := rfl
theorem sigA2 (n : Fin 3 → Fin 3 → ZP → ℝ) : sigA n 2 = -K2b (-1) (rhoA n 1) := rfl

theorem lemma73a_core {R : ℕ} {n : Fin 3 → Fin 3 → ZP → ℝ} (hn : ∀ i j, Sp R (n i j))
    (hQ : ∀ k l, Qm n k l = 0) :
    (∀ i j, n i j = dl (-eZ j) (tauA n i) - dl (eZ i) (sigA n j)) ∧
      (∀ i, Sp (R + 2) (tauA n i)) ∧ (∀ j, Sp (R + 1) (sigA n j)) ∧
      (∀ l, Sp (R + 1) (rhoA n l)) ∧ (∀ i j, Sp (R + 2) (uA n i j)) := by
  have hw : ∀ i l, Sp (R + 1) (rgt (n i) l) := fun i l => rgt_sp (fun j => hn i j) l
  -- step 1
  have H1 : ∀ l, rgt (n 0) l = dl (eZ 0) (rhoA n l) ∧ rgt (n 1) l = dl (eZ 1) (rhoA n l) ∧
      rgt (n 2) l = dl (eZ 2) (rhoA n l) ∧ Sp (R + 1) (rhoA n l) := by
    intro l
    obtain ⟨c0, c1, c2⟩ := lft_conds (fun i => rgt (n i) l) (fun k => hQ k l)
    exact K1P (rgt (n 0) l) (rgt (n 1) l) (rgt (n 2) l) (hw 0 l) (hw 1 l) (hw 2 l) c0 c1 c2
  have hρs : ∀ l, Sp (R + 1) (rhoA n l) := fun l => (H1 l).2.2.2
  -- step 2
  have hdiv : dl (-eZ 0) (rhoA n 0) + dl (-eZ 1) (rhoA n 1) + dl (-eZ 2) (rhoA n 2) = 0 := by
    have h := rgt_div (n 0)
    rw [(H1 0).1, (H1 1).1, (H1 2).1] at h
    have h' : dl (eZ 0) (dl (-eZ 0) (rhoA n 0) + dl (-eZ 1) (rhoA n 1) + dl (-eZ 2) (rhoA n 2)) = 0 := by
      rw [dl_add, dl_add, dl_comm (eZ 0) (-eZ 0), dl_comm (eZ 0) (-eZ 1), dl_comm (eZ 0) (-eZ 2)]
      exact h
    exact dl_injP (sp_add (sp_add (sp_dlN (hρs 0) 0) (sp_dlN (hρs 1) 1)) (sp_dlN (hρs 2) 2)) 0 h'
  -- step 3
  obtain ⟨E0, E1, E2, hs1, hs2, hs3⟩ := K2N (rhoA n 0) (rhoA n 1) (rhoA n 2) (hρs 0) (hρs 1)
    (hρs 2) hdiv
  have hσs : ∀ j, Sp (R + 1) (sigA n j) := by
    intro j
    fin_cases j
    · exact hs1
    · exact hs3
    · exact sp_neg hs2
  -- step 4
  have H4 : ∀ l, rgt (sigA n) l = -rhoA n l := by
    intro l
    fin_cases l
    · show rgt (sigA n) 0 = -rhoA n 0
      simp only [rgt, fe1, fe2, sigA0, sigA1, sigA2, dl_neg]
      funext x
      have e := congrFun E0 x
      simp only [Pi.sub_apply, Pi.neg_apply] at e ⊢
      linarith [e]
    · show rgt (sigA n) 1 = -rhoA n 1
      simp only [rgt, fe3, fe4, sigA0, sigA1, sigA2, dl_neg]
      funext x
      have e := congrFun E1 x
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at e ⊢
      linarith [e]
    · show rgt (sigA n) 2 = -rhoA n 2
      simp only [rgt, fe5, fe6, sigA0, sigA1, sigA2, dl_neg]
      funext x
      have e := congrFun E2 x
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at e ⊢
      linarith [e]
  -- step 5
  have H5 : ∀ i l, rgt (uA n i) l = 0 := by
    intro i l
    have : rgt (uA n i) l = rgt (n i) l + dl (eZ i) (rgt (sigA n) l) := rgt_add_dl _ _ _ _
    rw [this, H4 l, dl_neg]
    fin_cases i
    · show rgt (n 0) l + -dl (eZ 0) (rhoA n l) = 0
      rw [(H1 l).1]; simp
    · show rgt (n 1) l + -dl (eZ 1) (rhoA n l) = 0
      rw [(H1 l).2.1]; simp
    · show rgt (n 2) l + -dl (eZ 2) (rhoA n l) = 0
      rw [(H1 l).2.2.1]; simp
  have huSp : ∀ i j, Sp (R + 2) (uA n i j) := fun i j =>
    sp_add (sp_mono (by omega) (hn i j)) (sp_dlE (hσs j) i)
  have H6 : ∀ i, uA n i 0 = dl (-eZ 0) (tauA n i) ∧ uA n i 1 = dl (-eZ 1) (tauA n i) ∧
      uA n i 2 = dl (-eZ 2) (tauA n i) ∧ Sp (R + 2) (tauA n i) := by
    intro i
    obtain ⟨c0, c1, c2⟩ := rgt_conds (fun j => uA n i j) (fun l => H5 i l)
    exact K1N (uA n i 0) (uA n i 1) (uA n i 2) (huSp i 0) (huSp i 1) (huSp i 2) c0 c1 c2
  refine ⟨?_, fun i => (H6 i).2.2.2, hσs, hρs, huSp⟩
  intro i j
  have hu : uA n i j = dl (-eZ j) (tauA n i) := by
    fin_cases j
    · exact (H6 i).1
    · exact (H6 i).2.1
    · exact (H6 i).2.2.1
  have : n i j = uA n i j - dl (eZ i) (sigA n j) := by unfold uA; abel
  rw [this, hu]

end SymF
end Lat3
end UVLean
