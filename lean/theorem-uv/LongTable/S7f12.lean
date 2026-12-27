/- Section 7, job F (part 12): Lemma 7.3 (b), the algebraic part.  No `sorry`. -/
import LongTable.S7f11

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem dl_iv1 {R : ℕ} {g : ZP → ℝ} (hg : Sp R g) (i : Fin 3) : dl (eZ i) (iv i 1 g) = g := by
  have := dl_iv hg i 1 (Or.inl rfl)
  simpa only [one_smul] using this

theorem dl_ivN {R : ℕ} {g : ZP → ℝ} (hg : Sp R g) (i : Fin 3) : dl (-eZ i) (iv i (-1) g) = g := by
  have := dl_iv hg i (-1) (Or.inr rfl)
  simpa only [neg_smul, one_smul] using this

theorem K2N_rgt (s : Fin 3 → ZP → ℝ) (a b c r0 r1 r2 : ZP → ℝ)
    (s0 : s 0 = a) (s1 : s 1 = c) (s2 : s 2 = -b)
    (E0 : r0 = -dl (-eZ 1) b - dl (-eZ 2) c) (E1 : r1 = dl (-eZ 2) a + dl (-eZ 0) b)
    (E2 : r2 = dl (-eZ 0) c - dl (-eZ 1) a) :
    r0 = -rgt s 0 ∧ r1 = -rgt s 1 ∧ r2 = -rgt s 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [rgt, fe1, fe2, s0, s1, s2, dl_neg]
    rw [E0]; funext x; simp only [Pi.sub_apply, Pi.neg_apply]; ring
  · simp only [rgt, fe3, fe4, s0, s1, s2, dl_neg]
    rw [E1]; funext x; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; ring
  · simp only [rgt, fe5, fe6, s0, s1, s2, dl_neg]
    rw [E2]; funext x; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; ring

theorem K2P_lft (s : Fin 3 → ZP → ℝ) (a b c r0 r1 r2 : ZP → ℝ)
    (s0 : s 0 = a) (s1 : s 1 = c) (s2 : s 2 = -b)
    (E0 : r0 = -dl (eZ 1) b - dl (eZ 2) c) (E1 : r1 = dl (eZ 2) a + dl (eZ 0) b)
    (E2 : r2 = dl (eZ 0) c - dl (eZ 1) a) :
    r0 = lft (fun i => -s i) 0 ∧ r1 = lft (fun i => -s i) 1 ∧ r2 = lft (fun i => -s i) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [lft, fe1, fe2, s0, s1, s2, dl_neg]
    rw [E0]; funext x; simp only [Pi.sub_apply, Pi.neg_apply]; ring
  · simp only [lft, fe3, fe4, s0, s1, s2, dl_neg]
    rw [E1]; funext x; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; ring
  · simp only [lft, fe5, fe6, s0, s1, s2, dl_neg]
    rw [E2]; funext x; simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; ring

theorem rgt_dl3 (g0 g1 g2 : Fin 3 → ZP → ℝ) (j : Fin 3) :
    rgt (fun l => dl (eZ 0) (g0 l) + dl (eZ 1) (g1 l) + dl (eZ 2) (g2 l)) j =
      dl (eZ 0) (rgt g0 j) + dl (eZ 1) (rgt g1 j) + dl (eZ 2) (rgt g2 j) := by
  unfold rgt
  simp only [dl_add, dl_sub]
  rw [dl_comm (-eZ (j + 2)) (eZ 0), dl_comm (-eZ (j + 2)) (eZ 1), dl_comm (-eZ (j + 2)) (eZ 2),
    dl_comm (-eZ (j + 1)) (eZ 0), dl_comm (-eZ (j + 1)) (eZ 1), dl_comm (-eZ (j + 1)) (eZ 2)]
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem rgt_dl_self (t : ZP → ℝ) (j : Fin 3) : rgt (fun l => dl (-eZ l) t) j = 0 := by
  unfold rgt
  rw [dl_comm (-eZ (j + 2)) (-eZ (j + 1))]
  funext x
  simp only [Pi.sub_apply, Pi.zero_apply]
  ring

theorem rgt_sub_fun (g h : Fin 3 → ZP → ℝ) (j : Fin 3) :
    rgt (fun l => g l - h l) j = rgt g j - rgt h j := by
  unfold rgt
  simp only [dl_sub]
  funext x
  simp only [Pi.sub_apply]
  ring

theorem rgt_neg_fun (g : Fin 3 → ZP → ℝ) (j : Fin 3) : rgt (fun l => -g l) j = -rgt g j := by
  unfold rgt
  simp only [dl_neg]
  funext x
  simp only [Pi.sub_apply, Pi.neg_apply]
  ring

/-- the data of the construction in (b) -/
noncomputable def sigR (H : Fin 3 → Fin 3 → ZP → ℝ) (i : Fin 3) : Fin 3 → ZP → ℝ :=
  ![K2a (-1) (H i 1), K2b (-1) (H i 2), -K2b (-1) (H i 1)]

noncomputable def MmB (H : Fin 3 → Fin 3 → ZP → ℝ) (i l : Fin 3) : ZP → ℝ := -(sigR H i l)

noncomputable def XB (H : Fin 3 → Fin 3 → ZP → ℝ) (l : Fin 3) : ZP → ℝ :=
  dl (eZ 0) (MmB H 0 l) + dl (eZ 1) (MmB H 1 l) + dl (eZ 2) (MmB H 2 l)

noncomputable def varr (H : Fin 3 → Fin 3 → ZP → ℝ) : ZP → ℝ := iv 0 (-1) (XB H 0)

noncomputable def tvec (H : Fin 3 → Fin 3 → ZP → ℝ) : Fin 3 → ZP → ℝ :=
  ![iv 0 1 (varr H - Ei 0 (varr H)),
    iv 1 1 (Ei 0 (varr H) - Ei 1 (Ei 0 (varr H))),
    iv 2 1 (Ei 1 (Ei 0 (varr H)) - Ei 2 (Ei 1 (Ei 0 (varr H))))]

noncomputable def M2B (H : Fin 3 → Fin 3 → ZP → ℝ) (i l : Fin 3) : ZP → ℝ :=
  MmB H i l - dl (-eZ l) (tvec H i)

noncomputable def sprime (H : Fin 3 → Fin 3 → ZP → ℝ) (l : Fin 3) : Fin 3 → ZP → ℝ :=
  ![K2a 1 (M2B H 1 l), K2b 1 (M2B H 2 l), -K2b 1 (M2B H 1 l)]

noncomputable def n0B (H : Fin 3 → Fin 3 → ZP → ℝ) (i l : Fin 3) : ZP → ℝ := -(sprime H l i)

end SymF
end Lat3
end UVLean
