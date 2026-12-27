/- Section 7, job F (part 13): Lemma 7.3 (b), the algebraic chain.  No `sorry`. -/
import LongTable.S7f12

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

structure AlgFacts (R : ℕ) (H : Fin 3 → Fin 3 → ZP → ℝ) : Prop where
  eq : ∀ i j, H i j = Qm (n0B H) i j
  sig : ∀ i j, Sp R (sigR H i j)
  mm : ∀ i l, Sp R (MmB H i l)
  xb : ∀ l, Sp (R + 1) (XB H l)
  vr : Sp (R + 1) (varr H)
  tv : ∀ i, Sp (R + 1) (tvec H i)
  m2 : ∀ i l, Sp (R + 2) (M2B H i l)
  sp' : ∀ l j, Sp (R + 2) (sprime H l j)
  n0 : ∀ i l, Sp (R + 2) (n0B H i l)

theorem lemma73b_alg {R : ℕ} {H : Fin 3 → Fin 3 → ZP → ℝ} (hH : ∀ i j, Sp R (H i j))
    (hHD : ∀ i, dl (-eZ 0) (H i 0) + dl (-eZ 1) (H i 1) + dl (-eZ 2) (H i 2) = 0)
    (hHs : ∀ j, dl (eZ 0) (H 0 j) + dl (eZ 1) (H 1 j) + dl (eZ 2) (H 2 j) = 0)
    (htot : tot (MmB H 0 0) = 0) :
    AlgFacts R H := by
  -- rows
  have hrow : ∀ i, (H i 0 = -rgt (sigR H i) 0 ∧ H i 1 = -rgt (sigR H i) 1 ∧
      H i 2 = -rgt (sigR H i) 2) ∧ (∀ j, Sp R (sigR H i j)) := by
    intro i
    obtain ⟨E0, E1, E2, hsa, hsb, hsc⟩ := K2N (H i 0) (H i 1) (H i 2) (hH i 0) (hH i 1) (hH i 2)
      (hHD i)
    refine ⟨K2N_rgt (sigR H i) (K2a (-1) (H i 1)) (K2b (-1) (H i 1)) (K2b (-1) (H i 2)) _ _ _
      rfl rfl rfl E0 E1 E2, ?_⟩
    intro j
    fin_cases j
    · exact hsa
    · exact hsc
    · exact sp_neg hsb
  have hMm : ∀ i j, H i j = rgt (MmB H i) j := by
    intro i j
    have h1 : rgt (MmB H i) j = -rgt (sigR H i) j := rgt_neg_fun (sigR H i) j
    rw [h1]
    fin_cases j
    · exact (hrow i).1.1
    · exact (hrow i).1.2.1
    · exact (hrow i).1.2.2
  have hMsp : ∀ i l, Sp R (MmB H i l) := fun i l => sp_neg ((hrow i).2 l)
  have hXsp : ∀ l, Sp (R + 1) (XB H l) := fun l =>
    sp_add (sp_add (sp_dlE (hMsp 0 l) 0) (sp_dlE (hMsp 1 l) 1)) (sp_dlE (hMsp 2 l) 2)
  have hX : ∀ j, rgt (XB H) j = 0 := by
    intro j
    have := rgt_dl3 (MmB H 0) (MmB H 1) (MmB H 2) j
    show rgt (fun l => dl (eZ 0) (MmB H 0 l) + dl (eZ 1) (MmB H 1 l) + dl (eZ 2) (MmB H 2 l)) j = 0
    rw [this, ← hMm, ← hMm, ← hMm]
    exact hHs j
  obtain ⟨c0, c1, c2⟩ := rgt_conds (XB H) hX
  obtain ⟨X0', X1', X2', hϱ'⟩ := K1N (XB H 0) (XB H 1) (XB H 2) (hXsp 0) (hXsp 1) (hXsp 2) c0 c1 c2
  have X0 : XB H 0 = dl (-eZ 0) (varr H) := X0'
  have X1 : XB H 1 = dl (-eZ 1) (varr H) := X1'
  have X2 : XB H 2 = dl (-eZ 2) (varr H) := X2'
  have hϱ : Sp (R + 1) (varr H) := hϱ'
  have hXl : ∀ l, XB H l = dl (-eZ l) (varr H) := by
    intro l; fin_cases l
    · exact X0
    · exact X1
    · exact X2
  -- the total sum of `ϱ`
  have htotϱ : tot (varr H) = 0 := by
    have m1 : mom0 (XB H 0) = -tot (MmB H 0 0) := by
      unfold XB
      rw [mom0_add (sp_add (sp_dlE (hMsp 0 0) 0) (sp_dlE (hMsp 1 0) 1)) (sp_dlE (hMsp 2 0) 2),
        mom0_add (sp_dlE (hMsp 0 0) 0) (sp_dlE (hMsp 1 0) 1), mom0_dl (hMsp 0 0),
        mom0_dl (hMsp 1 0), mom0_dl (hMsp 2 0)]
      simp [eZ]
    have m2 : mom0 (dl (-eZ 0) (varr H)) = tot (varr H) := by
      rw [mom0_dl hϱ]; simp [eZ]
    rw [← m2, ← X0, m1, htot]; ring
  -- the decomposition
  have hs1 : Sp (R + 1) (varr H - Ei 0 (varr H)) := sp_sub hϱ (Ei_sp hϱ 0)
  have hs2 : Sp (R + 1) (Ei 0 (varr H) - Ei 1 (Ei 0 (varr H))) :=
    sp_sub (Ei_sp hϱ 0) (Ei_sp (Ei_sp hϱ 0) 1)
  have hs3 : Sp (R + 1) (Ei 1 (Ei 0 (varr H)) - Ei 2 (Ei 1 (Ei 0 (varr H)))) :=
    sp_sub (Ei_sp (Ei_sp hϱ 0) 1) (Ei_sp (Ei_sp (Ei_sp hϱ 0) 1) 2)
  have ht0 : Sp (R + 1) (tvec H 0) :=
    iv_sp hs1 0 1 (Or.inl rfl) (lsum_zero_of_Ei (Ei_proj_zero hϱ 0))
  have ht1 : Sp (R + 1) (tvec H 1) :=
    iv_sp hs2 1 1 (Or.inl rfl) (lsum_zero_of_Ei (Ei_proj_zero (Ei_sp hϱ 0) 1))
  have ht2 : Sp (R + 1) (tvec H 2) :=
    iv_sp hs3 2 1 (Or.inl rfl) (lsum_zero_of_Ei (Ei_proj_zero (Ei_sp (Ei_sp hϱ 0) 1) 2))
  have hz := chain_zero hϱ htotϱ
  have hdec : varr H = dl (eZ 0) (tvec H 0) + dl (eZ 1) (tvec H 1) + dl (eZ 2) (tvec H 2) := by
    have d0 : dl (eZ 0) (tvec H 0) = varr H - Ei 0 (varr H) := dl_iv1 hs1 0
    have d1 : dl (eZ 1) (tvec H 1) = Ei 0 (varr H) - Ei 1 (Ei 0 (varr H)) := dl_iv1 hs2 1
    have d2 : dl (eZ 2) (tvec H 2) = Ei 1 (Ei 0 (varr H)) - Ei 2 (Ei 1 (Ei 0 (varr H))) :=
      dl_iv1 hs3 2
    rw [d0, d1, d2, hz]
    funext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; ring
  have htsp : ∀ i, Sp (R + 1) (tvec H i) := by
    intro i; fin_cases i
    · exact ht0
    · exact ht1
    · exact ht2
  -- the corrected matrix
  have hM2sp : ∀ i l, Sp (R + 2) (M2B H i l) := fun i l =>
    sp_sub (sp_mono (by omega) (hMsp i l)) (sp_dlN (htsp i) l)
  have hdivM2 : ∀ l, dl (eZ 0) (M2B H 0 l) + dl (eZ 1) (M2B H 1 l) + dl (eZ 2) (M2B H 2 l) = 0 := by
    intro l
    have h1 := congrArg (dl (-eZ l)) hdec
    rw [dl_add, dl_add] at h1
    rw [← hXl l] at h1
    unfold M2B
    simp only [dl_sub]
    rw [dl_comm (eZ 0) (-eZ l), dl_comm (eZ 1) (-eZ l), dl_comm (eZ 2) (-eZ l)]
    funext x
    have e := congrFun h1 x
    have e0 : XB H l x = dl (eZ 0) (MmB H 0 l) x + dl (eZ 1) (MmB H 1 l) x +
        dl (eZ 2) (MmB H 2 l) x := rfl
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e e0 ⊢
    linarith [e, e0]
  have hrgtM2 : ∀ i j, rgt (M2B H i) j = H i j := by
    intro i j
    show rgt (fun l => MmB H i l - dl (-eZ l) (tvec H i)) j = _
    rw [rgt_sub_fun, rgt_dl_self, hMm i j]; simp
  -- the second division
  have hcol : ∀ l, (∀ k, M2B H k l = lft (fun i => n0B H i l) k) ∧
      (∀ j, Sp (R + 2) (sprime H l j)) := by
    intro l
    obtain ⟨E0, E1, E2, sa, sb, sc⟩ := K2P (M2B H 0 l) (M2B H 1 l) (M2B H 2 l) (hM2sp 0 l)
      (hM2sp 1 l) (hM2sp 2 l) (hdivM2 l)
    obtain ⟨L0, L1, L2⟩ := K2P_lft (sprime H l) (K2a 1 (M2B H 1 l)) (K2b 1 (M2B H 1 l))
      (K2b 1 (M2B H 2 l)) _ _ _ rfl rfl rfl E0 E1 E2
    refine ⟨?_, ?_⟩
    · intro k; fin_cases k
      · exact L0
      · exact L1
      · exact L2
    · intro j; fin_cases j
      · exact sa
      · exact sc
      · exact sp_neg sb
  have heq : ∀ i j, H i j = Qm (n0B H) i j := by
    intro i j
    rw [← hrgtM2 i j]
    have : M2B H i = fun l => lft (fun i' => n0B H i' l) i := by
      funext l; exact (hcol l).1 i
    rw [this]
    exact lft_rgt_comm (n0B H) i j
  exact ⟨heq, fun i j => (hrow i).2 j, hMsp, hXsp, hϱ, htsp, hM2sp, fun l j => (hcol l).2 j,
    fun i l => sp_neg ((hcol l).2 i)⟩

end SymF
end Lat3
end UVLean
