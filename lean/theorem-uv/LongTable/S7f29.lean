/- Section 7, job F (part 29): linearity of the construction in (b).  No `sorry`. -/
import LongTable.S7f28

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section partB

variable {R : ℕ} {H H' : Fin 3 → Fin 3 → ZP → ℝ}

theorem sigR_add (hH : ∀ i j, Sp R (H i j)) (hH' : ∀ i j, Sp R (H' i j)) (i l : Fin 3) :
    sigR (fun i j => H i j + H' i j) i l = sigR H i l + sigR H' i l := by
  fin_cases l
  · show K2a (-1) (H i 1 + H' i 1) = K2a (-1) (H i 1) + K2a (-1) (H' i 1)
    exact K2a_add (hH i 1) (hH' i 1) _
  · show K2b (-1) (H i 2 + H' i 2) = K2b (-1) (H i 2) + K2b (-1) (H' i 2)
    exact K2b_add (hH i 2) (hH' i 2) _
  · show -K2b (-1) (H i 1 + H' i 1) = -K2b (-1) (H i 1) + -K2b (-1) (H' i 1)
    rw [K2b_add (hH i 1) (hH' i 1)]
    funext x; simp only [Pi.add_apply, Pi.neg_apply]; ring

theorem sigR_smul (hH : ∀ i j, Sp R (H i j)) (c : ℝ) (i l : Fin 3) :
    sigR (fun i j => c • H i j) i l = c • sigR H i l := by
  fin_cases l
  · show K2a (-1) (c • H i 1) = c • K2a (-1) (H i 1)
    exact K2a_smul (hH i 1) c _
  · show K2b (-1) (c • H i 2) = c • K2b (-1) (H i 2)
    exact K2b_smul (hH i 2) c _
  · show -K2b (-1) (c • H i 1) = c • -K2b (-1) (H i 1)
    rw [K2b_smul (hH i 1) c]
    funext x; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

theorem MmB_add (hH : ∀ i j, Sp R (H i j)) (hH' : ∀ i j, Sp R (H' i j)) (i l : Fin 3) :
    MmB (fun i j => H i j + H' i j) i l = MmB H i l + MmB H' i l := by
  unfold MmB
  rw [sigR_add hH hH']
  funext x; simp only [Pi.add_apply, Pi.neg_apply]; ring

theorem MmB_smul (hH : ∀ i j, Sp R (H i j)) (c : ℝ) (i l : Fin 3) :
    MmB (fun i j => c • H i j) i l = c • MmB H i l := by
  unfold MmB
  rw [sigR_smul hH c]
  funext x; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

theorem XB_add (hH : ∀ i j, Sp R (H i j)) (hH' : ∀ i j, Sp R (H' i j)) (l : Fin 3) :
    XB (fun i j => H i j + H' i j) l = XB H l + XB H' l := by
  unfold XB
  simp only [MmB_add hH hH', dl_add]
  funext x; simp only [Pi.add_apply]; ring

theorem XB_smul (hH : ∀ i j, Sp R (H i j)) (c : ℝ) (l : Fin 3) :
    XB (fun i j => c • H i j) l = c • XB H l := by
  unfold XB
  simp only [MmB_smul hH c, dl_smul]
  funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem varr_add (hH : ∀ i j, Sp R (H i j)) (hH' : ∀ i j, Sp R (H' i j))
    (hf : AlgFacts R H) (hf' : AlgFacts R H') :
    varr (fun i j => H i j + H' i j) = varr H + varr H' := by
  unfold varr
  rw [XB_add hH hH']
  exact iv_add (hf.xb 0) (hf'.xb 0) 0 (-1)

theorem varr_smul (hH : ∀ i j, Sp R (H i j)) (hf : AlgFacts R H) (c : ℝ) :
    varr (fun i j => c • H i j) = c • varr H := by
  unfold varr
  rw [XB_smul hH c]
  exact iv_smul (hf.xb 0) c 0 (-1)

theorem tvec_add (hH : ∀ i j, Sp R (H i j)) (hH' : ∀ i j, Sp R (H' i j))
    (hf : AlgFacts R H) (hf' : AlgFacts R H') (i : Fin 3) :
    tvec (fun i j => H i j + H' i j) i = tvec H i + tvec H' i := by
  have hv := varr_add hH hH' hf hf'
  have e0 : Ei 0 (varr H + varr H') = Ei 0 (varr H) + Ei 0 (varr H') := Ei_add hf.vr hf'.vr 0
  have e1 : Ei 1 (Ei 0 (varr H) + Ei 0 (varr H')) =
      Ei 1 (Ei 0 (varr H)) + Ei 1 (Ei 0 (varr H')) :=
    Ei_add (Ei_sp hf.vr 0) (Ei_sp hf'.vr 0) 1
  have e2 : Ei 2 (Ei 1 (Ei 0 (varr H)) + Ei 1 (Ei 0 (varr H'))) =
      Ei 2 (Ei 1 (Ei 0 (varr H))) + Ei 2 (Ei 1 (Ei 0 (varr H'))) :=
    Ei_add (Ei_sp (Ei_sp hf.vr 0) 1) (Ei_sp (Ei_sp hf'.vr 0) 1) 2
  fin_cases i
  · show iv 0 1 (varr (fun i j => H i j + H' i j) - Ei 0 (varr (fun i j => H i j + H' i j))) = _
    rw [hv, e0]
    have : varr H + varr H' - (Ei 0 (varr H) + Ei 0 (varr H')) =
        (varr H - Ei 0 (varr H)) + (varr H' - Ei 0 (varr H')) := by
      funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact iv_add (sp_sub hf.vr (Ei_sp hf.vr 0)) (sp_sub hf'.vr (Ei_sp hf'.vr 0)) 0 1
  · show iv 1 1 (Ei 0 (varr (fun i j => H i j + H' i j)) -
        Ei 1 (Ei 0 (varr (fun i j => H i j + H' i j)))) = _
    rw [hv, e0, e1]
    have : Ei 0 (varr H) + Ei 0 (varr H') -
        (Ei 1 (Ei 0 (varr H)) + Ei 1 (Ei 0 (varr H'))) =
        (Ei 0 (varr H) - Ei 1 (Ei 0 (varr H))) + (Ei 0 (varr H') - Ei 1 (Ei 0 (varr H'))) := by
      funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact iv_add (sp_sub (Ei_sp hf.vr 0) (Ei_sp (Ei_sp hf.vr 0) 1))
      (sp_sub (Ei_sp hf'.vr 0) (Ei_sp (Ei_sp hf'.vr 0) 1)) 1 1
  · show iv 2 1 (Ei 1 (Ei 0 (varr (fun i j => H i j + H' i j))) -
        Ei 2 (Ei 1 (Ei 0 (varr (fun i j => H i j + H' i j))))) = _
    rw [hv, e0, e1, e2]
    have : Ei 1 (Ei 0 (varr H)) + Ei 1 (Ei 0 (varr H')) -
        (Ei 2 (Ei 1 (Ei 0 (varr H))) + Ei 2 (Ei 1 (Ei 0 (varr H')))) =
        (Ei 1 (Ei 0 (varr H)) - Ei 2 (Ei 1 (Ei 0 (varr H)))) +
        (Ei 1 (Ei 0 (varr H')) - Ei 2 (Ei 1 (Ei 0 (varr H')))) := by
      funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [this]
    exact iv_add (sp_sub (Ei_sp (Ei_sp hf.vr 0) 1) (Ei_sp (Ei_sp (Ei_sp hf.vr 0) 1) 2))
      (sp_sub (Ei_sp (Ei_sp hf'.vr 0) 1) (Ei_sp (Ei_sp (Ei_sp hf'.vr 0) 1) 2)) 2 1

theorem tvec_smul (hH : ∀ i j, Sp R (H i j)) (hf : AlgFacts R H) (c : ℝ) (i : Fin 3) :
    tvec (fun i j => c • H i j) i = c • tvec H i := by
  have hv := varr_smul hH hf c
  have e0 : Ei 0 (c • varr H) = c • Ei 0 (varr H) := Ei_smul hf.vr c 0
  have e1 : Ei 1 (c • Ei 0 (varr H)) = c • Ei 1 (Ei 0 (varr H)) := Ei_smul (Ei_sp hf.vr 0) c 1
  have e2 : Ei 2 (c • Ei 1 (Ei 0 (varr H))) = c • Ei 2 (Ei 1 (Ei 0 (varr H))) :=
    Ei_smul (Ei_sp (Ei_sp hf.vr 0) 1) c 2
  fin_cases i
  · show iv 0 1 (varr (fun i j => c • H i j) - Ei 0 (varr (fun i j => c • H i j))) = _
    rw [hv, e0]
    have : c • varr H - c • Ei 0 (varr H) = c • (varr H - Ei 0 (varr H)) := by
      funext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [this]
    exact iv_smul (sp_sub hf.vr (Ei_sp hf.vr 0)) c 0 1
  · show iv 1 1 (Ei 0 (varr (fun i j => c • H i j)) -
        Ei 1 (Ei 0 (varr (fun i j => c • H i j)))) = _
    rw [hv, e0, e1]
    have : c • Ei 0 (varr H) - c • Ei 1 (Ei 0 (varr H)) =
        c • (Ei 0 (varr H) - Ei 1 (Ei 0 (varr H))) := by
      funext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [this]
    exact iv_smul (sp_sub (Ei_sp hf.vr 0) (Ei_sp (Ei_sp hf.vr 0) 1)) c 1 1
  · show iv 2 1 (Ei 1 (Ei 0 (varr (fun i j => c • H i j))) -
        Ei 2 (Ei 1 (Ei 0 (varr (fun i j => c • H i j))))) = _
    rw [hv, e0, e1, e2]
    have : c • Ei 1 (Ei 0 (varr H)) - c • Ei 2 (Ei 1 (Ei 0 (varr H))) =
        c • (Ei 1 (Ei 0 (varr H)) - Ei 2 (Ei 1 (Ei 0 (varr H)))) := by
      funext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [this]
    exact iv_smul (sp_sub (Ei_sp (Ei_sp hf.vr 0) 1) (Ei_sp (Ei_sp (Ei_sp hf.vr 0) 1) 2)) c 2 1

theorem M2B_add (hH : ∀ i j, Sp R (H i j)) (hH' : ∀ i j, Sp R (H' i j))
    (hf : AlgFacts R H) (hf' : AlgFacts R H') (i l : Fin 3) :
    M2B (fun i j => H i j + H' i j) i l = M2B H i l + M2B H' i l := by
  unfold M2B
  rw [MmB_add hH hH', tvec_add hH hH' hf hf', dl_add]
  funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring

theorem M2B_smul (hH : ∀ i j, Sp R (H i j)) (hf : AlgFacts R H) (c : ℝ) (i l : Fin 3) :
    M2B (fun i j => c • H i j) i l = c • M2B H i l := by
  unfold M2B
  rw [MmB_smul hH c, tvec_smul hH hf c, dl_smul]
  funext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

theorem sprime_add (hH : ∀ i j, Sp R (H i j)) (hH' : ∀ i j, Sp R (H' i j))
    (hf : AlgFacts R H) (hf' : AlgFacts R H') (l j : Fin 3) :
    sprime (fun i j => H i j + H' i j) l j = sprime H l j + sprime H' l j := by
  fin_cases j
  · show K2a 1 (M2B (fun i j => H i j + H' i j) 1 l) = K2a 1 (M2B H 1 l) + K2a 1 (M2B H' 1 l)
    rw [M2B_add hH hH' hf hf']
    exact K2a_add (hf.m2 1 l) (hf'.m2 1 l) _
  · show K2b 1 (M2B (fun i j => H i j + H' i j) 2 l) = K2b 1 (M2B H 2 l) + K2b 1 (M2B H' 2 l)
    rw [M2B_add hH hH' hf hf']
    exact K2b_add (hf.m2 2 l) (hf'.m2 2 l) _
  · show -K2b 1 (M2B (fun i j => H i j + H' i j) 1 l) = -K2b 1 (M2B H 1 l) + -K2b 1 (M2B H' 1 l)
    rw [M2B_add hH hH' hf hf', K2b_add (hf.m2 1 l) (hf'.m2 1 l)]
    funext x; simp only [Pi.add_apply, Pi.neg_apply]; ring

theorem sprime_smul (hH : ∀ i j, Sp R (H i j)) (hf : AlgFacts R H) (c : ℝ) (l j : Fin 3) :
    sprime (fun i j => c • H i j) l j = c • sprime H l j := by
  fin_cases j
  · show K2a 1 (M2B (fun i j => c • H i j) 1 l) = c • K2a 1 (M2B H 1 l)
    rw [M2B_smul hH hf c]
    exact K2a_smul (hf.m2 1 l) c _
  · show K2b 1 (M2B (fun i j => c • H i j) 2 l) = c • K2b 1 (M2B H 2 l)
    rw [M2B_smul hH hf c]
    exact K2b_smul (hf.m2 2 l) c _
  · show -K2b 1 (M2B (fun i j => c • H i j) 1 l) = c • -K2b 1 (M2B H 1 l)
    rw [M2B_smul hH hf c, K2b_smul (hf.m2 1 l) c]
    funext x; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

theorem n0B_add (hH : ∀ i j, Sp R (H i j)) (hH' : ∀ i j, Sp R (H' i j))
    (hf : AlgFacts R H) (hf' : AlgFacts R H') (i l : Fin 3) :
    n0B (fun i j => H i j + H' i j) i l = n0B H i l + n0B H' i l := by
  unfold n0B
  rw [sprime_add hH hH' hf hf']
  funext x; simp only [Pi.add_apply, Pi.neg_apply]; ring

theorem n0B_smul (hH : ∀ i j, Sp R (H i j)) (hf : AlgFacts R H) (c : ℝ) (i l : Fin 3) :
    n0B (fun i j => c • H i j) i l = c • n0B H i l := by
  unfold n0B
  rw [sprime_smul hH hf c]
  funext x; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

end partB

theorem nsym_add (n n' : Fin 3 → Fin 3 → ZP → ℝ) (i j : Fin 3) :
    nsym (fun i j => n i j + n' i j) i j = nsym n i j + nsym n' i j := by
  funext d; simp only [nsym, Pi.add_apply]; ring

theorem nsym_smul (c : ℝ) (n : Fin 3 → Fin 3 → ZP → ℝ) (i j : Fin 3) :
    nsym (fun i j => c • n i j) i j = c • nsym n i j := by
  funext d; simp only [nsym, Pi.smul_apply, smul_eq_mul]; ring

end SymF
end Lat3
end UVLean
