/- Section 7, job F (part 9): test fields, the conditions `Qm n = 0`, and sign-adapted forms of K1, K2.
   No `sorry`. -/
import LongTable.S7f8
import LongTable.S7d2

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- the indicator of a point -/
def ind (a : ZP) : ZP → ℝ := fun x => if x = a then 1 else 0

theorem bf_ind (f : ZP → ℝ) (a b : ZP) : bf f (ind a) (ind b) = f (b - a) := by
  unfold bf
  rw [finsum_eq_single _ (a, b - a)]
  · simp [ind]
  · intro p hp
    by_cases h1 : p.1 = a
    · have h2 : p.2 ≠ b - a := fun h => hp (Prod.ext h1 h)
      have h3 : p.1 + p.2 ≠ b := by
        intro h; apply h2; rw [← h1] at *; rw [← h]; abel
      simp [ind, h3]
    · simp [ind, h1]

theorem bf_zero_left (f ψ : ZP → ℝ) : bf f (fun _ => 0) ψ = 0 := by
  unfold bf
  apply finsum_eq_zero_of_forall_eq_zero
  intro p; simp

theorem bf_zero_right (f φ : ZP → ℝ) : bf f φ (fun _ => 0) = 0 := by
  unfold bf
  apply finsum_eq_zero_of_forall_eq_zero
  intro p; simp

/-- the vector field with the single component `k` equal to `ind a` -/
def vf (k : Fin 3) (a : ZP) : Fin 3 → ZP → ℝ := fun i => if i = k then ind a else fun _ => 0

theorem sp_ind {S : ℕ} {a : ZP} (h : a ∈ Bx S) : Sp S (ind a) := by
  intro x hx
  have : x ≠ a := fun h' => hx (h' ▸ h)
  simp [ind, this]

theorem sp_vf {S : ℕ} {a : ZP} (h : a ∈ Bx S) (k i : Fin 3) : Sp S (vf k a i) := by
  unfold vf
  split_ifs
  · exact sp_ind h
  · exact sp_zero S

theorem mem_Bx_supNorm (e : ZP) : e ∈ Bx (supNorm e) := by
  rw [mem_Bx]
  intro k
  have : (e k).natAbs ≤ supNorm e := by
    unfold supNorm
    exact Finset.le_sup (f := fun i => (e i).natAbs) (Finset.mem_univ k)
  constructor <;> omega

/-- if the form vanishes on all curls, the transported kernel vanishes -/
theorem Qm_zero_of_form {R : ℕ} {n : Fin 3 → Fin 3 → ZP → ℝ} (hn : ∀ i j, Sp R (n i j))
    (hform : ∀ (S : ℕ) (A A' : Fin 3 → ZP → ℝ), (∀ k, Sp S (A k)) → (∀ k, Sp S (A' k)) →
      form n (curlf A) (curlf A') = 0) (k l : Fin 3) : Qm n k l = 0 := by
  funext e
  have h0 : (0 : ZP) ∈ Bx (supNorm e) := SymE.zero_mem_Bx _
  have he := mem_Bx_supNorm e
  have := hform (supNorm e) (vf k 0) (vf l e) (sp_vf h0 k) (sp_vf he l)
  rw [form_curl hn (sp_vf h0 k) (sp_vf he l)] at this
  rw [Finset.sum_eq_single k] at this
  · rw [Finset.sum_eq_single l] at this
    · simp only [vf, if_true] at this
      rw [bf_ind] at this
      simpa using this
    · intro l' _ hl'
      simp only [vf, if_neg hl']
      exact bf_zero_right _ _
    · simp
  · intro k' _ hk'
    apply Finset.sum_eq_zero
    intro l' _
    simp only [vf, if_neg hk']
    exact bf_zero_left _ _
  · simp

theorem K1P {R : ℕ} (v0 v1 v2 : ZP → ℝ) (h0 : Sp R v0) (h1 : Sp R v1) (h2 : Sp R v2)
    (c0 : dl (eZ 1) v2 - dl (eZ 2) v1 = 0) (c1 : dl (eZ 2) v0 - dl (eZ 0) v2 = 0)
    (c2 : dl (eZ 0) v1 - dl (eZ 1) v0 = 0) :
    v0 = dl (eZ 0) (iv 0 1 v0) ∧ v1 = dl (eZ 1) (iv 0 1 v0) ∧ v2 = dl (eZ 2) (iv 0 1 v0) ∧
      Sp R (iv 0 1 v0) := by
  have := K1 (R := R) (B := 0) 1 (Or.inl rfl) v0 v1 v2 h0 h1 h2
    (by simpa only [one_smul] using c0) (by simpa only [one_smul] using c1)
    (by simpa only [one_smul] using c2)
  simpa only [one_smul] using this

theorem K1N {R : ℕ} (v0 v1 v2 : ZP → ℝ) (h0 : Sp R v0) (h1 : Sp R v1) (h2 : Sp R v2)
    (c0 : dl (-eZ 1) v2 - dl (-eZ 2) v1 = 0) (c1 : dl (-eZ 2) v0 - dl (-eZ 0) v2 = 0)
    (c2 : dl (-eZ 0) v1 - dl (-eZ 1) v0 = 0) :
    v0 = dl (-eZ 0) (iv 0 (-1) v0) ∧ v1 = dl (-eZ 1) (iv 0 (-1) v0) ∧
      v2 = dl (-eZ 2) (iv 0 (-1) v0) ∧ Sp R (iv 0 (-1) v0) := by
  have := K1 (R := R) (B := 0) (-1) (Or.inr rfl) v0 v1 v2 h0 h1 h2
    (by simpa only [neg_smul, one_smul] using c0) (by simpa only [neg_smul, one_smul] using c1)
    (by simpa only [neg_smul, one_smul] using c2)
  simpa only [neg_smul, one_smul] using this

theorem K2N {R : ℕ} (r0 r1 r2 : ZP → ℝ) (h0 : Sp R r0) (h1 : Sp R r1) (h2 : Sp R r2)
    (hdiv : dl (-eZ 0) r0 + dl (-eZ 1) r1 + dl (-eZ 2) r2 = 0) :
    r0 = -dl (-eZ 1) (K2b (-1) r1) - dl (-eZ 2) (K2b (-1) r2) ∧
    r1 = dl (-eZ 2) (K2a (-1) r1) + dl (-eZ 0) (K2b (-1) r1) ∧
    r2 = dl (-eZ 0) (K2b (-1) r2) - dl (-eZ 1) (K2a (-1) r1) ∧
    Sp R (K2a (-1) r1) ∧ Sp R (K2b (-1) r1) ∧ Sp R (K2b (-1) r2) := by
  have := K2 (R := R) (-1) (Or.inr rfl) r0 r1 r2 h0 h1 h2
    (by simpa only [neg_smul, one_smul] using hdiv)
  simpa only [neg_smul, one_smul] using this

theorem K2P {R : ℕ} (r0 r1 r2 : ZP → ℝ) (h0 : Sp R r0) (h1 : Sp R r1) (h2 : Sp R r2)
    (hdiv : dl (eZ 0) r0 + dl (eZ 1) r1 + dl (eZ 2) r2 = 0) :
    r0 = -dl (eZ 1) (K2b 1 r1) - dl (eZ 2) (K2b 1 r2) ∧
    r1 = dl (eZ 2) (K2a 1 r1) + dl (eZ 0) (K2b 1 r1) ∧
    r2 = dl (eZ 0) (K2b 1 r2) - dl (eZ 1) (K2a 1 r1) ∧
    Sp R (K2a 1 r1) ∧ Sp R (K2b 1 r1) ∧ Sp R (K2b 1 r2) := by
  have := K2 (R := R) 1 (Or.inl rfl) r0 r1 r2 h0 h1 h2
    (by simpa only [one_smul] using hdiv)
  simpa only [one_smul] using this

theorem dl_injP {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (j : Fin 3) (h : dl (eZ j) f = 0) : f = 0 :=
  dl_inj hf j 1 (Or.inl rfl) (by simpa only [one_smul] using h)

theorem dl_injN {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (j : Fin 3) (h : dl (-eZ j) f = 0) : f = 0 :=
  dl_inj hf j (-1) (Or.inr rfl) (by simpa only [neg_smul, one_smul] using h)

end SymF
end Lat3
end UVLean
