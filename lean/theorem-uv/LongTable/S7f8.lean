/- Section 7, job F (part 8): the curl, the form `⟨dA, n dA'⟩`, and its transport to a kernel `Qm n`.
   No `sorry`. -/
import LongTable.S7f7

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem hE1 (j : Fin 3) : supNorm (eZ j) ≤ 1 := by
  have := supNorm_eps j 1 (Or.inl rfl); simpa using this

theorem hE2 (j : Fin 3) : supNorm (-eZ j) ≤ 1 := by
  have := supNorm_eps j (-1) (Or.inr rfl); simpa using this

theorem sp_dlE {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (j : Fin 3) : Sp (R + 1) (dl (eZ j) f) :=
  sp_dl (hE1 j) hf

theorem sp_dlN {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (j : Fin 3) : Sp (R + 1) (dl (-eZ j) f) :=
  sp_dl (hE2 j) hf

/-- the curl, `(dA)_i = D_{i+1} A_{i+2} - D_{i+2} A_{i+1}` -/
def curlf (A : Fin 3 → ZP → ℝ) : Fin 3 → ZP → ℝ := fun i =>
  dl (eZ (i + 1)) (A (i + 2)) - dl (eZ (i + 2)) (A (i + 1))

/-- the form `∑_z ∑_{ij} ∑_d n_ij(d) φ_i(z) ψ_j(z+d)` -/
noncomputable def form (n : Fin 3 → Fin 3 → ZP → ℝ) (φ ψ : Fin 3 → ZP → ℝ) : ℝ :=
  ∑ i, ∑ j, bf (n i j) (φ i) (ψ j)

/-- the kernel after moving the curl off the left field -/
def lft (nn : Fin 3 → ZP → ℝ) (k : Fin 3) : ZP → ℝ :=
  dl (eZ (k + 2)) (nn (k + 1)) - dl (eZ (k + 1)) (nn (k + 2))

/-- the kernel after moving the curl off the right field -/
def rgt (nn : Fin 3 → ZP → ℝ) (l : Fin 3) : ZP → ℝ :=
  dl (-eZ (l + 2)) (nn (l + 1)) - dl (-eZ (l + 1)) (nn (l + 2))

/-- the kernel of `-[D*×] n [D×]` in the plaquette-free vector convention -/
def Qm (n : Fin 3 → Fin 3 → ZP → ℝ) (k l : Fin 3) : ZP → ℝ :=
  lft (fun i => rgt (n i) l) k

theorem lft_sp {R : ℕ} {nn : Fin 3 → ZP → ℝ} (h : ∀ i, Sp R (nn i)) (k : Fin 3) :
    Sp (R + 1) (lft nn k) :=
  sp_sub (sp_dlE (h _) _) (sp_dlE (h _) _)

theorem rgt_sp {R : ℕ} {nn : Fin 3 → ZP → ℝ} (h : ∀ i, Sp R (nn i)) (k : Fin 3) :
    Sp (R + 1) (rgt nn k) :=
  sp_sub (sp_dlN (h _) _) (sp_dlN (h _) _)

theorem curlf_sp {S : ℕ} {A : Fin 3 → ZP → ℝ} (h : ∀ i, Sp S (A i)) (i : Fin 3) :
    Sp (S + 1) (curlf A i) :=
  sp_sub (sp_dlE (h _) _) (sp_dlE (h _) _)

theorem lftT {R S : ℕ} {nn : Fin 3 → ZP → ℝ} {A : Fin 3 → ZP → ℝ} (hn : ∀ i, Sp R (nn i))
    (hA : ∀ k, Sp S (A k)) (ψ : ZP → ℝ) :
    ∑ i, bf (nn i) (curlf A i) ψ = ∑ k, bf (lft nn k) (A k) ψ := by
  have T : ∀ i j (x : ZP → ℝ), Sp S x → bf (nn i) (dl (eZ j) x) ψ = bf (dl (eZ j) (nn i)) x ψ :=
    fun i j x hx => bf_dl_left (hn i) hx (eZ j) (hE1 j) (hE2 j) ψ
  have K : ∀ i j, Sp (R + 1) (dl (eZ j) (nn i)) := fun i j => sp_dlE (hn i) j
  have B : ∀ i j j' (x y : ZP → ℝ), Sp S x → Sp S y →
      bf (nn i) (dl (eZ j) x - dl (eZ j') y) ψ =
        bf (dl (eZ j) (nn i)) x ψ - bf (dl (eZ j') (nn i)) y ψ := by
    intro i j j' x y hx hy
    rw [bf_sub_left (hn i) (sp_dlE hx j) (sp_dlE hy j'), T i j x hx, T i j' y hy]
  simp only [Fin.sum_univ_three, curlf, lft]
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (0 : Fin 3) + 2 = 2 := rfl
  have e3 : (1 : Fin 3) + 1 = 2 := rfl
  have e4 : (1 : Fin 3) + 2 = 0 := rfl
  have e5 : (2 : Fin 3) + 1 = 0 := rfl
  have e6 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [e1, e2, e3, e4, e5, e6]
  rw [B 0 1 2 _ _ (hA 2) (hA 1), B 1 2 0 _ _ (hA 0) (hA 2), B 2 0 1 _ _ (hA 1) (hA 0),
    bf_sub_ker (K 1 2) (K 2 1) (hA 0), bf_sub_ker (K 2 0) (K 0 2) (hA 1),
    bf_sub_ker (K 0 1) (K 1 0) (hA 2)]
  ring

theorem rgtT {R S : ℕ} {g : Fin 3 → ZP → ℝ} {A : Fin 3 → ZP → ℝ} {φ : ZP → ℝ}
    (hg : ∀ i, Sp R (g i)) (hφ : Sp S φ) (hA : ∀ k, Sp S (A k)) :
    ∑ j, bf (g j) φ (curlf A j) = ∑ l, bf (rgt g l) φ (A l) := by
  have T : ∀ j j' (x : ZP → ℝ), bf (g j) φ (dl (eZ j') x) = bf (dl (-eZ j') (g j)) φ x :=
    fun j j' x => bf_dl_right (hg j) hφ (eZ j') (hE1 j') (hE2 j') x
  have K : ∀ j j', Sp (R + 1) (dl (-eZ j') (g j)) := fun j j' => sp_dlN (hg j) j'
  have B : ∀ j j' j'' (x y : ZP → ℝ),
      bf (g j) φ (dl (eZ j') x - dl (eZ j'') y) =
        bf (dl (-eZ j') (g j)) φ x - bf (dl (-eZ j'') (g j)) φ y := by
    intro j j' j'' x y
    rw [bf_sub_right (hg j) hφ, T j j' x, T j j'' y]
  simp only [Fin.sum_univ_three, curlf, rgt]
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (0 : Fin 3) + 2 = 2 := rfl
  have e3 : (1 : Fin 3) + 1 = 2 := rfl
  have e4 : (1 : Fin 3) + 2 = 0 := rfl
  have e5 : (2 : Fin 3) + 1 = 0 := rfl
  have e6 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [e1, e2, e3, e4, e5, e6]
  rw [B 0 1 2, B 1 2 0, B 2 0 1,
    bf_sub_ker (K 1 2) (K 2 1) hφ, bf_sub_ker (K 2 0) (K 0 2) hφ,
    bf_sub_ker (K 0 1) (K 1 0) hφ]
  ring

theorem lft_rgt_comm (n : Fin 3 → Fin 3 → ZP → ℝ) (k l : Fin 3) :
    rgt (fun j => lft (fun i => n i j) k) l = lft (fun i => rgt (n i) l) k := by
  unfold rgt lft
  simp only [dl_sub]
  rw [dl_comm (-eZ (l + 2)) (eZ (k + 2)), dl_comm (-eZ (l + 2)) (eZ (k + 1)),
    dl_comm (-eZ (l + 1)) (eZ (k + 2)), dl_comm (-eZ (l + 1)) (eZ (k + 1))]
  funext x
  simp only [Pi.sub_apply]
  ring

/-- the transport identity: `⟨dA, n dA'⟩ = ∑_{kl} ⟨A_k, (Qm n)_{kl} A'_l⟩` -/
theorem form_curl {R S : ℕ} {n : Fin 3 → Fin 3 → ZP → ℝ} {A A' : Fin 3 → ZP → ℝ}
    (hn : ∀ i j, Sp R (n i j)) (hA : ∀ k, Sp S (A k)) (hA' : ∀ k, Sp S (A' k)) :
    form (n) (curlf A) (curlf A') = ∑ k, ∑ l, bf (Qm n k l) (A k) (A' l) := by
  unfold form
  rw [Finset.sum_comm]
  have h1 : ∀ j, ∑ i, bf (n i j) (curlf A i) (curlf A' j) =
      ∑ k, bf (lft (fun i => n i j) k) (A k) (curlf A' j) := fun j =>
    lftT (fun i => hn i j) hA _
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [rgtT (g := fun j => lft (fun i => n i j) k) (fun j => lft_sp (fun i => hn i j) k) (hA k) hA',
    ]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [lft_rgt_comm]
  rfl

end SymF
end Lat3
end UVLean
