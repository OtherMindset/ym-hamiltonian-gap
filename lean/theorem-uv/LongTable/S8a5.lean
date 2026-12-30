/- Reply 21, job A (part 5): Lemma 7.3 (a) in the plaquette convention, in the form that feeds `lemmaC`.
   No `sorry`. -/
import LongTable.S8a4

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem finsum_mul_pm {α : Type*} (c : ℝ) (hc : c = 1 ∨ c = -1) (g : α → ℝ) :
    ∑ᶠ a, c * g a = c * ∑ᶠ a, g a := by
  rcases hc with rfl | rfl
  · simp
  · simp [finsum_neg_distrib]

theorem bf_pm (c₁ c₂ c₃ : ℝ) (h₁ : c₁ = 1 ∨ c₁ = -1) (h₂ : c₂ = 1 ∨ c₂ = -1) (h₃ : c₃ = 1 ∨ c₃ = -1)
    (f φ ψ : ZP → ℝ) :
    bf (fun d => c₁ * f d) (fun x => c₂ * φ x) (fun x => c₃ * ψ x) = c₁ * c₂ * c₃ * bf f φ ψ := by
  unfold bf
  have hc : c₁ * c₂ * c₃ = 1 ∨ c₁ * c₂ * c₃ = -1 := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;> norm_num
  rw [← finsum_mul_pm _ hc]
  refine finsum_congr (fun p => ?_)
  ring

theorem sg_pm (I : Fin 3) : sg I = 1 ∨ sg I = -1 := by
  fin_cases I <;> simp [sg]

/-- the plaquette field `dA` of a vector field `A`: `(dA)(z, I) = sg I · (curl A)_{rev I}(z)` -/
def curlP (A : Fin 3 → ZP → ℝ) : Fin 3 → ZP → ℝ := fun I x => sg I * curlf A (Fin.rev I) x

theorem form_toP (n : Fin 3 → Fin 3 → ZP → ℝ) (φ ψ : Fin 3 → ZP → ℝ) :
    form n (fun I x => sg I * φ (Fin.rev I) x) (fun J x => sg J * ψ (Fin.rev J) x) =
      form (toP n) φ ψ := by
  unfold form
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun I => ?_)
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun J => ?_)
  have L : bf (n I J) (fun x => sg I * φ I.rev x) (fun x => sg J * ψ J.rev x) =
      sg I * sg J * bf (n I J) (φ I.rev) (ψ J.rev) := by
    have := bf_pm 1 (sg I) (sg J) (Or.inl rfl) (sg_pm I) (sg_pm J) (n I J) (φ I.rev) (ψ J.rev)
    simpa using this
  have hk : toP n (Fin.revPerm I) (Fin.revPerm J) = fun d => (sg I * sg J) * n I J d := by
    funext d; simp [toP, Fin.rev_rev, sg_rev]
  have hc : sg I * sg J = 1 ∨ sg I * sg J = -1 := by
    rcases sg_pm I with h | h <;> rcases sg_pm J with h' | h' <;> rw [h, h'] <;> norm_num
  have R' := bf_pm (sg I * sg J) 1 1 hc (Or.inl rfl) (Or.inl rfl) (n I J) (φ I.rev) (ψ J.rev)
  simp only [mul_one, one_mul] at R'
  show bf (n I J) (fun x => sg I * φ I.rev x) (fun x => sg J * ψ J.rev x) = bf (toP n (Fin.revPerm I) (Fin.revPerm J)) (φ I.rev) (ψ J.rev)
  rw [L, hk, R']

theorem form_curlP (n : Fin 3 → Fin 3 → ZP → ℝ) (A A' : Fin 3 → ZP → ℝ) :
    form n (curlP A) (curlP A') = form (toP n) (curlf A) (curlf A') :=
  form_toP n (curlf A) (curlf A')

theorem sp_toP {R : ℕ} {n : Fin 3 → Fin 3 → ZP → ℝ} (hn : ∀ I J, Sp R (n I J)) (i j : Fin 3) :
    Sp R (toP n i j) := by
  intro x hx; unfold toP; rw [hn _ _ x hx]; ring

theorem bd_toP {B : ℝ} {n : Fin 3 → Fin 3 → ZP → ℝ} (hn : ∀ I J, Bd B (n I J)) (i j : Fin 3) :
    Bd B (toP n i j) := by
  intro x; unfold toP
  rw [abs_mul, abs_mul, abs_sg, abs_sg, one_mul, one_mul]; exact hn _ _ x

/-- **Lemma 7.3 (a), plaquette convention.**  A kernel `n` (plaquette indices) of range `R`, bounded by
`N`, with `⟨dA, n dA'⟩ = 0` for all finitely supported `A, A'` (`dA = curlP A`) is a null kernel
`nulK τ σ`, with `τ = tauA (toP n)`, `σ = sigA (toP n)` of range `R + 2`, bounded by
`17 (2R+5)^4 N`; the conclusion has the hypotheses of `lemmaC` (`hτ hσ hτν hσν`). -/
theorem lemma73aP {R : ℕ} {n : Fin 3 → Fin 3 → ZP → ℝ} (hn : ∀ I J, Sp R (n I J))
    (hform : ∀ (S : ℕ) (A A' : Fin 3 → ZP → ℝ), (∀ k, Sp S (A k)) → (∀ k, Sp S (A' k)) →
      form n (curlP A) (curlP A') = 0)
    {N : ℝ} (hN : 0 ≤ N) (hb : ∀ I J, Bd N (n I J)) :
    ∃ τ σ : Fin 3 → ZP → ℝ, (∀ I J d, n I J d = nulK τ σ I J d) ∧
      (∀ i d, τ i d ≠ 0 → d ∈ Bx (R + 2)) ∧ (∀ j d, σ j d ≠ 0 → d ∈ Bx (R + 2)) ∧
      (∀ i d, |τ i d| ≤ 17 * (2 * ((R + 2 : ℕ) : ℝ) + 1) ^ 4 * N) ∧
      (∀ j d, |σ j d| ≤ 17 * (2 * ((R + 2 : ℕ) : ℝ) + 1) ^ 4 * N) := by
  have h := lemma73a (R := R) (n := toP n) (sp_toP hn) (fun S A A' hA hA' => by
      rw [← form_curlP]; exact hform S A A' hA hA') hN (bd_toP hb)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨tauA (toP n), sigA (toP n), fun I J d => ?_, fun i d hd => ?_, fun j d hd => ?_,
    fun i d => h4 i d, fun j d => h5 j d⟩
  · have e : toP n = Kn (tauA (toP n)) (sigA (toP n)) := by
      funext i j d; exact h1 i j ▸ rfl
    have e2 : toP (toP n) = toP (Kn (tauA (toP n)) (sigA (toP n))) := congrArg toP e
    have := congrFun (congrFun (congrFun e2 I) J) d
    rw [toP_toP] at this
    rw [this]; rfl
  · by_contra hx; exact hd (h2 i d hx)
  · by_contra hx; exact hd (h3 j d hx)

end SymF
end Lat3
end UVLean
