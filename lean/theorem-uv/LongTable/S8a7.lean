/- Reply 21, job A (part 7): Lemma 7.3 (b) in the plaquette convention.  No `sorry`. -/
import LongTable.S8a6
import LongTable.S7f26

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem sum_dT_sq {M : ℕ} [NeZero M] (A : SymE.TZ M → Fin 3 → ℝ) (z : SymE.TZ M) :
    ∑ I, (UVLean.Cube.dT (n := fun _ : Fin 3 => M) (fun l => A l.1 l.2) (z, I)) ^ 2
      = ∑ i, (SymE.curlM A z i) ^ 2 := by
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun I => ?_)
  rw [dT_eq_curlM, mul_pow, sq (sg I), sg_sq]
  simp

/-- the torus bound of Lemma 7.3 (b), for a kernel in link indices, with the plaquette curl `dT`:
`|⟨X, H X⟩| ≤ ε ‖dT X‖²` for every real link field `X` on the torus with equal sides `M ≥ M₀`. -/
def TorusBP (H : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (ε : ℝ) (M₀ : ℕ) : Prop :=
  ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ X : Lat3.Link (fun _ : Fin 3 => M) → ℝ,
    |∑ z : Lat3.Site (fun _ : Fin 3 => M), ∑ i, ∑ j, ∑ d ∈ Bx R,
        H i j d * X (z, i) * X (z + Lat3.dsp (fun _ => M) d, j)| ≤
      ε * ∑ z : Lat3.Site (fun _ : Fin 3 => M), ∑ I, (UVLean.Cube.dT X (z, I)) ^ 2

theorem torusB_of_P {H : Fin 3 → Fin 3 → ZP → ℝ} {R : ℕ} {ε : ℝ} {M₀ : ℕ}
    (h : TorusBP H R ε M₀) : TorusB H R ε M₀ := by
  intro M _ hM A
  have := h M hM (fun l => A l.1 l.2)
  have e2 : ∀ z : SymE.TZ M, ∑ i, ∑ j, ∑ d ∈ Bx R, H i j d * (fun l : Lat3.Site (fun _ : Fin 3 => M) × Fin 3 => A l.1 l.2) (z, i) *
      (fun l : Lat3.Site (fun _ : Fin 3 => M) × Fin 3 => A l.1 l.2) (z + Lat3.dsp (fun _ : Fin 3 => M) d, j)
      = ∑ i, ∑ j, ∑ d ∈ Bx R, H i j d * A z i * A (SymE.shZ d z) j := by
    intro z
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun d _ => ?_)))
    rw [← shZ_eq_add_dsp]
  rw [Finset.sum_congr rfl (fun z _ => e2 z), Finset.sum_congr rfl (fun z _ => sum_dT_sq A z)] at this
  exact this

/-- **Lemma 7.3 (b), plaquette convention.**  `H` symmetric of range `R` with
`⟨A + dψ, H (A + dψ)⟩ = ⟨A, H A⟩` for all finitely supported `A, ψ` (this gives `H D = 0`), and the torus
bound `|⟨X, H X⟩| ≤ ε ‖dT X‖²` for `M ≥ M₀`.  Then `⟨A, H A⟩ = ⟨dA, n dA⟩` for a symmetric kernel `n`
in plaquette indices, of range `R + 2`, bounded by `3200 (2R+5)^9 ε`. -/
theorem lemma73bP {R : ℕ} {H : Fin 3 → Fin 3 → ZP → ℝ} (hH : ∀ i j, Sp R (H i j))
    (hsym : ∀ i j d, H i j d = H j i (-d))
    (hinv : ∀ (S : ℕ) (A : Fin 3 → ZP → ℝ) (ψ : ZP → ℝ), (∀ k, Sp S (A k)) → Sp S ψ →
        form H (fun k => A k + dl (eZ k) ψ) (fun k => A k + dl (eZ k) ψ) = form H A A)
    {ε : ℝ} (hε : 0 ≤ ε) {M₀ : ℕ} (hyp : TorusBP H R ε M₀) :
    ∃ n : Fin 3 → Fin 3 → ZP → ℝ, (∀ I J d, n I J d = n J I (-d)) ∧
      (∀ I J, Sp (R + 2) (n I J)) ∧
      (∀ I J, Bd (3200 * (2 * ((R + 2 : ℕ) : ℝ) + 1) ^ 9 * ε) (n I J)) ∧
      (∀ (S : ℕ) (A : Fin 3 → ZP → ℝ), (∀ k, Sp S (A k)) →
        form H A A = form n (curlP A) (curlP A)) := by
  obtain ⟨h1, h2, h3, h4⟩ := lemma73b_exists hH hsym (hHD_of_inv hH hsym hinv) hε (torusB_of_P hyp)
  refine ⟨toP (nsym (n0B H)), fun I J d => ?_, fun I J => sp_toP h2 I J, fun I J => bd_toP h3 I J,
    fun S A hA => ?_⟩
  · unfold toP
    rw [h1 (Fin.rev I) (Fin.rev J) d]; ring
  · rw [form_curlP, toP_toP]
    exact h4 S A hA

end SymF
end Lat3
end UVLean
