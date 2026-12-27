/- Section 7, job B (part 4): Lemma 7.1, the matrix `m = Radᵀ Q Rad`.  No `sorry`. -/
import LongTable.S7b3

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

noncomputable section
attribute [local instance] Classical.propDecidable

/-- the matrix `m = Radᵀ Q Rad` on the plaquettes -/
def mQ (W : ℕ) (Q : Pos × Fin 3 → Pos × Fin 3 → ℝ) (u v : Pos × Fin 3) : ℝ :=
  Qbil W Q (Rad (dl u)) (Rad (dl v))

theorem ev_dl_self {W : ℕ} (F : RF) (u : Pos × Fin 3) (hu : u ∈ CP W) :
    ev (fun a b c I => ∑ v ∈ CP W, ev F v * dl v a b c I) u = ev F u := by
  obtain ⟨⟨a, b, c⟩, I⟩ := u
  unfold ev dl
  simp only
  rw [Finset.sum_eq_single ((a, b, c), I)]
  · simp
  · intro v _ hv; simp [Ne.symm hv]
  · intro h; exact absurd hu h

theorem rad_expand (W : ℕ) (F : RF) :
    ∀ e ∈ CL W, ev (Rad F) e = ∑ u ∈ CP W, ev F u * ev (Rad (dl u)) e := by
  intro e he
  have h1 := Rad_support W F (fun a b c I => ∑ v ∈ CP W, ev F v * dl v a b c I)
    (fun u hu => (ev_dl_self F u hu).symm) e he
  rw [h1]
  obtain ⟨⟨a, b, c⟩, μ⟩ := e
  unfold ev
  exact Rad_lin (CP W) (fun v => ev F v) dl a b c μ

/-- B3: the form of `Rad F` is the form `⟨F, m F⟩` -/
theorem form_m (W : ℕ) (Q : Pos × Fin 3 → Pos × Fin 3 → ℝ) (F : RF) :
    Qbil W Q (Rad F) (Rad F) = ∑ u ∈ CP W, ∑ v ∈ CP W, ev F u * mQ W Q u v * ev F v := by
  unfold Qbil mQ
  have h : ∀ e ∈ CL W, ev (Rad F) e = ∑ u ∈ CP W, ev F u * ev (Rad (dl u)) e := rad_expand W F
  calc ∑ e ∈ CL W, ∑ e' ∈ CL W, ev (Rad F) e * Q e e' * ev (Rad F) e'
      = ∑ e ∈ CL W, ∑ e' ∈ CL W, (∑ u ∈ CP W, ev F u * ev (Rad (dl u)) e) * Q e e' *
          (∑ v ∈ CP W, ev F v * ev (Rad (dl v)) e') :=
        Finset.sum_congr rfl (fun e he => Finset.sum_congr rfl (fun e' he' => by rw [h e he, h e' he']))
    _ = ∑ e ∈ CL W, ∑ e' ∈ CL W, ∑ u ∈ CP W, ∑ v ∈ CP W,
          ev F u * (ev (Rad (dl u)) e * Q e e' * ev (Rad (dl v)) e') * ev F v := by
        refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun e' _ => ?_))
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        ring
    _ = ∑ u ∈ CP W, ∑ e ∈ CL W, ∑ e' ∈ CL W, ∑ v ∈ CP W,
          ev F u * (ev (Rad (dl u)) e * Q e e' * ev (Rad (dl v)) e') * ev F v := by
        have h1 : ∀ e ∈ CL W, ∑ e' ∈ CL W, ∑ u ∈ CP W, ∑ v ∈ CP W,
            ev F u * (ev (Rad (dl u)) e * Q e e' * ev (Rad (dl v)) e') * ev F v
            = ∑ u ∈ CP W, ∑ e' ∈ CL W, ∑ v ∈ CP W,
            ev F u * (ev (Rad (dl u)) e * Q e e' * ev (Rad (dl v)) e') * ev F v :=
          fun e _ => Finset.sum_comm
        rw [Finset.sum_congr rfl h1]
        exact Finset.sum_comm
    _ = ∑ u ∈ CP W, ∑ v ∈ CP W, ∑ e ∈ CL W, ∑ e' ∈ CL W,
          ev F u * (ev (Rad (dl u)) e * Q e e' * ev (Rad (dl v)) e') * ev F v := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have h2 : ∀ e ∈ CL W, ∑ e' ∈ CL W, ∑ v ∈ CP W,
            ev F u * (ev (Rad (dl u)) e * Q e e' * ev (Rad (dl v)) e') * ev F v
            = ∑ v ∈ CP W, ∑ e' ∈ CL W,
            ev F u * (ev (Rad (dl u)) e * Q e e' * ev (Rad (dl v)) e') * ev F v :=
          fun e _ => Finset.sum_comm
        rw [Finset.sum_congr rfl h2]
        exact Finset.sum_comm
    _ = ∑ u ∈ CP W, ∑ v ∈ CP W, ev F u * (∑ e ∈ CL W, ∑ e' ∈ CL W, ev (Rad (dl u)) e * Q e e' * ev (Rad (dl v)) e') * ev F v := by
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := rfl

end
end Cube7
end Lat3
end UVLean
