/- Reply 21, job A (part 4): Lemma 7.2 in the plaquette convention.  No `sorry`. -/
import LongTable.S8a3

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem abs_sg (I : Fin 3) : |sg I| = 1 := by
  fin_cases I <;> simp [sg]

/-- the hypothesis of Lemma 7.2 for a kernel in plaquette indices: `⟨dX, m₀ dX⟩ ≥ K₁⁻¹ ‖dX‖²` on the
3-torus with equal sides `M ≥ M₀`, for every real link field `X`, `dX = dT X` the plaquette curl of
`Torus1` (plaquette `(z, I)` with `I ∈ {12, 13, 23}` and `(μ, ν) = planeDirs I`). -/
def TorusHypP (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (K1 : ℝ) (M₀ : ℕ) : Prop :=
  ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ X : Lat3.Link (fun _ : Fin 3 => M) → ℝ,
    K1⁻¹ * ∑ z : Lat3.Site (fun _ : Fin 3 => M), ∑ I, (UVLean.Cube.dT X (z, I)) ^ 2 ≤
      ∑ z : Lat3.Site (fun _ : Fin 3 => M), ∑ I, ∑ J, ∑ d ∈ Bx R,
        m₀ I J d * UVLean.Cube.dT X (z, I) * UVLean.Cube.dT X (z + Lat3.dsp (fun _ => M) d, J)

theorem torusHyp_of_P {m₀ : Fin 3 → Fin 3 → ZP → ℝ} {R : ℕ} {K1 : ℝ} {M₀ : ℕ}
    (h : TorusHypP m₀ R K1 M₀) : SymE.TorusHyp (toP m₀) R K1 M₀ := by
  intro M _ hM A
  have := h M hM (fun l => A l.1 l.2)
  have e1 : ∀ z : SymE.TZ M, ∑ I, (UVLean.Cube.dT (n := fun _ : Fin 3 => M) (fun l => A l.1 l.2) (z, I)) ^ 2
      = ∑ i, (SymE.curlM A z i) ^ 2 := by
    intro z
    refine Fintype.sum_equiv Fin.revPerm _ _ (fun I => ?_)
    rw [dT_eq_curlM, mul_pow, sq (sg I), sg_sq]
    simp
  have e2 : ∀ z : SymE.TZ M, ∑ I, ∑ J, ∑ d ∈ Bx R, m₀ I J d *
        UVLean.Cube.dT (n := fun _ : Fin 3 => M) (fun l => A l.1 l.2) (z, I) *
        UVLean.Cube.dT (n := fun _ : Fin 3 => M) (fun l => A l.1 l.2) (z + Lat3.dsp (fun _ : Fin 3 => M) d, J)
      = ∑ i, ∑ j, ∑ d ∈ Bx R, toP m₀ i j d * SymE.curlM A z i * SymE.curlM A (SymE.shZ d z) j := by
    intro z
    refine Fintype.sum_equiv Fin.revPerm _ _ (fun I => ?_)
    refine Fintype.sum_equiv Fin.revPerm _ _ (fun J => ?_)
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [dT_eq_curlM, dT_eq_curlM, ← shZ_eq_add_dsp]
    simp only [Fin.revPerm_apply, toP, Fin.rev_rev, sg_rev]
    ring
  refine le_of_le_of_eq (le_of_eq_of_le ?_ this) ?_
  · rw [Finset.sum_congr rfl (fun z _ => e1 z)]
  · rw [Finset.sum_congr rfl (fun z _ => e2 z)]

/-- **Lemma 7.2, plaquette convention.**  Kernel `m₀` in plaquette indices; the hypothesis is on `dT`
over the torus with equal sides; the conclusion is `KernelOK` for `m = m₀ + nulK τ 0`, a null kernel
in the form `nulK` with `τ = tau0 C`, `C = Cp K₁ K'` (so `τ_i(x) = C([x = -e_i] - [x = 0])`, supported in
`[-1,1]³`). -/
theorem lemma72P (m₀ : Fin 3 → Fin 3 → ZP → ℝ) (R : ℕ) (K1 K' : ℝ) (h1 : 1 ≤ K1) (h2 : 1 ≤ K')
    (hsymm : ∀ I J d, m₀ I J d = m₀ J I (-d))
    (hK : ∀ I, ∑ J, ∑ d ∈ Bx R, (1 + (n1 d : ℝ)) * |m₀ I J d| ≤ K')
    (hr : ∀ I J d, supNorm d > R → m₀ I J d = 0)
    (M₀ : ℕ) (hyp : TorusHypP m₀ R K1 M₀) :
    KernelOK (max (2 * K1) (K' + 12 * SymE.Cp K1 K')) (R + 1)
      (fun I J d => m₀ I J d + nulK (tau0 (SymE.Cp K1 K')) (fun _ _ => 0) I J d) := by
  have hs : ∀ I J d, toP m₀ I J d = toP m₀ J I (-d) := by
    intro I J d
    unfold toP
    rw [hsymm (Fin.rev I) (Fin.rev J) d]; ring
  have hK' : ∀ I, ∑ J, ∑ d ∈ Bx R, (1 + (n1 d : ℝ)) * |toP m₀ I J d| ≤ K' := by
    intro I
    have := hK (Fin.rev I)
    refine le_of_eq_of_le ?_ this
    refine Fintype.sum_equiv Fin.revPerm _ _ (fun J => ?_)
    refine Finset.sum_congr rfl (fun d _ => ?_)
    simp only [Fin.revPerm_apply, toP, Fin.rev_rev, abs_mul, abs_sg, one_mul]
  have hr' : ∀ I J d, R < supNorm d → toP m₀ I J d = 0 := by
    intro I J d hd
    unfold toP; rw [hr _ _ d hd]; ring
  have := (SymE.lemma72 (toP m₀) R K1 K' h1 h2 hs hK' hr' M₀ (torusHyp_of_P hyp)).2
  have h3 := kernelOK_toP this
  rw [toP_mt] at h3
  exact h3

end SymF
end Lat3
end UVLean
