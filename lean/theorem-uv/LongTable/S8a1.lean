/- Reply 21, job A (part 1): the plaquette convention.  `toP` turns a kernel in vector indices into one in
   plaquette indices (`I = 3 - i`, sign of the `13` component), it is an involution, preserves `KernelOK`,
   and `nulK τ σ = toP (Kn τ σ)`; `ddk = Kn τ₀ 0`.  No `sorry`. -/
import LongTable.S7f29

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- vector-index kernel ↔ plaquette-index kernel (the same formula in both directions) -/
def toP (m : Fin 3 → Fin 3 → ZP → ℝ) : Fin 3 → Fin 3 → ZP → ℝ :=
  fun I J d => sg I * sg J * m (Fin.rev I) (Fin.rev J) d

theorem toP_toP (m : Fin 3 → Fin 3 → ZP → ℝ) : toP (toP m) = m := by
  funext I J d
  simp only [toP, sg_rev, Fin.rev_rev]
  have h1 := sg_sq I
  have h2 := sg_sq J
  calc sg I * sg J * (sg I * sg J * m I J d) = (sg I * sg I) * (sg J * sg J) * m I J d := by ring
    _ = m I J d := by rw [h1, h2]; ring

theorem nulK_eq_toP (τ σ : Fin 3 → ZP → ℝ) : nulK τ σ = toP (Kn τ σ) := rfl

theorem toP_add (m m' : Fin 3 → Fin 3 → ZP → ℝ) :
    toP (fun I J d => m I J d + m' I J d) = fun I J d => toP m I J d + toP m' I J d := by
  funext I J d; unfold toP; ring

theorem toP_support {m : Fin 3 → Fin 3 → ZP → ℝ} (I J : Fin 3) (d : ZP) (h : toP m I J d ≠ 0) :
    m (Fin.rev I) (Fin.rev J) d ≠ 0 := by
  intro h0; apply h; unfold toP; rw [h0]; ring

/-- the field `φ'(z, i) = sg i · φ(z, rev i)` -/
noncomputable def revF (φ : (ZP × Fin 3) →₀ ℝ) : (ZP × Fin 3) →₀ ℝ :=
  Finsupp.onFinset (φ.support.image (fun u => (u.1, Fin.rev u.2))) (fun u => sg u.2 * φ (u.1, Fin.rev u.2))
    (by
      intro u hu
      rw [Finset.mem_image]
      refine ⟨(u.1, Fin.rev u.2), ?_, by simp⟩
      rw [Finsupp.mem_support_iff]
      intro h0; apply hu; simp [h0])

theorem revF_apply (φ : (ZP × Fin 3) →₀ ℝ) (z : ZP) (i : Fin 3) :
    revF φ (z, i) = sg i * φ (z, Fin.rev i) := by
  unfold revF; simp [Finsupp.onFinset_apply]

theorem sqNorm_revF (φ : (ZP × Fin 3) →₀ ℝ) :
    UVLean.Lat3.sqNorm (revF φ) = UVLean.Lat3.sqNorm φ := by
  unfold UVLean.Lat3.sqNorm
  have hsub : (revF φ).support ⊆ φ.support.image (fun u => (u.1, Fin.rev u.2)) := by
    intro u hu
    rw [Finsupp.mem_support_iff] at hu
    rw [Finset.mem_image]
    refine ⟨(u.1, Fin.rev u.2), ?_, by simp⟩
    rw [Finsupp.mem_support_iff]
    intro h0; apply hu; rw [show u = (u.1, u.2) from rfl, revF_apply, h0]; simp
  rw [Finsupp.sum_of_support_subset (revF φ) hsub (fun _ v => v ^ 2) (by intros; simp)]
  rw [Finset.sum_image (by
    intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Fin.rev_injective h.2))]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [revF_apply]
  simp only [Fin.rev_rev]
  have := sg_sq (Fin.rev u.2)
  calc (sg (Fin.rev u.2) * φ (u.1, u.2)) ^ 2 = (sg (Fin.rev u.2) * sg (Fin.rev u.2)) * φ (u.1, u.2) ^ 2 := by ring
    _ = _ := by rw [this]; ring

theorem kernelForm_toP (m : Fin 3 → Fin 3 → ZP → ℝ) (φ : (ZP × Fin 3) →₀ ℝ) :
    kernelForm (toP m) φ = kernelForm m (revF φ) := by
  unfold kernelForm
  refine finsum_congr (fun z => ?_)
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun I => ?_)
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun J => ?_)
  refine finsum_congr (fun d => ?_)
  simp only [Fin.revPerm_apply, revF_apply, Fin.rev_rev, toP, sg_rev]
  ring

theorem kernelOK_toP {κ : ℝ} {R : ℕ} {m : Fin 3 → Fin 3 → ZP → ℝ} (h : KernelOK κ R m) :
    KernelOK κ R (toP m) where
  one_le := h.one_le
  finite := by
    refine (h.finite.image (fun x : Fin 3 × Fin 3 × ZP => (Fin.rev x.1, Fin.rev x.2.1, x.2.2))).subset ?_
    intro x hx
    simp only [Function.mem_support] at hx
    refine ⟨(Fin.rev x.1, Fin.rev x.2.1, x.2.2), ?_, by simp⟩
    simp only [Function.mem_support]
    exact toP_support _ _ _ hx |> fun h => by simpa using h
  range := by
    intro I J d hd
    unfold toP
    rw [h.range _ _ d hd]; ring
  symm := by
    intro I J d
    unfold toP
    rw [h.symm (Fin.rev I) (Fin.rev J) d]
    ring
  elliptic := by
    intro φ
    rw [kernelForm_toP]
    have := h.elliptic (revF φ)
    rw [sqNorm_revF] at this
    exact this

end SymF
end Lat3
end UVLean
