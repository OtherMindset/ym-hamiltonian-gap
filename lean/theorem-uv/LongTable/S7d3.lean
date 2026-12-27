/- Section 7, job D (part 3): `|m_IJ(d)| ≤ κ` for `KernelOK κ R m` (polarisation).  No `sorry`. -/
import LongTable.S7d2

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cov

/-- `e(p,q) = m_{p.2 q.2}(q.1 - p.1)` -/
def ee' (m : Fin 3 → Fin 3 → ZP → ℝ) (p q : ZP × Fin 3) : ℝ := m p.2 q.2 (q.1 - p.1)

theorem kf_repr (m : Fin 3 → Fin 3 → ZP → ℝ) (φ : (ZP × Fin 3) →₀ ℝ) (S : Finset (ZP × Fin 3))
    (hS : φ.support ⊆ S) (hm : (Function.support fun x : Fin 3 × Fin 3 × ZP => m x.1 x.2.1 x.2.2).Finite) :
    kernelForm m φ = ∑ p ∈ S, ∑ q ∈ S, ee' m p q * φ p * φ q := by
  classical
  have hφ : ∀ p, p ∉ S → φ p = 0 := fun p hp => by
    by_contra h; exact hp (hS (Finsupp.mem_support_iff.2 h))
  set Z : Finset ZP := S.image Prod.fst with hZ
  have hZmem : ∀ z I, φ (z, I) ≠ 0 → z ∈ Z := fun z I h =>
    Finset.mem_image.2 ⟨(z, I), hS (Finsupp.mem_support_iff.2 h), rfl⟩
  -- the inner finsum over d
  have h1 : ∀ z I J, ∑ᶠ d : ZP, m I J d * φ (z, I) * φ (z + d, J) =
      ∑ z' ∈ Z, m I J (z' - z) * φ (z, I) * φ (z', J) := by
    intro z I J
    have e1 : ∑ᶠ d : ZP, m I J d * φ (z, I) * φ (z + d, J) =
        ∑ᶠ z' : ZP, m I J (z' - z) * φ (z, I) * φ (z', J) := by
      refine finsum_eq_of_bijective (fun d => z + d) ?_ ?_
      · exact ⟨fun a b h => add_left_cancel h, fun y => ⟨y - z, by simp⟩⟩
      · intro d; simp
    rw [e1, finsum_eq_sum_of_support_subset _ (s := Z)]
    intro z' hz'
    simp only [Function.mem_support, ne_eq] at hz'
    by_contra h
    apply hz'
    have : φ (z', J) = 0 := by
      by_contra h'; exact h (hZmem _ _ h')
    simp [this]
  unfold kernelForm
  simp only [h1]
  rw [finsum_eq_sum_of_support_subset _ (s := Z)]
  swap
  · intro z hz
    simp only [Function.mem_support, ne_eq] at hz
    by_contra h
    apply hz
    refine Finset.sum_eq_zero (fun I _ => Finset.sum_eq_zero (fun J _ => Finset.sum_eq_zero
      (fun z' _ => ?_)))
    have : φ (z, I) = 0 := by by_contra h'; exact h (hZmem _ _ h')
    simp [this]
  -- now `Σ_{z∈Z} Σ_I Σ_J Σ_{z'∈Z}` against `Σ_{p∈S} Σ_{q∈S}`
  have h2 : ∑ p ∈ S, ∑ q ∈ S, ee' m p q * φ p * φ q =
      ∑ p ∈ Z ×ˢ (Finset.univ : Finset (Fin 3)), ∑ q ∈ Z ×ˢ (Finset.univ : Finset (Fin 3)),
        ee' m p q * φ p * φ q := by
    have hSsub : S ⊆ Z ×ˢ (Finset.univ : Finset (Fin 3)) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, and_true, hZ, Finset.mem_image]
      exact ⟨p, hp, rfl⟩
    rw [Finset.sum_subset hSsub (fun p _ hp => by simp [hφ p hp])]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_subset hSsub (fun q _ hq => by simp [hφ q hq])]
  rw [h2, Finset.sum_product]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  refine Finset.sum_congr rfl (fun I _ => ?_)
  conv_rhs => rw [Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun J _ => Finset.sum_congr rfl (fun z' _ => ?_))
  simp only [ee']

theorem sqNorm_repr (φ : (ZP × Fin 3) →₀ ℝ) (S : Finset (ZP × Fin 3)) (hS : φ.support ⊆ S) :
    sqNorm φ = ∑ p ∈ S, (φ p) ^ 2 := by
  unfold sqNorm
  rw [Finsupp.sum_of_support_subset φ hS _ (fun i _ => by simp)]

theorem diag_bounds {κ : ℝ} {R : ℕ} {m : Fin 3 → Fin 3 → ZP → ℝ} (hm : KernelOK κ R m)
    (p : ZP × Fin 3) : κ⁻¹ ≤ ee' m p p ∧ ee' m p p ≤ κ := by
  classical
  have h := hm.elliptic (Finsupp.single p 1)
  have e1 := kf_repr m (Finsupp.single p (1 : ℝ)) {p} (by
    intro u hu; exact (Finsupp.support_single_subset hu)) hm.finite
  have e2 := sqNorm_repr (Finsupp.single p (1 : ℝ)) {p} (by
    intro u hu; exact (Finsupp.support_single_subset hu))
  rw [e1, e2] at h
  simpa using h

theorem pair_form {κ : ℝ} {R : ℕ} {m : Fin 3 → Fin 3 → ZP → ℝ} (hm : KernelOK κ R m)
    (p q : ZP × Fin 3) (hpq : p ≠ q) (s : ℝ) :
    κ⁻¹ * (1 + s ^ 2) ≤ ee' m p p + s * (ee' m p q + ee' m q p) + s ^ 2 * ee' m q q ∧
    ee' m p p + s * (ee' m p q + ee' m q p) + s ^ 2 * ee' m q q ≤ κ * (1 + s ^ 2) := by
  classical
  set φ : (ZP × Fin 3) →₀ ℝ := Finsupp.single p 1 + Finsupp.single q s with hφ
  have hS : φ.support ⊆ {p, q} := by
    intro u hu
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    apply Finsupp.mem_support_iff.1 hu
    simp [hφ, Finsupp.single_apply, Ne.symm h.1, Ne.symm h.2]
  have hp : φ p = 1 := by simp [hφ, Finsupp.single_apply, hpq]
  have hq : φ q = s := by simp [hφ, Finsupp.single_apply, hpq.symm]
  have h := hm.elliptic φ
  rw [kf_repr m φ {p, q} hS hm.finite, sqNorm_repr φ {p, q} hS] at h
  simp only [Finset.sum_pair hpq, hp, hq] at h
  constructor
  · have := h.1; nlinarith
  · have := h.2; nlinarith

theorem abs_m_le {κ : ℝ} {R : ℕ} {m : Fin 3 → Fin 3 → ZP → ℝ} (hm : KernelOK κ R m)
    (I J : Fin 3) (d : ZP) : |m I J d| ≤ κ := by
  have hκ := hm.one_le
  have hκi : 0 < κ⁻¹ := inv_pos.2 (by linarith)
  have hκi1 : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hκ
  by_cases hd : (0 : ZP) = d ∧ I = J
  · obtain ⟨rfl, rfl⟩ := hd
    have := diag_bounds hm ((0 : ZP), I)
    simp only [ee', sub_zero] at this
    rw [abs_of_nonneg (by linarith [this.1])]; exact this.2
  · have hpq : ((0 : ZP), I) ≠ (d, J) := by
      intro h; apply hd
      have := Prod.mk.inj h
      exact ⟨this.1, this.2⟩
    have hsym : ee' m (d, J) (0, I) = ee' m (0, I) (d, J) := by
      simp only [ee', zero_sub, sub_zero]; exact (hm.symm I J d).symm
    have h1 := (pair_form hm (0, I) (d, J) hpq 1).2
    have h2 := (pair_form hm (0, I) (d, J) hpq (-1)).2
    have d1 := diag_bounds hm ((0 : ZP), I)
    have d2 := diag_bounds hm (d, J)
    have em : ee' m (0, I) (d, J) = m I J d := by simp [ee']
    rw [hsym, em] at h1 h2
    rw [abs_le]; constructor <;> nlinarith [d1.1, d2.1]

end Cov
end Lat3
end UVLean
