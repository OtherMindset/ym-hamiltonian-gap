/- Reply 24, job B1 step 4 (part 2): `m_P` is invertible on `P`. No `sorry`. -/
import LongTable.S11d1

open Finset

namespace UVLean
namespace Decay

noncomputable section

variable {ι : Type*} [DecidableEq ι] (P : Finset ι)

theorem exists_J (m : ι → ι → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hlow : ∀ F, κ⁻¹ * dotP P F F ≤ dotP P F (mulP P m F)) (J' : ι → ℝ) :
    ∃ J : ι → ℝ, ∀ u ∈ P, mulP P m J u = J' u := by
  classical
  let ext : (↥P → ℝ) → ι → ℝ := fun f u => if h : u ∈ P then f ⟨u, h⟩ else 0
  let T : (↥P → ℝ) →ₗ[ℝ] (↥P → ℝ) :=
    { toFun := fun f u => ∑ v : ↥P, m u.1 v.1 * f v
      map_add' := fun f g => by ext u; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by ext u; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring }
  have hT : ∀ f u, T f u = mulP P m (ext f) u.1 := by
    intro f u
    show ∑ v : ↥P, m u.1 v.1 * f v = _
    unfold mulP
    rw [← Finset.sum_coe_sort P]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [ext, v.2]
  have hdot : ∀ f g, ∑ u : ↥P, g u * T f u = dotP P (ext g) (mulP P m (ext f)) := by
    intro f g
    unfold dotP
    rw [← Finset.sum_coe_sort P]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [ext, u.2, hT]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h1 := hlow (ext f)
    have h2 : dotP P (ext f) (mulP P m (ext f)) = 0 := by
      rw [← hdot f f, hf]; simp
    have h3 : dotP P (ext f) (ext f) = 0 := by
      have := dotP_self_nonneg P (ext f)
      have : κ⁻¹ * dotP P (ext f) (ext f) ≤ 0 := by rw [h2] at h1; exact h1
      have hk : 0 < κ⁻¹ := inv_pos.mpr hκ
      nlinarith
    funext u
    have := dotP_eq_zero_of P h3 u.1 u.2
    simpa [ext, u.2] using this
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨f, hf⟩ := hsurj (fun u => J' u.1)
  refine ⟨ext f, fun u hu => ?_⟩
  have := congrFun hf ⟨u, hu⟩
  rw [hT] at this
  exact this

end
end Decay
