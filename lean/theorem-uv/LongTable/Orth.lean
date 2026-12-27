/- Reply 16, Step A: a finite-dimensional normal-equation lemma in plain function types. -/
import Mathlib

namespace UVLean
namespace Cube

/-- normal equations are solvable: `x + T u ⟂ range T` -/
theorem exists_orth {ι κ : Type} [Fintype ι] [Fintype κ] (T : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (x : κ → ℝ) :
    ∃ u : ι → ℝ, ∀ v : ι → ℝ, ∑ k, (x k + T u k) * T v k = 0 := by
  classical
  let K : Submodule ℝ (EuclideanSpace ℝ κ) :=
    { carrier := {y | ∃ u : ι → ℝ, y.ofLp = T u}
      add_mem' := by
        rintro a b ⟨u, hu⟩ ⟨w, hw⟩
        exact ⟨u + w, by simp [hu, hw]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨u, hu⟩
        exact ⟨c • u, by simp [hu]⟩ }
  let X : EuclideanSpace ℝ κ := WithLp.toLp 2 x
  let Y := K.starProjection X
  have hY : Y ∈ K := K.starProjection_apply_mem X
  obtain ⟨w, hw⟩ := hY
  have horth : X - Y ∈ Kᗮ := K.sub_starProjection_mem_orthogonal X
  refine ⟨-w, fun v => ?_⟩
  have hmem : (WithLp.toLp 2 (T v) : EuclideanSpace ℝ κ) ∈ K := ⟨v, rfl⟩
  have := (Submodule.mem_orthogonal K (X - Y)).mp horth _ hmem
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
  have e1 : ∀ k, x k + T (-w) k = (X - Y).ofLp k := by
    intro k
    simp only [map_neg, Pi.neg_apply, WithLp.ofLp_sub, Pi.sub_apply]
    have : Y.ofLp k = T w k := by rw [hw]
    rw [this]; simp [X]; ring
  rw [← this]
  exact Finset.sum_congr rfl (fun k _ => by rw [e1 k])

end Cube
end UVLean
