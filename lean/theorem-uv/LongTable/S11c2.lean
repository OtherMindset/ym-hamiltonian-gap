/- Reply 24, job B1 step 3 (part 2): the vectors `σ_e`. No `sorry`. -/
import LongTable.S11c1
import LongTable.S11b3
import LongTable.S10g4

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor} [∀ i, NeZero (n' i)]

open Cube

/-- the plaquettes of the closed cell with root `q` -/
noncomputable def pcell (N : ℕ) (q : Site n) : Finset (Site n' × Fin 3) :=
  Finset.univ.filter (fun u => ∃ z : Cube7.ZP, Cube7.PlaqIn (N : ℤ) z u.2 ∧ u.1 = embSite N n' q + dsp n' z)

/-- scalar fields supported on free links -/
def Efree (N : ℕ) : Submodule ℝ (Link n' → ℝ) where
  carrier := {X | ∀ l, ¬ isFree N l → X l = 0}
  add_mem' := fun ha hb l hl => by simp [ha l hl, hb l hl]
  zero_mem' := fun l _ => rfl
  smul_mem' := fun c x hx l hl => by simp [hx l hl]

theorem sigma_exists (N : ℕ) (q : Site n) (K : ℝ) (hK : 0 ≤ K) (l : Link n')
    (hfb : ∀ X ∈ Efree (n' := n') N, ∀ M : ℝ, 0 ≤ M → (∀ u ∈ pcell (n' := n') N q, |dT X u| ≤ M) →
      |X l| ≤ K * M) :
    ∃ σ : Site n' × Fin 3 → ℝ, (∀ u, σ u ≠ 0 → u ∈ pcell (n' := n') N q) ∧
      ∑ u, σ u ^ 2 ≤ K ^ 2 ∧ ∀ X ∈ Efree (n' := n') N, X l = ∑ u, σ u * dT X u := by
  set P := pcell (n' := n') N q with hP
  let A : ↥(Efree (n' := n') N) →ₗ[ℝ] EuclideanSpace ℝ P :=
    { toFun := fun X => WithLp.toLp 2 (fun u : P => dT X.1 u.1)
      map_add' := fun X Y => by ext u; simp [dT]; ring
      map_smul' := fun c X => by ext u; simp [dT]; ring }
  let φ : ↥(Efree (n' := n') N) →ₗ[ℝ] ℝ :=
    { toFun := fun X => X.1 l
      map_add' := fun X Y => by simp
      map_smul' := fun c X => by simp }
  have hb : ∀ X, |φ X| ≤ K * ‖A X‖ := by
    intro X
    refine hfb X.1 X.2 ‖A X‖ (norm_nonneg _) (fun u hu => ?_)
    have := PiLp.norm_apply_le (A X) ⟨u, hu⟩
    simpa [A] using this
  obtain ⟨σ', hσ'K, hσ'⟩ := riesz_range A φ K hK hb
  refine ⟨fun u => if h : u ∈ P then σ' ⟨u, h⟩ else 0, ?_, ?_, ?_⟩
  · intro u hu
    by_contra h
    exact hu (by simp [h])
  · have h1 : ∑ u : Site n' × Fin 3, (if h : u ∈ P then σ' ⟨u, h⟩ else 0) ^ 2 = ‖σ'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      set g : Site n' × Fin 3 → ℝ := fun u => (if h : u ∈ P then σ' ⟨u, h⟩ else 0) ^ 2 with hg
      have e1 : ∑ u, g u = ∑ u ∈ P, g u :=
        (Finset.sum_subset (Finset.subset_univ P) (fun u _ hu => by simp [g, hu])).symm
      rw [show ∑ u : Site n' × Fin 3, (if h : u ∈ P then σ' ⟨u, h⟩ else 0) ^ 2 = ∑ u, g u from rfl, e1,
        ← Finset.sum_coe_sort P g]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [g, u.2]
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg _) hσ'K 2
  · intro X hX
    have := hσ' ⟨X, hX⟩
    set g : Site n' × Fin 3 → ℝ := fun u => (if h : u ∈ P then σ' ⟨u, h⟩ else 0) * dT X u with hg
    have e1 : ∑ u, g u = ∑ u ∈ P, g u :=
      (Finset.sum_subset (Finset.subset_univ P) (fun u _ hu => by simp [g, hu])).symm
    rw [show ∑ u : Site n' × Fin 3, (if h : u ∈ P then σ' ⟨u, h⟩ else 0) * dT X u = ∑ u, g u from rfl, e1,
      ← Finset.sum_coe_sort P g]
    have h2 : φ ⟨X, hX⟩ = X l := rfl
    rw [← h2, this, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [g, u.2, A, mul_comm]

end Blk
end Lat3
end UVLean
