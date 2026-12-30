/- Reply 25, job C3 (assembly): from bounds on the mixed terms to `|Hb(𝔅ζ,𝔅ζ) − Σ a_c| ≤ δ₀ Σ a_c`. Pure bookkeeping. No `sorry`. -/
import LongTable.S11p6

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

/-- abstract assembly: `X c c'` the mixed terms, `z c ≥ 0` the norms of `ζ_c`, `a c` the diagonal values -/
theorem assemble {ι : Type} [Fintype ι] (nb : ι → ι → Prop) (X : ι → ι → ℝ) (z a : ι → ℝ)
    (Dn ε Cz : ℝ) (hDn : 0 ≤ Dn) (hε : 0 ≤ ε) (hz : ∀ c, 0 ≤ z c) (hCz : ∀ c, z c ^ 2 ≤ Cz * a c) (ha : ∀ c, 0 ≤ a c)
    (hdiag : ∀ c, X c c = a c)
    (hfar : ∀ c c', c ≠ c' → ¬ nb c c' → X c c' = 0)
    (hmix : ∀ c c', c ≠ c' → |X c c'| ≤ ε * z c * z c')
    (hnb : ∀ c, ((Finset.univ.filter (fun c' => nb c c')).card : ℝ) ≤ Dn)
    (hsymm : ∀ c c', nb c c' → nb c' c) :
    |∑ c, ∑ c', X c c' - ∑ c, a c| ≤ ε * Dn * Cz * ∑ c, a c := by
  classical
  have hsplit : ∑ c, ∑ c', X c c' - ∑ c, a c = ∑ c, ∑ c' ∈ Finset.univ.filter (fun c' => c' ≠ c), X c c' := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c' => c' ≠ c)]
    have : Finset.univ.filter (fun c' => ¬ c' ≠ c) = {c} := by ext x; simp
    rw [this, Finset.sum_singleton, hdiag]; ring
  rw [hsplit]
  have h1 : ∀ c, ∑ c' ∈ Finset.univ.filter (fun c' => c' ≠ c), |X c c'| ≤
      ∑ c' ∈ Finset.univ.filter (fun c' => nb c c'), ε * ((z c ^ 2 + z c' ^ 2) / 2) := by
    intro c
    have : ∑ c' ∈ Finset.univ.filter (fun c' => c' ≠ c), |X c c'| =
        ∑ c' ∈ Finset.univ.filter (fun c' => c' ≠ c ∧ nb c c'), |X c c'| := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c' _ => ?_
      by_cases h1 : c' ≠ c <;> by_cases h2 : nb c c' <;> simp [h1, h2]
      rw [hfar c c' (Ne.symm h1) h2]
    rw [this]
    refine (Finset.sum_le_sum fun c' hc' => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2)
      (fun x _ _ => by have := hz c; have := hz x; positivity))
    have hne : c ≠ c' := fun h => (Finset.mem_filter.1 hc').2.1 h.symm
    calc |X c c'| ≤ ε * z c * z c' := hmix c c' hne
      _ ≤ ε * ((z c ^ 2 + z c' ^ 2) / 2) := by
        have := sq_nonneg (z c - z c')
        nlinarith [mul_nonneg hε (sq_nonneg (z c - z c'))]
  have h2 : ∀ c, ∑ c' ∈ Finset.univ.filter (fun c' => nb c c'), ε * ((z c ^ 2 + z c' ^ 2) / 2) ≤
      ε * Dn * z c ^ 2 / 2 + ε / 2 * ∑ c' ∈ Finset.univ.filter (fun c' => nb c c'), z c' ^ 2 := by
    intro c
    rw [show ∑ c' ∈ Finset.univ.filter (fun c' => nb c c'), ε * ((z c ^ 2 + z c' ^ 2) / 2) =
      ε / 2 * ((Finset.univ.filter (fun c' => nb c c')).card * z c ^ 2) +
        ε / 2 * ∑ c' ∈ Finset.univ.filter (fun c' => nb c c'), z c' ^ 2 by
      rw [Finset.sum_congr rfl (fun c' _ => show ε * ((z c ^ 2 + z c' ^ 2) / 2) = ε / 2 * z c ^ 2 + ε / 2 * z c' ^ 2 by ring),
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring]
    have := mul_le_mul_of_nonneg_right (hnb c) (sq_nonneg (z c))
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ ε / 2)]
  have h3 : ∑ c, ∑ c' ∈ Finset.univ.filter (fun c' => nb c c'), z c' ^ 2 ≤ Dn * ∑ c, z c ^ 2 := by
    calc ∑ c, ∑ c' ∈ Finset.univ.filter (fun c' => nb c c'), z c' ^ 2
        = ∑ c', ∑ c ∈ Finset.univ.filter (fun c => nb c c'), z c' ^ 2 := by
          rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun c' => Finset.univ.filter (fun c => nb c c'))]
          intro x y; simp
      _ = ∑ c', ((Finset.univ.filter (fun c => nb c c')).card : ℝ) * z c' ^ 2 := by
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c', Dn * z c' ^ 2 := Finset.sum_le_sum fun c' _ => by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have : Finset.univ.filter (fun c => nb c c') = Finset.univ.filter (fun c => nb c' c) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hsymm _ _, hsymm _ _⟩
          rw [this]; exact hnb c'
      _ = Dn * ∑ c, z c ^ 2 := by rw [Finset.mul_sum]
  have h4 : ∑ c, z c ^ 2 ≤ Cz * ∑ c, a c := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => hCz c
  calc |∑ c, ∑ c' ∈ Finset.univ.filter (fun c' => c' ≠ c), X c c'|
      ≤ ∑ c, ∑ c' ∈ Finset.univ.filter (fun c' => c' ≠ c), |X c c'| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ c, (ε * Dn * z c ^ 2 / 2 + ε / 2 * ∑ c' ∈ Finset.univ.filter (fun c' => nb c c'), z c' ^ 2) :=
        Finset.sum_le_sum fun c _ => (h1 c).trans (h2 c)
    _ = ε * Dn / 2 * ∑ c, z c ^ 2 + ε / 2 * ∑ c, ∑ c' ∈ Finset.univ.filter (fun c' => nb c c'), z c' ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    _ ≤ ε * Dn / 2 * ∑ c, z c ^ 2 + ε / 2 * (Dn * ∑ c, z c ^ 2) := by gcongr
    _ = ε * Dn * ∑ c, z c ^ 2 := by ring
    _ ≤ ε * Dn * (Cz * ∑ c, a c) := by gcongr
    _ = ε * Dn * Cz * ∑ c, a c := by ring

end Blk
end Lat3
end UVLean
