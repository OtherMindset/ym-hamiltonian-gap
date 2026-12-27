/- Reply 18, Lemma 6.6 (iii), part 2: `|(da)_P|² ≤ 256 N log(2N) ‖dA‖²` for a face, in the box. -/
import LongTable.Coarse1

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem eidx_coord {N : ℕ} {μ j : Fin 3} (hj : j ≠ μ) {s s' : Site} (h : eidx N μ s = eidx N μ s') :
    (s j = 0 ↔ s' j = 0) := by
  unfold eidx at h
  simp only [Prod.mk.injEq, true_and, decide_eq_decide] at h
  rcases f3_cases μ j with h0 | h0 | h0
  · exact absurd h0 hj
  · subst h0; exact h.1
  · subst h0; exact h.2

theorem sum_four_le {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → ℝ) (hF : ∀ i, 0 ≤ F i)
    {i1 i2 i3 i4 : ι} (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4) (h23 : i2 ≠ i3) (h24 : i2 ≠ i4)
    (h34 : i3 ≠ i4) : F i1 + F i2 + F i3 + F i4 ≤ ∑ i, F i := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := F) (Finset.subset_univ ({i1, i2, i3, i4} : Finset ι))
    (fun i _ _ => hF i)
  rw [Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
    Finset.sum_insert (by simp [h34]), Finset.sum_singleton] at h
  linarith

theorem loop_bound {N : ℕ} (hN : 2 ≤ N) {X : Fld} (hX : SupL N X) {β ν ρ : Fin 3} (hβν : β ≠ ν)
    (hρβ : ρ ≠ β) (hρν : ρ ≠ ν) {t : ℤ} (ht : t = 0 ∨ t = N) :
    (esumB N X β (Pi.single ρ t) + esumB N X ν (Function.update (Pi.single ρ t) β (N : ℤ)) -
        esumB N X β (Function.update (Pi.single ρ t) ν (N : ℤ)) - esumB N X ν (Pi.single ρ t)) ^ 2 ≤
      256 * N * Real.log (2 * N) * Ener N X := by
  obtain ⟨ψ, -, -, -, hE, -, hedge, -⟩ := stepB hN hX
  set Y := addG N X ψ with hY
  set s0 : Site := Pi.single ρ t with hs0
  have hNpos : (0 : ℤ) < N := by exact_mod_cast (by omega : 0 < N)
  have s0β : s0 β = 0 := by simp [hs0, Pi.single_apply, hρβ.symm]
  have s0ν : s0 ν = 0 := by simp [hs0, Pi.single_apply, hρν.symm]
  have s0ρ : s0 ρ = t := by simp [hs0]
  -- the telescoping part cancels
  have hcancel : esumB N X β s0 + esumB N X ν (Function.update s0 β (N : ℤ)) -
        esumB N X β (Function.update s0 ν (N : ℤ)) - esumB N X ν s0 =
      esumB N Y β s0 + esumB N Y ν (Function.update s0 β (N : ℤ)) -
        esumB N Y β (Function.update s0 ν (N : ℤ)) - esumB N Y ν s0 := by
    simp only [hY, esumB_addG]
    have e1 : Function.update s0 β 0 = s0 := by
      funext j; by_cases hj : j = β
      · subst hj; simp [s0β]
      · simp [Function.update_of_ne hj]
    have e4 : Function.update s0 ν 0 = s0 := by
      funext j; by_cases hj : j = ν
      · subst hj; simp [s0ν]
      · simp [Function.update_of_ne hj]
    have e2 : Function.update (Function.update s0 β (N : ℤ)) ν 0 = Function.update s0 β (N : ℤ) := by
      funext j; by_cases hj : j = ν
      · subst hj; simp [Function.update_of_ne hβν.symm, s0ν]
      · simp [Function.update_of_ne hj]
    have e3 : Function.update (Function.update s0 ν (N : ℤ)) β 0 = Function.update s0 ν (N : ℤ) := by
      funext j; by_cases hj : j = β
      · subst hj; simp [Function.update_of_ne hβν, s0β]
      · simp [Function.update_of_ne hj]
    have e5 : Function.update (Function.update s0 β (N : ℤ)) ν (N : ℤ) =
        Function.update (Function.update s0 ν (N : ℤ)) β (N : ℤ) := Function.update_comm hβν _ _ _
    rw [e1, e2, e3, e4, e5]
    ring
  rw [hcancel]
  -- corners
  have c1 : ∀ j, j ≠ β → s0 j = 0 ∨ s0 j = N := by
    intro j hj
    by_cases h : j = ρ
    · subst h; rw [s0ρ]; exact ht
    · left; simp [hs0, Pi.single_apply, h]
  have c4 : ∀ j, j ≠ ν → s0 j = 0 ∨ s0 j = N := by
    intro j hj
    by_cases h : j = ρ
    · subst h; rw [s0ρ]; exact ht
    · left; simp [hs0, Pi.single_apply, h]
  have c2 : ∀ j, j ≠ ν → Function.update s0 β (N : ℤ) j = 0 ∨ Function.update s0 β (N : ℤ) j = N := by
    intro j hj
    by_cases h : j = β
    · subst h; right; simp
    · rw [Function.update_of_ne h]; exact c4 j hj
  have c3 : ∀ j, j ≠ β → Function.update s0 ν (N : ℤ) j = 0 ∨ Function.update s0 ν (N : ℤ) j = N := by
    intro j hj
    by_cases h : j = ν
    · subst h; right; simp
    · rw [Function.update_of_ne h]; exact c1 j hj
  -- the four edge terms
  set F : Fin 3 × Bool × Bool → ℝ := fun i =>
    ∑ k ∈ range N, Y i.1 (pt N i.1 (i.1 + 1) (i.1 + 2) i.2.1 i.2.2 k 0 0) ^ 2 with hF
  have hFnn : ∀ i, 0 ≤ F i := fun i => Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hedgeF : edgeSum N Y = ∑ i, F i := by
    unfold edgeSum
    simp [hF, Fintype.sum_prod_type]
  have t1 := edge_term c1 Y
  have t2 := edge_term c2 Y
  have t3 := edge_term c3 Y
  have t4 := edge_term c4 Y
  have d12 : eidx N β s0 ≠ eidx N ν (Function.update s0 β (N : ℤ)) := by
    intro h; simp [eidx] at h; exact hβν h.1
  have d14 : eidx N β s0 ≠ eidx N ν s0 := by intro h; simp [eidx] at h; exact hβν h.1
  have d23 : eidx N ν (Function.update s0 β (N : ℤ)) ≠ eidx N β (Function.update s0 ν (N : ℤ)) := by
    intro h; simp [eidx] at h; exact hβν h.1.symm
  have d34 : eidx N β (Function.update s0 ν (N : ℤ)) ≠ eidx N ν s0 := by
    intro h; simp [eidx] at h; exact hβν h.1
  have d13 : eidx N β s0 ≠ eidx N β (Function.update s0 ν (N : ℤ)) := by
    intro h
    have := (eidx_coord (N := N) hβν.symm h)
    rw [Function.update_self] at this
    have h1 : s0 ν = 0 := s0ν
    have : (N : ℤ) = 0 := this.mp h1 |>.symm ▸ rfl
    omega
  have d24 : eidx N ν (Function.update s0 β (N : ℤ)) ≠ eidx N ν s0 := by
    intro h
    have := (eidx_coord (N := N) hβν h)
    rw [Function.update_self] at this
    have : (N : ℤ) = 0 := (this.mpr s0β)
    omega
  have key := sum_four_le F hFnn
    (i1 := eidx N β s0) (i2 := eidx N ν (Function.update s0 β (N : ℤ)))
    (i3 := eidx N β (Function.update s0 ν (N : ℤ))) (i4 := eidx N ν s0) d12 d13 d14 d23 d24.symm.symm d34
  set a := esumB N Y β s0
  set b := esumB N Y ν (Function.update s0 β (N : ℤ))
  set c := esumB N Y β (Function.update s0 ν (N : ℤ))
  set d := esumB N Y ν s0
  have b1 : a ^ 2 ≤ N * F (eidx N β s0) := by
    have := sq_esum_le N Y β s0; rw [t1] at this; exact this
  have b2 : b ^ 2 ≤ N * F (eidx N ν (Function.update s0 β (N : ℤ))) := by
    have := sq_esum_le N Y ν (Function.update s0 β (N : ℤ)); rw [t2] at this; exact this
  have b3 : c ^ 2 ≤ N * F (eidx N β (Function.update s0 ν (N : ℤ))) := by
    have := sq_esum_le N Y β (Function.update s0 ν (N : ℤ)); rw [t3] at this; exact this
  have b4 : d ^ 2 ≤ N * F (eidx N ν s0) := by
    have := sq_esum_le N Y ν s0; rw [t4] at this; exact this
  have hS : (a + b - c - d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a + d), sq_nonneg (b + c),
      sq_nonneg (b + d), sq_nonneg (c - d)]
  have hNr : (0 : ℝ) ≤ N := by positivity
  have hEY : Ener N Y = Ener N X := hE
  have h64 : edgeSum N Y ≤ 64 * Real.log (2 * N) * Ener N X := hedge
  have hsumF : N * (F (eidx N β s0) + F (eidx N ν (Function.update s0 β (N : ℤ))) +
      F (eidx N β (Function.update s0 ν (N : ℤ))) + F (eidx N ν s0)) ≤ N * edgeSum N Y := by
    rw [hedgeF]; exact mul_le_mul_of_nonneg_left key hNr
  have hE0 : 0 ≤ Ener N X := Ener_nonneg N X
  have hL0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  calc (a + b - c - d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := hS
    _ ≤ 4 * (N * (F (eidx N β s0) + F (eidx N ν (Function.update s0 β (N : ℤ))) +
      F (eidx N β (Function.update s0 ν (N : ℤ))) + F (eidx N ν s0))) := by linarith
    _ ≤ 4 * (N * edgeSum N Y) := by linarith
    _ ≤ 4 * (N * (64 * Real.log (2 * N) * Ener N X)) := by
        have := mul_le_mul_of_nonneg_left h64 hNr; linarith
    _ = 256 * N * Real.log (2 * N) * Ener N X := by ring

end
end Cube
end UVLean
