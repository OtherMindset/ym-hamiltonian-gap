/- Reply 17, D3: the global gauge `χ₀` along the coarse edges.  No `sorry`. -/
import LongTable.Glue1

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section
attribute [local instance] Classical.propDecidable

theorem val_mod_iota {n N : ℕ} (hdn : N ∣ n) [NeZero n] (a : ℕ) (t : ℤ) :
    ((((((N * a : ℕ) : ℤ) + t : ℤ) : ZMod n).val : ℤ) % N) = t % N := by
  rw [ZMod.val_intCast]
  rw [Int.emod_emod_of_dvd _ (by exact_mod_cast hdn : (N : ℤ) ∣ n)]
  push_cast
  rw [add_comm]
  exact Int.add_mul_emod_self_left _ _ _

theorem dvd_corner {N : ℕ} (hN : 1 ≤ N) {t : ℤ} (ht : 0 ≤ t ∧ t ≤ N) (h : (N : ℤ) ∣ t) :
    t = 0 ∨ t = N := by
  obtain ⟨k, hk⟩ := h
  have hNr : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have h1 : k ≤ 1 := by by_contra hc; push Not at hc; nlinarith [ht.1, ht.2]
  have h2 : 0 ≤ k := by by_contra hc; push Not at hc; nlinarith [ht.1, ht.2]
  interval_cases k
  · left; linarith
  · right; linarith

theorem ndvd_iota {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : Lat3.CSite N n) {t : Site} (ht : t ∈ Vf N) (j : Fin 3) :
    N ∣ (iota N c t j).val ↔ (t j = 0 ∨ t j = N) := by
  have : NeZero (n j) := ⟨by intro h0; have := hge j; rw [h0] at this; simp at this⟩
  have hm : (((iota N c t j).val : ℤ) % N) = t j % N := val_mod_iota (hd j) (c j).val (t j)
  have htj := mem_Vf.mp ht j
  constructor
  · intro h
    have h1 : (N : ℤ) ∣ ((iota N c t j).val : ℤ) := by exact_mod_cast h
    have h2 : t j % N = 0 := by rw [← hm]; exact Int.emod_eq_zero_of_dvd h1
    exact dvd_corner hN htj (Int.dvd_of_emod_eq_zero h2)
  · intro h
    have h2 : (N : ℤ) ∣ t j := by
      rcases h with h | h
      · rw [h]; exact dvd_zero _
      · rw [h]
    have h3 : (((iota N c t j).val : ℤ) % N) = 0 := by
      rw [hm]; exact Int.emod_eq_zero_of_dvd h2
    have : (N : ℤ) ∣ ((iota N c t j).val : ℤ) := Int.dvd_of_emod_eq_zero h3
    exact_mod_cast this

/-- the part of `χ₀` along the coarse edges in direction `μ` -/
def chi0μ {n : Lat3.Tor} (N : ℕ) (X : Lat3.Link n → ℝ) (μ : Fin 3) (z : Lat3.Site n) : ℝ :=
  if (¬ N ∣ (z μ).val ∧ ∀ j, j ≠ μ → N ∣ (z j).val) then
    - ∑ k ∈ Finset.range ((z μ).val % N),
        X (Function.update z μ (z μ - (((z μ).val % N - k : ℕ) : ZMod (n μ))), μ)
  else 0

/-- the gauge `χ₀`, one global formula -/
def chi0 {n : Lat3.Tor} (N : ℕ) (X : Lat3.Link n → ℝ) (z : Lat3.Site n) : ℝ := ∑ μ, chi0μ N X μ z

theorem chi0_eq {n : Lat3.Tor} (N : ℕ) (X : Lat3.Link n → ℝ) {z : Lat3.Site n} {μ : Fin 3}
    (h : ¬ N ∣ (z μ).val ∧ ∀ j, j ≠ μ → N ∣ (z j).val) : chi0 N X z = chi0μ N X μ z := by
  unfold chi0
  rw [Finset.sum_eq_single μ]
  · intro ν _ hν
    unfold chi0μ
    rw [if_neg]
    intro h'
    exact h'.1 (h.2 ν hν)
  · intro hh; exact absurd (Finset.mem_univ μ) hh

theorem chi0_zero {n : Lat3.Tor} (N : ℕ) (X : Lat3.Link n → ℝ) {z : Lat3.Site n}
    (h : ∀ μ, ¬ (¬ N ∣ (z μ).val ∧ ∀ j, j ≠ μ → N ∣ (z j).val)) : chi0 N X z = 0 := by
  unfold chi0
  refine Finset.sum_eq_zero (fun μ _ => ?_)
  unfold chi0μ
  rw [if_neg (h μ)]

theorem val_mod_N {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : Lat3.CSite N n) {t : Site} (j : Fin 3) (h1 : 0 ≤ t j) (h2 : t j < N) :
    (iota N c t j).val % N = (t j).toNat := by
  have : NeZero (n j) := ⟨by intro h0; have := hge j; rw [h0] at this; simp at this⟩
  have hm : (((iota N c t j).val : ℤ) % N) = t j % N := val_mod_iota (hd j) (c j).val (t j)
  rw [Int.emod_eq_of_lt h1 h2] at hm
  have : (((iota N c t j).val % N : ℕ) : ℤ) = ((t j).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg h1, Int.natCast_mod]; exact_mod_cast hm
  exact_mod_cast this

theorem chi0_cond {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (X : Lat3.Link n → ℝ) (c : Lat3.CSite N n) {t : Site} (ht : t ∈ Vf N) {μ : Fin 3}
    (h1 : 1 ≤ t μ) (h2 : t μ < N) (hoth : ∀ j, j ≠ μ → t j = 0 ∨ t j = N) :
    chi0 N X (iota N c t) =
      - ∑ k ∈ Finset.range (t μ).toNat, X (iota N c (Function.update t μ (k : ℤ)), μ) := by
  have hC : ¬ N ∣ ((iota N c t) μ).val ∧ ∀ j, j ≠ μ → N ∣ ((iota N c t) j).val := by
    refine ⟨?_, fun j hj => (ndvd_iota hN hd hge c ht j).mpr (hoth j hj)⟩
    rw [ndvd_iota hN hd hge c ht μ]; omega
  rw [chi0_eq N X hC]
  unfold chi0μ
  rw [if_pos hC, val_mod_N hN hd hge c μ (by omega) h2]
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k < (t μ).toNat := Finset.mem_range.mp hk
  congr 2
  funext j
  by_cases hj : j = μ
  · subst hj
    have hr : ((t j).toNat : ℤ) = t j := Int.toNat_of_nonneg (by omega)
    simp only [iota, Function.update_self]
    have e1 : ((((t j).toNat - k : ℕ) : ZMod (n j))) = (((t j).toNat : ZMod (n j)) - (k : ZMod (n j))) := by
      rw [Nat.cast_sub hk'.le]
    rw [e1]
    have e2 : (((t j).toNat : ZMod (n j))) = ((t j : ℤ) : ZMod (n j)) := by
      rw [← hr]; simp
    rw [e2]
    push_cast
    ring
  · simp only [iota, Function.update_of_ne hj]

theorem chi0_corner {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (X : Lat3.Link n → ℝ) (c : Lat3.CSite N n) {t : Site} (ht : t ∈ Vf N)
    (h : ¬ ∃ μ, 1 ≤ t μ ∧ t μ < N ∧ ∀ j, j ≠ μ → t j = 0 ∨ t j = N) :
    chi0 N X (iota N c t) = 0 := by
  apply chi0_zero
  intro μ hC
  apply h
  refine ⟨μ, ?_⟩
  have hnd := (ndvd_iota hN hd hge c ht μ).not.mp hC.1
  have htμ := mem_Vf.mp ht μ
  refine ⟨by omega, by omega, fun j hj => (ndvd_iota hN hd hge c ht j).mp (hC.2 j hj)⟩

theorem chi0_edge_F {n : Lat3.Tor} {N : ℕ} (hN : 2 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (X : Lat3.Link n → ℝ) (c : Lat3.CSite N n) {μ : Fin 3} {s : Site} (hs : s ∈ Vf N)
    (hoth : ∀ j, j ≠ μ → s j = 0 ∨ s j = N)
    (hZ : ∑ k ∈ Finset.range N, X (iota N c (Function.update s μ (k : ℤ)), μ) = 0)
    {r : ℕ} (hr : r ≤ N) :
    chi0 N X (iota N c (Function.update s μ (r : ℤ))) =
      - ∑ k ∈ Finset.range r, X (iota N c (Function.update s μ (k : ℤ)), μ) := by
  have hN1 : 1 ≤ N := by omega
  have hmem : Function.update s μ (r : ℤ) ∈ Vf N :=
    update_mem_vf hs μ ⟨by positivity, by exact_mod_cast hr⟩
  have hothu : ∀ j, j ≠ μ → (Function.update s μ (r : ℤ)) j = 0 ∨ (Function.update s μ (r : ℤ)) j = N := by
    intro j hj; rw [Function.update_of_ne hj]; exact hoth j hj
  by_cases h0 : r = 0
  · subst h0
    simp only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty, neg_zero]
    apply chi0_corner hN1 hd hge X c hmem
    rintro ⟨ν, h1, h2, h3⟩
    by_cases hν : ν = μ
    · subst hν; simp at h1
    · have := hothu ν hν; omega
  by_cases hrN : r = N
  · subst hrN
    rw [hZ, neg_zero]
    apply chi0_corner hN1 hd hge X c hmem
    rintro ⟨ν, h1, h2, h3⟩
    by_cases hν : ν = μ
    · subst hν; simp at h2
    · have := hothu ν hν; omega
  · have hr1 : 1 ≤ (r : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have hr2 : (r : ℤ) < N := by exact_mod_cast lt_of_le_of_ne hr hrN
    rw [chi0_cond hN1 hd hge X c hmem (μ := μ) (by simpa using hr1) (by simpa using hr2) hothu]
    simp only [Function.update_self, Int.toNat_natCast, Function.update_idem]

theorem D3_edges {n : Lat3.Tor} {N : ℕ} (hN : 2 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (X : Lat3.Link n → ℝ) (c : Lat3.CSite N n)
    (hZ : ∀ μ s, s ∈ Vf N → (∀ j, j ≠ μ → s j = 0 ∨ s j = N) →
      ∑ k ∈ Finset.range N, X (iota N c (Function.update s μ (k : ℤ)), μ) = 0)
    {μ : Fin 3} {s : Site} (hs : OnEL N μ s) :
    Xc N c (addGradT X (chi0 N X)) μ s = 0 := by
  have hsV := hs.vf
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s μ = k := ⟨(s μ).toNat, (Int.toNat_of_nonneg hs.1).symm⟩
  have hkN : k < N := by have := hs.2.1; rw [hk] at this; exact_mod_cast this
  have hsu : Function.update s μ (k : ℤ) = s := by rw [← hk]; exact Function.update_eq_self _ _
  have hZs := hZ μ s hsV hs.2.2
  have F1 := chi0_edge_F hN hd hge X c hsV hs.2.2 hZs (r := k) hkN.le
  have F2 := chi0_edge_F hN hd hge X c hsV hs.2.2 hZs (r := k + 1) hkN
  have hsucc : Function.update s μ ((k + 1 : ℕ) : ℤ) = s + e μ := by
    rw [← hsu, update_add_e_self, Function.update_idem]; push_cast; rfl
  rw [hsu] at F1
  rw [hsucc] at F2
  rw [Finset.sum_range_succ, hsu] at F2
  have hw : s ∈ Vf N ∧ s μ < N := ⟨hsV, hs.2.1⟩
  simp only [Xc, if_pos hw, addGradT]
  rw [← iota_add_e, F1, F2]
  ring

theorem chi0_cell_zero {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (X : Lat3.Link n → ℝ) (c : Lat3.CSite N n) (hX : ∀ μ s, Xc N c X μ s = 0)
    {t : Site} (ht : t ∈ Vf N) : chi0 N X (iota N c t) = 0 := by
  by_cases h : ∃ μ, 1 ≤ t μ ∧ t μ < N ∧ ∀ j, j ≠ μ → t j = 0 ∨ t j = N
  · obtain ⟨μ, h1, h2, h3⟩ := h
    rw [chi0_cond hN hd hge X c ht h1 h2 h3]
    rw [Finset.sum_eq_zero, neg_zero]
    intro k hk
    have hk' : k < (t μ).toNat := Finset.mem_range.mp hk
    have hkN : (k : ℤ) < N := by omega
    have hv : Function.update t μ (k : ℤ) ∈ Vf N :=
      update_mem_vf ht μ ⟨by positivity, hkN.le⟩
    have := hX μ (Function.update t μ (k : ℤ))
    simp only [Xc, if_pos (show Function.update t μ (k : ℤ) ∈ Vf N ∧ (Function.update t μ (k : ℤ)) μ < N from
      ⟨hv, by simpa using hkN⟩)] at this
    simpa using this
  · exact chi0_corner hN hd hge X c ht h

end
end Cube
end UVLean
