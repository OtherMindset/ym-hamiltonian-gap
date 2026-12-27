/- Lemma 6.8: touching cells, plaquette links, locality of the kernel, restriction of the bounds.  No `sorry`. -/
import LongTable.Loc1

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem touch_of_iota {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hge : ∀ j, 4 ≤ n j / N) (hd : ∀ j, N ∣ n j)
    {c c' : CS n N} {s s' : Site} (hs : s ∈ Vf N) (hs' : s' ∈ Vf N) (h : iota N c s = iota N c' s') :
    Touch c c' := by
  intro j
  have : NeZero (n j / N) := ⟨by have := hge j; omega⟩
  rcases coord_cases' (n := n j) (N := N) (M := n j / N) (Nat.mul_div_cancel' (hd j)).symm hN
      (c j) (c' j) (s j) (s' j) (mem_Vf.mp hs j) (mem_Vf.mp hs' j) (congrFun h j) with h1 | h1 | h1
  · exact Or.inl h1.1.symm
  · exact Or.inr (Or.inl h1.1)
  · exact Or.inr (Or.inr h1.1)

theorem plaq_links_mem {n : Lat3.Tor} {N : ℕ} (c : CS n N) {u : Lat3.Site n × Fin 3} (hu : u ∈ plaqsOf N c)
    (l : Lat3.Link n)
    (hl : l = (u.1, (Lat3.planeDirs u.2).1) ∨ l = (Lat3.shift (Lat3.planeDirs u.2).1 u.1, (Lat3.planeDirs u.2).2) ∨
      l = (Lat3.shift (Lat3.planeDirs u.2).2 u.1, (Lat3.planeDirs u.2).1) ∨ l = (u.1, (Lat3.planeDirs u.2).2)) :
    l ∈ linksOf N c := by
  rw [mem_linksOf]
  have h1 := (Lat3.region_subcomplex N {c}).2 u.1 u.2 ⟨c, Finset.mem_singleton_self _, (mem_plaqsOf c u).mp hu⟩ l hl
  obtain ⟨c', hc', h2⟩ := h1
  rw [Finset.mem_singleton] at hc'
  rwa [hc'] at h2

theorem link_of_plaq {n : Lat3.Tor} {N : ℕ} (c : CS n N) {u : Lat3.Site n × Fin 3} (hu : u ∈ plaqsOf N c) :
    (u.1, (Lat3.planeDirs u.2).1) ∈ linksOf N c ∧
    (Lat3.shift (Lat3.planeDirs u.2).1 u.1, (Lat3.planeDirs u.2).2) ∈ linksOf N c ∧
    (Lat3.shift (Lat3.planeDirs u.2).2 u.1, (Lat3.planeDirs u.2).1) ∈ linksOf N c ∧
    (u.1, (Lat3.planeDirs u.2).2) ∈ linksOf N c :=
  ⟨plaq_links_mem c hu _ (Or.inl rfl), plaq_links_mem c hu _ (Or.inr (Or.inl rfl)),
   plaq_links_mem c hu _ (Or.inr (Or.inr (Or.inl rfl))), plaq_links_mem c hu _ (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem R_lt_N {N R : ℕ} (hN : 2 ≤ N) (hR : 1 ≤ R) (hRN : R ^ 4 ≤ N) : R < N := by
  rcases Nat.lt_or_ge R 2 with h | h
  · omega
  · have : R < R ^ 4 := by
      calc R = R ^ 1 := (pow_one R).symm
        _ < R ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
    omega

/-- the kernel couples plaquettes of cells at cell distance at most 1 only -/
theorem m_cells {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) {R : ℕ} (hRN : R < N)
    (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ) (hrange : ∀ u v, R < dst u.1 v.1 → m u v = 0)
    {c₁ c₂ : CS n N} {u v : Lat3.Site n × Fin 3} (hu : u ∈ plaqsOf N c₁) (hv : v ∈ plaqsOf N c₂)
    (hm : m u v ≠ 0) : cdc c₁ c₂ ≤ 1 := by
  by_contra hcon
  apply hm
  apply hrange
  obtain ⟨s, -, -, hs, -, -, hu1, -, -⟩ := plaq_sites c₁ hu
  obtain ⟨t, -, -, ht, -, -, hv1, -, -⟩ := plaq_sites c₂ hv
  have := dst_ge_cells hN hd hge c₁ c₂ hs ht
  rw [hu1, hv1]
  have h2 : 2 ≤ cdc c₁ c₂ := by omega
  have : N * 2 ≤ N * cdc c₁ c₂ := Nat.mul_le_mul_left N h2
  omega

theorem restrict_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Finset ι) (m : ι → ι → ℝ) (κ : ℝ)
    (hlow : ∀ F, κ⁻¹ * dotP Finset.univ F F ≤ dotP Finset.univ F (mulP Finset.univ m F))
    (hup : ∀ F, dotP Finset.univ F (mulP Finset.univ m F) ≤ κ * dotP Finset.univ F F) :
    (∀ F, κ⁻¹ * dotP P F F ≤ dotP P F (mulP P m F)) ∧ (∀ F, dotP P F (mulP P m F) ≤ κ * dotP P F F) := by
  have key : ∀ F : ι → ℝ, ∃ F' : ι → ℝ, dotP P F F = dotP Finset.univ F' F' ∧
      dotP P F (mulP P m F) = dotP Finset.univ F' (mulP Finset.univ m F') := by
    intro F
    refine ⟨fun u => if u ∈ P then F u else 0, ?_, ?_⟩
    · unfold dotP
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ P)]
      have e1 : (Finset.univ.filter (fun u => u ∈ P)) = P := by ext; simp
      rw [e1]
      have : ∑ u ∈ Finset.univ.filter (fun u => u ∉ P), (if u ∈ P then F u else 0) * (if u ∈ P then F u else 0) = 0 :=
        Finset.sum_eq_zero (fun u hu => by have := (Finset.mem_filter.mp hu).2; simp [this])
      rw [this, add_zero]
      exact Finset.sum_congr rfl (fun u hu => by simp [hu])
    · unfold dotP mulP
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ P)]
      have e1 : (Finset.univ.filter (fun u => u ∈ P)) = P := by ext; simp
      rw [e1]
      have : ∑ u ∈ Finset.univ.filter (fun u => u ∉ P),
          (if u ∈ P then F u else 0) * ∑ v, m u v * (if v ∈ P then F v else 0) = 0 :=
        Finset.sum_eq_zero (fun u hu => by have := (Finset.mem_filter.mp hu).2; simp [this])
      rw [this, add_zero]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      simp only [hu, if_true]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ P)]
      rw [e1]
      have : ∑ v ∈ Finset.univ.filter (fun v => v ∉ P), m u v * (if v ∈ P then F v else 0) = 0 :=
        Finset.sum_eq_zero (fun v hv => by have := (Finset.mem_filter.mp hv).2; simp [this])
      rw [this, add_zero]
      exact Finset.sum_congr rfl (fun v hv => by simp [hv])
  constructor
  · intro F
    obtain ⟨F', h1, h2⟩ := key F
    rw [h1, h2]; exact hlow F'
  · intro F
    obtain ⟨F', h1, h2⟩ := key F
    rw [h1, h2]; exact hup F'

end
end Cube
end UVLean
