/- Lemma 6.8, step 3: the Euler-Lagrange equation on the truncated region.  No `sorry`. -/
import LongTable.Loc2

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem mem_linksY {n : Lat3.Tor} {N : ℕ} {Y : Finset (CS n N)} {l : Lat3.Link n} :
    l ∈ linksY N Y ↔ ∃ c ∈ Y, l ∈ linksOf N c := by
  unfold linksY; simp [Finset.mem_biUnion]

theorem mem_plaqsY {n : Lat3.Tor} {N : ℕ} {Y : Finset (CS n N)} {u : Lat3.Site n × Fin 3} :
    u ∈ plaqsY N Y ↔ ∃ c ∈ Y, u ∈ plaqsOf N c := by
  unfold plaqsY; simp [Finset.mem_biUnion]

theorem common_link {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    {c₁ c₂ : CS n N} {l : Lat3.Link n} (h1 : l ∈ linksOf N c₁) (h2 : l ∈ linksOf N c₂) : cdc c₁ c₂ ≤ 1 := by
  unfold linksOf at h1 h2
  obtain ⟨⟨s, μ⟩, hp, e1⟩ := Finset.mem_image.mp h1
  obtain ⟨⟨s', μ'⟩, hp', e2⟩ := Finset.mem_image.mp h2
  have hs := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hs' := (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).1
  have : iota N c₁ s = iota N c₂ s' := by
    have := (Prod.ext_iff.mp (e1.trans e2.symm)).1
    exact this
  exact touch_cdc hge (touch_of_iota hN hge hd hs hs' this)

theorem box_link_mem {n : Lat3.Tor} {N : ℕ} (c : CS n N) {s : Site} (hs : s ∈ Vf N) (μ : Fin 3) (h : s μ < N) :
    (iota N c s, μ) ∈ linksOf N c := by
  unfold linksOf
  exact Finset.mem_image.mpr ⟨(s, μ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩, h⟩, rfl⟩

theorem dT_ne_zero {n : Lat3.Tor} (B : Lat3.Link n → ℝ) (u : Lat3.Site n × Fin 3) (h : dT B u ≠ 0) :
    B (u.1, (Lat3.planeDirs u.2).1) ≠ 0 ∨ B (Lat3.shift (Lat3.planeDirs u.2).1 u.1, (Lat3.planeDirs u.2).2) ≠ 0 ∨
    B (Lat3.shift (Lat3.planeDirs u.2).2 u.1, (Lat3.planeDirs u.2).1) ≠ 0 ∨ B (u.1, (Lat3.planeDirs u.2).2) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  unfold dT
  rw [hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2]; ring

/-- the Euler–Lagrange equation of the minimiser of `Y` holds on `Y₀`, for fields vanishing on the cells of `Z` -/
theorem E_local {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) {R : ℕ}
    (hRN : R < N) (Y : Finset (CS n N)) (a : CS n N × Fin 3 → ℝ)
    (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ) (hsym : ∀ u v, m u v = m v u)
    (hrange : ∀ u v, R < dst u.1 v.1 → m u v = 0)
    (hlow : ∀ F, 0 ≤ dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F))
    (Ab : Lat3.Link n → ℝ) (hAb : Feas N Y a Ab)
    (hmin : ∀ A, Feas N Y a A → qf N Y m Ab ≤ qf N Y m A) (c : CS n N) (r : ℕ)
    (B : Lat3.Link n → ℝ)
    (hB : Adm N (Y.filter (fun c₁ => cdc c₁ c + 1 ≤ r))
      ((Y.filter (fun c₁ => cdc c₁ c + 1 ≤ r)).filter (fun c₁ => cdc c₁ c + 2 < r)) B) :
    dotP (plaqsY N (Y.filter (fun c₁ => cdc c₁ c + 1 ≤ r))) (dT B)
      (mulP (plaqsY N (Y.filter (fun c₁ => cdc c₁ c + 1 ≤ r))) m (dT Ab)) = 0 := by
  set Y₀ := Y.filter (fun c₁ => cdc c₁ c + 1 ≤ r) with hY₀
  set P := plaqsY N Y with hP
  set P0 := plaqsY N Y₀ with hP0
  have hY₀Y : ∀ c₁ ∈ Y₀, c₁ ∈ Y := fun c₁ h => (Finset.mem_filter.mp h).1
  have hY₀r : ∀ c₁ ∈ Y₀, cdc c₁ c + 1 ≤ r := fun c₁ h => (Finset.mem_filter.mp h).2
  have hP0P : P0 ⊆ P := by
    intro u hu
    obtain ⟨c₁, h1, h2⟩ := mem_plaqsY.mp hu
    exact mem_plaqsY.mpr ⟨c₁, hY₀Y c₁ h1, h2⟩
  -- B vanishes on the links of cells of Z
  have hvan : ∀ c₂ ∈ Y₀, ∀ l ∈ linksOf N c₂, B l ≠ 0 → cdc c₂ c + 3 ≤ r := by
    intro c₂ hc₂ l hl hBl
    by_contra hcon
    have hnS : c₂ ∉ Y₀.filter (fun c₁ => cdc c₁ c + 2 < r) := by
      intro h; have := (Finset.mem_filter.mp h).2; omega
    exact hBl (hB.2 c₂ hc₂ hnS l ((mem_linksOf c₂ l).mp hl))
  set B' : Lat3.Link n → ℝ := fun l => if l ∈ linksY N Y₀ then B l else 0 with hB'
  -- support of B'
  have c1 : ∀ c₁ ∈ Y, ∀ l ∈ linksOf N c₁, B' l ≠ 0 →
      c₁ ∈ Y₀ ∧ ∃ c₂ ∈ Y₀, l ∈ linksOf N c₂ ∧ B l ≠ 0 ∧ cdc c₂ c + 3 ≤ r := by
    intro c₁ hc₁ l hl hne
    have hlY : l ∈ linksY N Y₀ := by
      by_contra h; apply hne; simp [hB', h]
    have hBl : B l ≠ 0 := by simpa [hB', hlY] using hne
    obtain ⟨c₂, hc₂, hl₂⟩ := mem_linksY.mp hlY
    have h3 := hvan c₂ hc₂ l hl₂ hBl
    have h4 := common_link hN hd hge hl hl₂
    have h5 := cdc_tri c₁ c₂ c
    refine ⟨Finset.mem_filter.mpr ⟨hc₁, by omega⟩, c₂, hc₂, hl₂, hBl, h3⟩
  have hBadm : Adm N Y Y B' := by
    refine ⟨fun c₁ hc₁ μ s hs hcor => ?_, fun c₁ hc₁ hn => absurd hc₁ hn⟩
    have hlk : ∀ k ∈ Finset.range N, (iota N c₁ (Function.update s μ (k : ℤ)), μ) ∈ linksOf N c₁ := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      refine box_link_mem c₁ ?_ μ (by simp; omega)
      rw [mem_Vf] at hs ⊢
      intro j
      by_cases hj : j = μ
      · subst hj; simp; omega
      · rw [Function.update_of_ne hj]; exact hs j
    by_cases h0 : c₁ ∈ Y₀
    · have : ∀ k ∈ Finset.range N, B' (iota N c₁ (Function.update s μ (k : ℤ)), μ) =
          B (iota N c₁ (Function.update s μ (k : ℤ)), μ) := by
        intro k hk
        have : (iota N c₁ (Function.update s μ (k : ℤ)), μ) ∈ linksY N Y₀ :=
          mem_linksY.mpr ⟨c₁, h0, hlk k hk⟩
        simp [hB', this]
      rw [Finset.sum_congr rfl this]
      exact hB.1 c₁ h0 μ s hs hcor
    · apply Finset.sum_eq_zero
      intro k hk
      by_contra hne
      exact h0 (c1 c₁ hc₁ _ (hlk k hk) hne).1
  have hst := min_stat Y a m hsym hlow Ab hAb hmin B' hBadm
  -- compare the two pairings
  have hdT : ∀ u ∈ P0, dT B' u = dT B u := by
    intro u hu
    obtain ⟨c₂, hc₂, hu₂⟩ := mem_plaqsY.mp hu
    obtain ⟨l1, l2, l3, l4⟩ := link_of_plaq c₂ hu₂
    have e : ∀ l ∈ linksOf N c₂, B' l = B l := fun l hl => by
      have : l ∈ linksY N Y₀ := mem_linksY.mpr ⟨c₂, hc₂, hl⟩
      simp [hB', this]
    unfold dT
    rw [e _ l1, e _ l2, e _ l3, e _ l4]
  have hdT0 : ∀ u ∈ P, u ∉ P0 → dT B' u = 0 := by
    intro u hu hu0
    by_contra hne
    obtain ⟨c₁, hc₁, hu₁⟩ := mem_plaqsY.mp hu
    obtain ⟨l1, l2, l3, l4⟩ := link_of_plaq c₁ hu₁
    have hex : ∃ l ∈ linksOf N c₁, B' l ≠ 0 := by
      rcases dT_ne_zero B' u hne with h | h | h | h
      · exact ⟨_, l1, h⟩
      · exact ⟨_, l2, h⟩
      · exact ⟨_, l3, h⟩
      · exact ⟨_, l4, h⟩
    obtain ⟨l, hl, hne'⟩ := hex
    exact hu0 (mem_plaqsY.mpr ⟨c₁, (c1 c₁ hc₁ l hl hne').1, hu₁⟩)
  have hm0 : ∀ u ∈ P0, dT B u ≠ 0 → ∀ v ∈ P, v ∉ P0 → m u v = 0 := by
    intro u hu hBu v hv hv0
    by_contra hmne
    obtain ⟨c₂, hc₂, hu₂⟩ := mem_plaqsY.mp hu
    obtain ⟨c₃, hc₃, hv₃⟩ := mem_plaqsY.mp hv
    obtain ⟨l1, l2, l3, l4⟩ := link_of_plaq c₂ hu₂
    have hex : ∃ l ∈ linksOf N c₂, B l ≠ 0 := by
      rcases dT_ne_zero B u hBu with h | h | h | h
      · exact ⟨_, l1, h⟩
      · exact ⟨_, l2, h⟩
      · exact ⟨_, l3, h⟩
      · exact ⟨_, l4, h⟩
    obtain ⟨l, hl, hBl⟩ := hex
    have h3 := hvan c₂ hc₂ l hl hBl
    have h4 := m_cells hN hd hge hRN m hrange hu₂ hv₃ hmne
    have h5 := cdc_tri c₃ c₂ c
    have h6 := cdc_symm c₂ c₃
    exact hv0 (mem_plaqsY.mpr ⟨c₃, Finset.mem_filter.mpr ⟨hc₃, by omega⟩, hv₃⟩)
  rw [← hst]
  unfold dotP mulP
  have hz : ∀ u ∈ P, u ∉ P0 → dT B' u * ∑ v ∈ P, m u v * dT Ab v = 0 := fun u hu hu0 => by
    rw [hdT0 u hu hu0]; ring
  refine Eq.trans ?_ (Finset.sum_subset hP0P hz)
  refine Finset.sum_congr rfl (fun u hu => ?_)
  rw [hdT u hu]
  by_cases hBu : dT B u = 0
  · rw [hBu]; ring
  · congr 1
    exact (Finset.sum_subset hP0P (fun v hv hv0 => by rw [hm0 u hu hBu v hv hv0]; ring))

end
end Cube
end UVLean
