/- Reply 17, D4 (part 6): the gluing theorem on the torus.  No `sorry`. -/
import LongTable.Glue7

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section
attribute [local instance] Classical.propDecidable

theorem addGradT_add {n : Lat3.Tor} (X : Lat3.Link n → ℝ) (a b : Lat3.Site n → ℝ) :
    addGradT X (fun z => a z + b z) = addGradT (addGradT X a) b := by
  funext l; simp only [addGradT]; ring

theorem chiBox_chi0_zero {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (X : Lat3.Link n → ℝ) (c : CS n N) (hX : ∀ μ s, Xc N c X μ s = 0) :
    chiBox N c (chi0 N X) = fun _ => 0 := by
  funext s
  unfold chiBox
  by_cases hs : s ∈ Vf N
  · rw [if_pos hs]; exact chi0_cell_zero hN hd hge X c hX hs
  · rw [if_neg hs]

theorem Xc_zero_of {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (X : Lat3.Link n → ℝ) (c : CS n N) (hX : ∀ μ s, Xc N c X μ s = 0) :
    Xc N c (addGradT X (chi0 N X)) = fun _ _ => 0 := by
  rw [Xc_addGradT, chiBox_chi0_zero hN hd hge X c hX]
  funext μ s
  simp [addG, hX, Dw]

theorem Ener_Xc_chi0 {n : Lat3.Tor} {N : ℕ} (X : Lat3.Link n → ℝ) (c : CS n N) (χ : Lat3.Site n → ℝ) :
    Ener N (Xc N c (addGradT X χ)) = Ener N (Xc N c X) := by
  rw [Xc_addGradT]; exact Ener_addG _

theorem Xc_glue {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Y : Finset (CS n N)) (pr : CS n N → ℕ) (hpr : Set.InjOn pr (Y : Set (CS n N)))
    (χc : CS n N → Site → ℝ) (hS : ∀ c ∈ Y, ∀ s, OnS N s → χc c s = 0)
    (hsupp : ∀ c ∈ Y, ∀ s, s ∉ Vf N → χc c s = 0)
    (X : Lat3.Link n → ℝ) {c : CS n N} (hc : c ∈ Y) :
    Xc N c (addGradT X (fun z => chi0 N X z + chi1 N Y pr χc z)) =
      fun μ s => Xf N (addGradT X (chi0 N X)) χc c μ s + Dw N μ (BB N (dltc N Y pr χc c)) s := by
  rw [addGradT_add, Xc_addGradT]
  have hbox : chiBox N c (chi1 N Y pr χc) = fun s => χc c s + BB N (dltc N Y pr χc c) s := by
    funext s
    unfold chiBox
    by_cases hs : s ∈ Vf N
    · rw [if_pos hs, chi1_spec hN hd hge Y pr hpr χc hS hc hs]; rfl
    · rw [if_neg hs, hsupp c hc s hs]
      have : BB N (dltc N Y pr χc c) s = 0 := by unfold BB; rw [if_neg hs]
      rw [this]; ring
  rw [hbox]
  funext μ s
  simp only [addG, Xf]
  rw [Dw_add]
  ring

theorem gluing {n : Lat3.Tor} {N : ℕ} (hN : 2 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Y : Finset (CS n N)) (X : Lat3.Link n → ℝ)
    (hZ : ∀ c ∈ Y, ∀ μ s, s ∈ Vf N → (∀ j, j ≠ μ → s j = 0 ∨ s j = N) →
      ∑ k ∈ Finset.range N, X (iota N c (Function.update s μ (k : ℤ)), μ) = 0) :
    ∃ χ : Lat3.Site n → ℝ,
      (∀ c ∈ Y, ∀ t ∈ Vf N, (∀ j, t j = 0 ∨ t j = N) → χ (iota N c t) = 0) ∧
      (∀ c ∈ Y, ∀ μ s, OnEL N μ s → Xc N c (addGradT X χ) μ s = 0) ∧
      (∀ c ∈ Y, ∑ μ, nsq (Xc N c (addGradT X χ) μ) ≤
        115600000 * Real.log (2 * N) * (N : ℝ) ^ 2 * Ssum Y X c) ∧
      (∀ c ∈ Y, (∀ μ s, Xc N c X μ s = 0) → ∀ t ∈ Vf N, χ (iota N c t) = 0) := by
  have hN1 : 1 ≤ N := by omega
  set X0 : Lat3.Link n → ℝ := addGradT X (chi0 N X) with hX0
  have hW : ∀ c ∈ Y, SupL N (Xc N c X0) ∧ ∀ μ s, OnEL N μ s → Xc N c X0 μ s = 0 := fun c hc =>
    ⟨Xc_supL N c X0, fun μ s hs => D3_edges hN hd hge X c (hZ c hc) hs⟩
  have hex : ∀ c : CS n N, ∃ χ : Site → ℝ, c ∈ Y →
      (((Xc N c X0 = fun _ _ => 0) → χ = fun _ => 0) ∧ GoodChi N (Xc N c X0) χ) := by
    intro c
    by_cases hc : c ∈ Y
    · obtain ⟨χ, h⟩ := exists_chi hN (hW c hc).1 (hW c hc).2
      exact ⟨χ, fun _ => h⟩
    · exact ⟨fun _ => 0, fun h => absurd h hc⟩
  choose χc hχc using hex
  obtain ⟨pr, hpr, hprZ⟩ := exists_pr Y (fun c => ∀ μ s, Xc N c X μ s = 0)
  have hS : ∀ c ∈ Y, ∀ s, OnS N s → χc c s = 0 := fun c hc s hs => (hχc c hc).2.2.1 s hs
  have hsupp : ∀ c ∈ Y, ∀ s, s ∉ Vf N → χc c s = 0 := fun c hc s hs => by
    by_contra h; exact hs ((hχc c hc).2.1 s h)
  have hglue := fun c (hc : c ∈ Y) => Xc_glue hN1 hd hge Y pr hpr χc hS hsupp X hc
  refine ⟨fun z => chi0 N X z + chi1 N Y pr χc z, ?_, ?_, ?_, ?_⟩
  · -- (i) corners
    intro c hc t ht hcor
    have hc0 : chi0 N X (iota N c t) = 0 := by
      apply chi0_corner hN1 hd hge X c ht
      rintro ⟨μ, h1, h2, -⟩
      rcases hcor μ with h | h <;> omega
    have hOn : OnS N t := ⟨ht, 0, hcor _, hcor _⟩
    show chi0 N X (iota N c t) + chi1 N Y pr χc (iota N c t) = 0
    rw [hc0, chi1_spec hN1 hd hge Y pr hpr χc hS hc ht, Gc_onS hN1 Y pr χc hS hc hOn]; ring
  · -- (i) edges
    intro c hc μ s hs
    rw [hglue c hc]
    have h1 : Xf N X0 χc c μ s = 0 := (hχc c hc).2.2.2.2.2.1 μ s hs
    have hB : ∀ x, OnS N x → BB N (dltc N Y pr χc c) x = 0 := by
      intro x hx
      obtain ⟨hx1, ν, h1, -⟩ := id hx
      rw [BB_bdry hN1 (fun t ht => dltc_onS Y pr χc c ht) hx1 h1]
      exact dltc_onS Y pr χc c hx
    have h2 : Dw N μ (BB N (dltc N Y pr χc c)) s = 0 := by
      simp only [Dw]
      rw [if_pos ⟨hs.1, hs.2.1⟩, hB _ hs.onS', hB _ hs.onS]; ring
    show Xf N X0 χc c μ s + Dw N μ (BB N (dltc N Y pr χc c)) s = 0
    rw [h1, h2]; ring
  · -- (ii)
    intro c hc
    have hGood : ∀ c' ∈ Y, SupL N (Xf N X0 χc c') ∧
        ∑ μ, nsq (Xf N X0 χc c' μ) ≤ 200000 * Real.log (2 * N) * (N : ℝ) ^ 2 * Ener N (Xc N c' X0) ∧
        ∀ α σ, faceF N (Xf N X0 χc c') α σ ≤ 100000 * Real.log (2 * N) * N * Ener N (Xc N c' X0) := by
      intro c' hc'
      obtain ⟨-, -, -, h3, -, -, h6, h7⟩ := hχc c' hc'
      exact ⟨h3, h6, h7⟩
    have hcn := cell_norm hN hd hge Y pr χc hS X0 hGood hc
    have hSs : Ssum Y X0 c = Ssum Y X c := by
      unfold Ssum
      exact Finset.sum_congr rfl (fun c' _ => Ener_Xc_chi0 X c' (chi0 N X))
    rw [hSs] at hcn
    rw [hglue c hc]
    exact hcn
  · -- (iii)
    intro c hc hX t ht
    have hX0z : Xc N c X0 = fun _ _ => 0 := Xc_zero_of hN1 hd hge X c hX
    have hc0 := chi0_cell_zero hN1 hd hge X c hX ht
    have hχ0 : χc c = fun _ => 0 := ((hχc c hc).1 hX0z)
    show chi0 N X (iota N c t) + chi1 N Y pr χc (iota N c t) = 0
    rw [hc0, chi1_spec hN1 hd hge Y pr hpr χc hS hc ht]
    have hnb : ∀ c' ∈ Y, pr c' < pr c → χc c' = fun _ => 0 := by
      intro c' hc' hlt
      have hZc' : ∀ μ s, Xc N c' X μ s = 0 := by
        by_contra hneg
        have := hprZ c hc c' hc' hX hneg
        omega
      exact (hχc c' hc').1 (Xc_zero_of hN1 hd hge X c' hZc')
    have hd0 : dltc N Y pr χc c = fun _ => 0 := by
      funext s
      unfold dltc
      refine Finset.sum_eq_zero (fun i _ => ?_)
      unfold dlt
      split_ifs with h1 h2 h3 h4 h5 h6
      all_goals first
        | rfl
        | (rw [hnb _ ‹nbP c i ∈ Y ∧ pr (nbP c i) < pr c›.1 ‹nbP c i ∈ Y ∧ pr (nbP c i) < pr c›.2, hχ0]; simp)
        | (rw [hnb _ ‹nbM c i ∈ Y ∧ pr (nbM c i) < pr c›.1 ‹nbM c i ∈ Y ∧ pr (nbM c i) < pr c›.2, hχ0]; simp)
    have hB0 : BB N (fun _ => (0 : ℝ)) t = 0 := by
      unfold BB; split_ifs <;> simp [Aop]
    unfold Gc
    rw [hd0, hχ0]
    simp only
    rw [hB0]; ring

/-- The final form of the gluing (reply 17, D4): the constant is chosen before `N`, `n`, `Y`, `X`. -/
theorem gluing_final : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (n : Lat3.Tor), 2 ≤ N → (∀ j, N ∣ n j) → (∀ j, 4 ≤ n j / N) →
    ∀ (Y : Finset (CS n N)) (X : Lat3.Link n → ℝ),
    (∀ c ∈ Y, ∀ μ s, s ∈ Vf N → (∀ j, j ≠ μ → s j = 0 ∨ s j = N) →
      ∑ k ∈ Finset.range N, X (iota N c (Function.update s μ (k : ℤ)), μ) = 0) →
    ∃ χ : Lat3.Site n → ℝ,
      (∀ c ∈ Y, ∀ t ∈ Vf N, (∀ j, t j = 0 ∨ t j = N) → χ (iota N c t) = 0) ∧
      (∀ c ∈ Y, ∀ μ s, OnEL N μ s → Xc N c (addGradT X χ) μ s = 0) ∧
      (∀ c ∈ Y, ∑ μ, nsq (Xc N c (addGradT X χ) μ) ≤
        C * Real.log (2 * N) * (N : ℝ) ^ 2 * Ssum Y X c) ∧
      (∀ c ∈ Y, (∀ μ s, Xc N c X μ s = 0) → ∀ t ∈ Vf N, χ (iota N c t) = 0) :=
  ⟨115600000, by norm_num, fun N n hN hd hge Y X hZ => gluing hN hd hge Y X hZ⟩

end
end Cube
end UVLean
