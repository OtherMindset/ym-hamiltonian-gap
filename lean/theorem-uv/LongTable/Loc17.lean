/- Lemma 6.8 (ii).  No `sorry`. -/
import LongTable.Loc16

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Lemma 6.8 (ii): with `M = 3r+3` the signed sum over boxes `y + Π[sⱼ, M)` of the quadratic forms of the
box minimisers differs from the quadratic form of the minimiser on `Y` by at most
`C κ⁷ log(2N) W³ M³ e^{−r/(2W)} ‖dA'‖²_Y`. -/
theorem lemma68ii : ∃ C0 C : ℝ, 0 < C0 ∧ 0 < C ∧ ∀ (n : Lat3.Tor) [∀ i, NeZero (n i)] (N : ℕ)
    [∀ j, NeZero (n j / N)], 2 ≤ N →
    (∀ j, N ∣ n j) → (∀ j, 4 ≤ n j / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N → ∀ κ : ℝ, 1 ≤ κ →
    ∀ (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ),
    (∀ u v, m u v = m v u) → (∀ u v, R < dst u.1 v.1 → m u v = 0) →
    (∀ F, κ⁻¹ * dotP Finset.univ F F ≤ dotP Finset.univ F (mulP Finset.univ m F)) →
    (∀ F, dotP Finset.univ F (mulP Finset.univ m F) ≤ κ * dotP Finset.univ F F) →
    ∀ (A' : CS n N × Fin 3 → ℝ) (Y : Finset (CS n N)) (r M : ℕ), 8 ≤ r → M = 3 * r + 3 →
    (∀ j, 2 * M ≤ n j / N) →
    ∀ (Abf : Finset (CS n N) → Lat3.Link n → ℝ),
    (∀ Z ⊆ Y, Feas N Z (fun e => Real.sqrt N * A' e) (Abf Z)) →
    (∀ Z ⊆ Y, ∀ A, Feas N Z (fun e => Real.sqrt N * A' e) A → qf N Z m (Abf Z) ≤ qf N Z m A) →
    ∀ W : ℝ, C0 * κ ^ 2 * Real.log (2 * N) ≤ W →
    |qloc N Y M m Abf - qf N Y m (Abf Y)| ≤
      C * κ ^ 7 * Real.log (2 * N) * W ^ 3 * (M : ℝ) ^ 3 * Real.exp (-(r : ℝ) / (2 * W)) * nrmY Y A' := by
  obtain ⟨C0, C, hC0, hC, H⟩ := lemma68i
  refine ⟨max C0 2, 9 * 343 * C, lt_of_lt_of_le hC0 (le_max_left _ _), by positivity, ?_⟩
  intro n _ N _ hN2 hd hge R hR hRN κ hκ m hsym hrange hlowG hupG A' Y r M hr hMr hM Abf hfeas hmin W hW
  have hL1 : 1 ≤ Real.log (2 * N) := log_ge_one hN2
  set L := Real.log (2 * N) with hL
  have hκ0 : 0 < κ := by linarith
  have hκ2 : 1 ≤ κ ^ 2 := by nlinarith
  have hK : 1 ≤ κ ^ 2 * L := by nlinarith
  have hW0 : C0 * κ ^ 2 * L ≤ W := le_trans (by
    have : C0 ≤ max C0 2 := le_max_left _ _
    have : 0 ≤ κ ^ 2 * L := by linarith
    nlinarith) hW
  have hW2 : 2 ≤ W := by
    have h1 : 2 ≤ max C0 2 := le_max_right _ _
    nlinarith
  have hWpos : 0 < W := by linarith
  have hM3 : 3 * r + 3 = M := hMr.symm
  have hMM : ∀ j, M ≤ n j / N := fun j => by have := hM j; omega
  have hr1 : 1 ≤ M := by omega
  set ε : CS n N → ℝ := fun c => C * κ ^ 7 * L * Real.exp (-(r : ℝ) / (2 * W)) *
    ∑ p ∈ CPY Y, Real.exp (-(cdc p.1 c : ℝ) / W) * dC A' p ^ 2 with hε
  have hε0 : ∀ c, 0 ≤ ε c := by
    intro c; rw [hε]; dsimp only
    have : 0 ≤ ∑ p ∈ CPY Y, Real.exp (-(cdc p.1 c : ℝ) / W) * dC A' p ^ 2 :=
      Finset.sum_nonneg (fun p _ => by positivity)
    positivity
  -- comparison of two box minimisers
  have cmp : ∀ c ∈ Y, ∀ Y₁ ⊆ Y, ∀ Y₂ ⊆ Y, c ∈ Y₁ → c ∈ Y₂ → (∀ c', cdc c c' ≤ r → (c' ∈ Y₁ ↔ c' ∈ Y₂)) →
      |ecell N Y₁ m (Abf Y₁) c - ecell N Y₂ m (Abf Y₂) c| ≤ ε c := by
    intro c hc Y₁ h₁ Y₂ h₂ hc₁ hc₂ hag
    have h := H n N hN2 hd hge R hR hRN κ hκ m hsym hrange hlowG hupG A' Y₁ Y₂ c hc₁ hc₂ r (by omega) hag
      (Abf Y₁) (Abf Y₂) (hfeas Y₁ h₁) (hmin Y₁ h₁) (hfeas Y₂ h₂) (hmin Y₂ h₂) W hW0
    refine h.trans ?_
    rw [hε]; dsimp only
    have hsub : CPY (Y₁ ∪ Y₂) ⊆ CPY Y := CPY_mono (Finset.union_subset h₁ h₂)
    have : ∑ p ∈ CPY (Y₁ ∪ Y₂), Real.exp (-(cdc p.1 c : ℝ) / W) * dC A' p ^ 2 ≤
        ∑ p ∈ CPY Y, Real.exp (-(cdc p.1 c : ℝ) / W) * dC A' p ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    have hpos : 0 ≤ C * κ ^ 7 * L * Real.exp (-(r : ℝ) / (2 * W)) := by positivity
    exact mul_le_mul_of_nonneg_left this hpos
  have hs : ∀ p : CS n N × Fin 3, ∑ c ∈ Y, Real.exp (-(cdc p.1 c : ℝ) / W) ≤ (7 * W) ^ 3 := by
    intro p
    calc ∑ c ∈ Y, Real.exp (-(cdc p.1 c : ℝ) / W) ≤ ∑ c : CS n N, Real.exp (-(cdc p.1 c : ℝ) / W) :=
          Finset.sum_le_univ_sum_of_nonneg (fun c => (Real.exp_pos _).le)
      _ = ∑ c : CS n N, Real.exp (-(cdc c p.1 : ℝ) / W) := by
          refine Finset.sum_congr rfl (fun c _ => ?_); rw [cdc_symm]
      _ ≤ (7 * W) ^ 3 := lat_sum p.1 W hW2
  have hsumε : ∑ c ∈ Y, ε c ≤ C * κ ^ 7 * L * Real.exp (-(r : ℝ) / (2 * W)) * ((7 * W) ^ 3 * nrmY Y A') := by
    rw [hε]; dsimp only
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.sum_comm]
    unfold nrmY
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun p _ => ?_)
    rw [← Finset.sum_mul]
    have := hs p
    have h2 : 0 ≤ dC A' p ^ 2 := by positivity
    calc (∑ c ∈ Y, Real.exp (-(cdc p.1 c : ℝ) / W)) * dC A' p ^ 2 ≤ (7 * W) ^ 3 * dC A' p ^ 2 :=
          mul_le_mul_of_nonneg_right this h2
      _ = _ := rfl
  -- per cell
  have percell : ∀ c ∈ Y, |inc3g M M M (fun a₁ b₁ a₂ b₂ a₃ b₃ =>
      ecell N (Y ∩ Bx c (min a₁ (M - 1)) (min b₁ (M - 1)) (min a₂ (M - 1)) (min b₂ (M - 1)) (min a₃ (M - 1)) (min b₃ (M - 1))) m
        (Abf (Y ∩ Bx c (min a₁ (M - 1)) (min b₁ (M - 1)) (min a₂ (M - 1)) (min b₂ (M - 1)) (min a₃ (M - 1)) (min b₃ (M - 1)))) c)
      - ecell N Y m (Abf Y) c| ≤ (8 * M ^ 3 + 1) * ε c := by
    intro c hc
    set G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a₁ b₁ a₂ b₂ a₃ b₃ =>
      ecell N (Y ∩ Bx c (min a₁ (M - 1)) (min b₁ (M - 1)) (min a₂ (M - 1)) (min b₂ (M - 1)) (min a₃ (M - 1)) (min b₃ (M - 1))) m
        (Abf (Y ∩ Bx c (min a₁ (M - 1)) (min b₁ (M - 1)) (min a₂ (M - 1)) (min b₂ (M - 1)) (min a₃ (M - 1)) (min b₃ (M - 1)))) c with hG
    have hGl : ∀ a₁ b₁ a₂ b₂ a₃ b₃, |G a₁ b₁ a₂ b₂ a₃ b₃ -
        G (min a₁ r) (min b₁ r) (min a₂ r) (min b₂ r) (min a₃ r) (min b₃ r)| ≤ ε c := by
      intro a₁ b₁ a₂ b₂ a₃ b₃
      have e : ∀ a : ℕ, min (min a r) (M - 1) = min (min a (M - 1)) r := fun a => by omega
      simp only [hG, e]
      apply cmp c hc _ Finset.inter_subset_left _ Finset.inter_subset_left
        (Finset.mem_inter.mpr ⟨hc, self_mem_Bx _ _ _ _ _ _ _⟩) (Finset.mem_inter.mpr ⟨hc, self_mem_Bx _ _ _ _ _ _ _⟩)
      intro c' hc'
      rw [Finset.mem_inter, Finset.mem_inter,
        agree_Bx hM c (a₁ := min a₁ (M - 1)) (b₁ := min b₁ (M - 1)) (a₂ := min a₂ (M - 1)) (b₂ := min b₂ (M - 1))
          (a₃ := min a₃ (M - 1)) (b₃ := min b₃ (M - 1)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c' hc']
    have h1 := inc3g_eq_approx (r := r) (M₁ := M) (M₂ := M) (M₃ := M) (by omega) (by omega) (by omega) (G := G) (e := ε c) hGl
    have h2 : |G r r r r r r - ecell N Y m (Abf Y) c| ≤ ε c := by
      have e : min r (M - 1) = r := by omega
      simp only [hG, e]
      apply cmp c hc _ Finset.inter_subset_left Y (le_refl _)
        (Finset.mem_inter.mpr ⟨hc, self_mem_Bx _ _ _ _ _ _ _⟩) hc
      intro c' hc'
      rw [Finset.mem_inter]
      exact ⟨fun h => h.1, fun h => ⟨h, near_mem_Bx hc'⟩⟩
    have h3 : |inc3g M M M G - ecell N Y m (Abf Y) c| ≤ 8 * M * M * M * ε c + ε c := by
      calc |inc3g M M M G - ecell N Y m (Abf Y) c| = |(inc3g M M M G - G r r r r r r) + (G r r r r r r - ecell N Y m (Abf Y) c)| := by ring_nf
        _ ≤ |inc3g M M M G - G r r r r r r| + |G r r r r r r - ecell N Y m (Abf Y) c| := abs_add_le _ _
        _ ≤ _ := add_le_add h1 h2
    calc _ ≤ 8 * M * M * M * ε c + ε c := h3
      _ = (8 * M ^ 3 + 1) * ε c := by ring
  have hqf : qf N Y m (Abf Y) = ∑ c ∈ Y, ecell N Y m (Abf Y) c := (sum_ecell m Y (Abf Y)).symm
  rw [qloc_eq Y M m Abf hMM, hqf, ← Finset.sum_sub_distrib]
  calc |∑ c ∈ Y, (inc3g M M M (fun a₁ b₁ a₂ b₂ a₃ b₃ =>
      ecell N (Y ∩ Bx c (min a₁ (M - 1)) (min b₁ (M - 1)) (min a₂ (M - 1)) (min b₂ (M - 1)) (min a₃ (M - 1)) (min b₃ (M - 1))) m
        (Abf (Y ∩ Bx c (min a₁ (M - 1)) (min b₁ (M - 1)) (min a₂ (M - 1)) (min b₂ (M - 1)) (min a₃ (M - 1)) (min b₃ (M - 1)))) c)
      - ecell N Y m (Abf Y) c)|
      ≤ ∑ c ∈ Y, |inc3g M M M (fun a₁ b₁ a₂ b₂ a₃ b₃ =>
      ecell N (Y ∩ Bx c (min a₁ (M - 1)) (min b₁ (M - 1)) (min a₂ (M - 1)) (min b₂ (M - 1)) (min a₃ (M - 1)) (min b₃ (M - 1))) m
        (Abf (Y ∩ Bx c (min a₁ (M - 1)) (min b₁ (M - 1)) (min a₂ (M - 1)) (min b₂ (M - 1)) (min a₃ (M - 1)) (min b₃ (M - 1)))) c)
      - ecell N Y m (Abf Y) c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ Y, (8 * (M : ℝ) ^ 3 + 1) * ε c := Finset.sum_le_sum percell
    _ = (8 * (M : ℝ) ^ 3 + 1) * ∑ c ∈ Y, ε c := by rw [Finset.mul_sum]
    _ ≤ (9 * (M : ℝ) ^ 3) * (C * κ ^ 7 * L * Real.exp (-(r : ℝ) / (2 * W)) * ((7 * W) ^ 3 * nrmY Y A')) := by
        have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hr1
        have hM31 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ hM1
        have hnn : 0 ≤ ∑ c ∈ Y, ε c := Finset.sum_nonneg (fun c _ => hε0 c)
        calc (8 * (M : ℝ) ^ 3 + 1) * ∑ c ∈ Y, ε c ≤ (9 * (M : ℝ) ^ 3) * ∑ c ∈ Y, ε c :=
              mul_le_mul_of_nonneg_right (by linarith) hnn
          _ ≤ _ := mul_le_mul_of_nonneg_left hsumε (by positivity)
    _ = _ := by ring

end
end Cube
end UVLean
