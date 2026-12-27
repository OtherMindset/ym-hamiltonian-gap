/- Lemma 6.8: operator norm of the kernel, the local bilinear form `ecell`.  No `sorry`. -/
import LongTable.Loc3

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

/-- `‖m G‖ ≤ κ ‖G‖` for a symmetric kernel with `0 ≤ ⟨F,mF⟩ ≤ κ‖F‖²` -/
theorem opnorm {ι : Type*} [DecidableEq ι] (P : Finset ι) (m : ι → ι → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hsym : ∀ u v, m u v = m v u) (hpsd : ∀ F, 0 ≤ dotP P F (mulP P m F))
    (hup : ∀ F, dotP P F (mulP P m F) ≤ κ * dotP P F F) (G : ι → ℝ) :
    nrmP P (mulP P m G) ≤ κ * nrmP P G := by
  have h := q_cs P m κ hκ hsym hpsd hup (mulP P m G) G
  have e : dotP P (mulP P m G) (mulP P m G) = nrmP P (mulP P m G) ^ 2 := (nrmP_sq P _).symm
  have h2 : dotP P (mulP P m G) (mulP P m G) = dotP P (mulP P m G) (mulP P m G) := rfl
  have h3 : |dotP P (mulP P m G) (mulP P m G)| = nrmP P (mulP P m G) ^ 2 := by
    rw [abs_of_nonneg (dotP_self_nonneg P _), e]
  rw [h3] at h
  have hn := nrmP_nonneg P (mulP P m G)
  have hg := nrmP_nonneg P G
  by_cases h0 : nrmP P (mulP P m G) = 0
  · rw [h0]; positivity
  · have hp : 0 < nrmP P (mulP P m G) := lt_of_le_of_ne hn (Ne.symm h0)
    nlinarith

def mult {n : Lat3.Tor} (N : ℕ) (Y : Finset (CS n N)) (u : Lat3.Site n × Fin 3) : ℕ :=
  (Y.filter (fun c => u ∈ plaqsOf N c)).card

/-- the local energy of the cell `c` of `Y` -/
def ecell {n : Lat3.Tor} (N : ℕ) (Y : Finset (CS n N)) (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ)
    (Ab : Lat3.Link n → ℝ) (c : CS n N) : ℝ :=
  ∑ u ∈ plaqsOf N c, (1 / (mult N Y u : ℝ)) * dT Ab u * mulP (plaqsY N Y) m (dT Ab) u

/-- the bilinear form of the cell `c` on the cells `Y₁` -/
def BF {n : Lat3.Tor} (N : ℕ) (Y₁ : Finset (CS n N)) (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ)
    (c : CS n N) (F G : Lat3.Site n × Fin 3 → ℝ) : ℝ :=
  ∑ u ∈ plaqsOf N c, (1 / (mult N Y₁ u : ℝ)) * F u * mulP (plaqsY N Y₁) m G u

theorem plaqs_common {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    {c₁ c₂ : CS n N} {u : Lat3.Site n × Fin 3} (h1 : u ∈ plaqsOf N c₁) (h2 : u ∈ plaqsOf N c₂) : cdc c₁ c₂ ≤ 1 :=
  common_link hN hd hge (link_of_plaq c₁ h1).1 (link_of_plaq c₂ h2).1

/-- `ecell` only sees the cells within distance 1 of `c` -/
theorem ecell_eq {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) {R : ℕ}
    (hRN : R < N) (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ)
    (hrange : ∀ u v, R < dst u.1 v.1 → m u v = 0) (Y : Finset (CS n N)) (c : CS n N) (Ab : Lat3.Link n → ℝ) :
    ecell N Y m Ab c = BF N (Y.filter (fun c₁ => cdc c₁ c ≤ 1)) m c (dT Ab) (dT Ab) := by
  set Y₁ := Y.filter (fun c₁ => cdc c₁ c ≤ 1) with hY₁
  unfold ecell BF
  refine Finset.sum_congr rfl (fun u hu => ?_)
  have hmult : mult N Y u = mult N Y₁ u := by
    unfold mult
    congr 1
    ext c₂
    simp only [Finset.mem_filter, hY₁]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by have := plaqs_common hN hd hge hu h2; rw [cdc_symm]; exact this⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  rw [hmult]
  congr 1
  unfold mulP
  refine (Finset.sum_subset ?_ ?_).symm
  · intro v hv
    obtain ⟨c₂, hc₂, hv₂⟩ := mem_plaqsY.mp hv
    exact mem_plaqsY.mpr ⟨c₂, (Finset.mem_filter.mp hc₂).1, hv₂⟩
  · intro v hv hv1
    obtain ⟨c₂, hc₂, hv₂⟩ := mem_plaqsY.mp hv
    have : m u v = 0 := by
      by_contra hne
      have := m_cells hN hd hge hRN m hrange hu hv₂ hne
      exact hv1 (mem_plaqsY.mpr ⟨c₂, Finset.mem_filter.mpr ⟨hc₂, by rw [cdc_symm]; exact this⟩, hv₂⟩)
    rw [this]; ring

/-- Cauchy–Schwarz for the local form -/
theorem BF_bound {n : Lat3.Tor} {N : ℕ} (Y₁ : Finset (CS n N)) (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ)
    (κ : ℝ) (hκ : 0 ≤ κ) (hsym : ∀ u v, m u v = m v u)
    (hpsd : ∀ F, 0 ≤ dotP (plaqsY N Y₁) F (mulP (plaqsY N Y₁) m F))
    (hup : ∀ F, dotP (plaqsY N Y₁) F (mulP (plaqsY N Y₁) m F) ≤ κ * dotP (plaqsY N Y₁) F F)
    (c : CS n N) (hc : c ∈ Y₁) (F G : Lat3.Site n × Fin 3 → ℝ) :
    |BF N Y₁ m c F G| ≤ κ * nrmP (plaqsY N Y₁) F * nrmP (plaqsY N Y₁) G := by
  set P := plaqsY N Y₁ with hP
  have hsub : plaqsOf N c ⊆ P := fun u hu => mem_plaqsY.mpr ⟨c, hc, hu⟩
  have hn1 : ∀ u ∈ plaqsOf N c, (1 : ℝ) ≤ mult N Y₁ u := by
    intro u hu
    have : 0 < mult N Y₁ u := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hu⟩⟩
    exact_mod_cast this
  have h1 : |BF N Y₁ m c F G| ≤ ∑ u ∈ plaqsOf N c, |F u| * |mulP P m G u| := by
    unfold BF
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun u hu => ?_))
    rw [abs_mul, abs_mul]
    have hn := hn1 u hu
    have : |1 / (mult N Y₁ u : ℝ)| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one (by linarith)]; exact hn
    calc |1 / (mult N Y₁ u : ℝ)| * |F u| * |mulP P m G u| ≤ 1 * |F u| * |mulP P m G u| := by
          gcongr
      _ = _ := by ring
  have h2 : ∑ u ∈ plaqsOf N c, |F u| * |mulP P m G u| ≤ ∑ u ∈ P, |F u| * |mulP P m G u| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h3 : ∑ u ∈ P, |F u| * |mulP P m G u| ≤ nrmP P F * nrmP P (mulP P m G) := by
    have := dotP_cs P (fun u => |F u|) (fun u => |mulP P m G u|)
    have e1 : nrmP P (fun u => |F u|) = nrmP P F := by
      unfold Decay.nrmP Decay.dotP; simp [abs_mul_abs_self]
    have e2 : nrmP P (fun u => |mulP P m G u|) = nrmP P (mulP P m G) := by
      unfold Decay.nrmP Decay.dotP; simp [abs_mul_abs_self]
    rw [e1, e2] at this
    refine le_trans ?_ this
    unfold dotP
    exact le_abs_self _
  have h4 := opnorm P m κ hκ hsym hpsd hup G
  calc |BF N Y₁ m c F G| ≤ nrmP P F * nrmP P (mulP P m G) := h1.trans (h2.trans h3)
    _ ≤ nrmP P F * (κ * nrmP P G) := mul_le_mul_of_nonneg_left h4 (nrmP_nonneg P F)
    _ = κ * nrmP P F * nrmP P G := by ring

end
end Cube
end UVLean
