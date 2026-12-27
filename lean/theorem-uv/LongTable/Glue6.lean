/- Reply 17, D4 (part 4): the norm bound on one cell, `(ii)`.  No `sorry`. -/
import LongTable.Glue5

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section
attribute [local instance] Classical.propDecidable

theorem cell_norm {n : Lat3.Tor} {N : ℕ} (hN : 2 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Y : Finset (CS n N)) (pr : CS n N → ℕ) (χc : CS n N → Site → ℝ)
    (hS : ∀ c ∈ Y, ∀ s, OnS N s → χc c s = 0) (X' : Lat3.Link n → ℝ)
    (hGood : ∀ c' ∈ Y, SupL N (Xf N X' χc c') ∧
      ∑ μ, nsq (Xf N X' χc c' μ) ≤ 200000 * Real.log (2 * N) * (N : ℝ) ^ 2 * Ener N (Xc N c' X') ∧
      ∀ α σ, faceF N (Xf N X' χc c') α σ ≤ 100000 * Real.log (2 * N) * N * Ener N (Xc N c' X'))
    {c : CS n N} (hc : c ∈ Y) :
    ∑ μ, nsq (fun s => Xf N X' χc c μ s + Dw N μ (BB N (dltc N Y pr χc c)) s) ≤
      115600000 * Real.log (2 * N) * (N : ℝ) ^ 2 * Ssum Y X' c := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  set L := Real.log (2 * N) with hLdef
  set S := Ssum Y X' c with hSdef
  have hS0 : 0 ≤ S := Ssum_nonneg Y X' c
  obtain ⟨hsup, hn, hf⟩ := hGood c hc
  have hEc : Ener N (Xc N c X') ≤ S := Ener_le_Ssum X' hc (touch_refl c)
  -- (1) splitting
  have h1 : ∑ μ, nsq (fun s => Xf N X' χc c μ s + Dw N μ (BB N (dltc N Y pr χc c)) s) ≤
      2 * ∑ μ, nsq (Xf N X' χc c μ) + 2 * ∑ μ, nsq (Dw N μ (BB N (dltc N Y pr χc c))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun μ _ => nsq_add_le' (N := N) (fun s hs => (hsup μ s hs).1) (fun s hs => ?_))
    by_contra hcc
    exact hs (Dw_BB_out μ _ hcc)
  -- (2) the energy of the extension
  have h3 : ∑ μ, nsq (Dw N μ (BB N (dltc N Y pr χc c))) ≤
      24 * N * ∑ i : Fin 3, ∑ σ : Bool, faceV N (fun γ => Dw N γ (dltc N Y pr χc c)) i σ :=
    D1b hN (fun s hs => dltc_onS Y pr χc c hs)
  -- (3) the faces
  have h4 : ∀ α : Fin 3, ∀ σ : Bool, faceV N (fun γ => Dw N γ (dltc N Y pr χc c)) α σ ≤
      400000 * L * N * S := by
    intro α σ
    have hK : 0 ≤ 400000 * L * N * S := by positivity
    cases σ
    · have := faceV_dlt_bot hN1 hd hge Y pr χc hS X' hc α
      refine this.trans ?_
      split_ifs with hfl
      · obtain ⟨hsup', _, hf'⟩ := hGood _ hfl.1
        rw [faceV_eq_faceF hsup', faceV_eq_faceF hsup]
        have e1 := hf' α true
        have e2 := hf α false
        have e3 := Ener_le_Ssum X' hfl.1 (touch_nbM c α)
        have hLN : 0 ≤ L * N := by positivity
        nlinarith
      · exact hK
    · have := faceV_dlt_top hN1 hd hge Y pr χc hS X' hc α
      refine this.trans ?_
      split_ifs with hfl
      · obtain ⟨hsup', _, hf'⟩ := hGood _ hfl.1
        rw [faceV_eq_faceF hsup', faceV_eq_faceF hsup]
        have e1 := hf' α false
        have e2 := hf α true
        have e3 := Ener_le_Ssum X' hfl.1 (touch_nbP c α)
        have hLN : 0 ≤ L * N := by positivity
        nlinarith
      · exact hK
  have h5 : ∑ i : Fin 3, ∑ σ : Bool, faceV N (fun γ => Dw N γ (dltc N Y pr χc c)) i σ ≤
      6 * (400000 * L * N * S) := by
    calc _ ≤ ∑ i : Fin 3, ∑ σ : Bool, 400000 * L * N * S :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun σ _ => h4 i σ))
      _ = _ := by simp; ring
  have hNN : 0 ≤ (N : ℝ) := by positivity
  calc _ ≤ 2 * ∑ μ, nsq (Xf N X' χc c μ) + 2 * ∑ μ, nsq (Dw N μ (BB N (dltc N Y pr χc c))) := h1
    _ ≤ 2 * (200000 * L * (N : ℝ) ^ 2 * Ener N (Xc N c X')) +
        2 * (24 * N * (6 * (400000 * L * N * S))) := by
        have := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 24 * N)
        nlinarith
    _ ≤ _ := by
        have : 0 ≤ L * (N : ℝ) ^ 2 := by positivity
        nlinarith

end
end Cube
end UVLean
