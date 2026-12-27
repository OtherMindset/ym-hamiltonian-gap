/- Reply 18, Lemma 6.5a: the decay estimate without cut-off.  No `sorry`. -/
import LongTable.Decay4

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

/-- admissible link field: zero coarse sums on the cells of `Y`, zero on the links of the closed cells of `Y \ S` -/
def Adm {n : Lat3.Tor} (N : ℕ) (Y S : Finset (CS n N)) (B : Lat3.Link n → ℝ) : Prop :=
  (∀ c ∈ Y, ∀ μ s, s ∈ Vf N → (∀ j, j ≠ μ → s j = 0 ∨ s j = N) →
      ∑ k ∈ Finset.range N, B (iota N c (Function.update s μ (k : ℤ)), μ) = 0) ∧
  (∀ c ∈ Y, c ∉ S → ∀ l, Lat3.linkInClosedCell N c l → B l = 0)

theorem adm_weighted {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Y S : Finset (CS n N)) (X : Lat3.Link n → ℝ) (χ : Lat3.Site n → ℝ) (w : Lat3.Site n → ℝ)
    (hX : Adm N Y S X)
    (h1 : ∀ c ∈ Y, ∀ μ s, OnEL N μ s → Xc N c (addGradT X χ) μ s = 0)
    (h3 : ∀ c ∈ Y, (∀ μ s, Xc N c X μ s = 0) → ∀ t ∈ Vf N, χ (iota N c t) = 0) :
    Adm N Y S (fun l => w l.1 ^ 2 * addGradT X χ l) := by
  constructor
  · intro c hc μ s hs hsj
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    have hel : OnEL N μ (Function.update s μ (k : ℤ)) := by
      refine ⟨by simp, by simp; exact_mod_cast hk', ?_⟩
      intro i hi
      rw [Function.update_of_ne hi]
      exact hsj i hi
    have := h1 c hc μ _ hel
    unfold Xc at this
    rw [if_pos ⟨hel.vf, by simpa using hel.2.1⟩] at this
    simp only [this, mul_zero]
  · intro c hc hcS l hl
    have hl' := (mem_linksOf c l).mpr hl
    unfold linksOf at hl'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl'
    have hp' := Finset.mem_filter.mp hp
    have hpv := (Finset.mem_product.mp hp'.1).1
    have hlt := hp'.2
    have hz : ∀ μ s, Xc N c X μ s = 0 := by
      intro μ s
      unfold Xc
      split_ifs with h
      · exact hX.2 c hc hcS _ ((mem_linksOf c _).mp (by
          unfold linksOf
          exact Finset.mem_image.mpr ⟨(s, μ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, Finset.mem_univ _⟩, h.2⟩, rfl⟩))
      · rfl
    have hχ := h3 c hc hz
    have hvp : p.1 + e p.2 ∈ Vf N := by
      rw [mem_Vf] at hpv ⊢
      intro i
      by_cases hi : i = p.2
      · subst hi; have h1 := hpv p.2; have h2 : e p.2 p.2 = 1 := by simp [e]
        simp only [Pi.add_apply, h2]; omega
      · have := hpv i; simp [e, hi]; exact this
    have hx : X (iota N c p.1, p.2) = 0 := by
      have := hz p.2 p.1
      unfold Xc at this
      rwa [if_pos ⟨hpv, hlt⟩] at this
    show w (iota N c p.1, p.2).1 ^ 2 * addGradT X χ (iota N c p.1, p.2) = 0
    unfold addGradT
    simp only
    rw [hx, ← iota_add_e, hχ _ hvp, hχ _ hpv]
    simp

theorem log_ge_one {N : ℕ} (hN : 2 ≤ N) : 1 ≤ Real.log (2 * N) := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have := Real.exp_one_lt_d9
  have h3 : Real.exp 1 < 2 * N := by linarith
  exact ((Real.lt_log_iff_exp_lt (by linarith)).mpr h3).le

/-- Lemma 6.5a.  `C₀` is absolute (chosen before everything else). -/
theorem decay65a : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n : Lat3.Tor) [∀ i, NeZero (n i)] (N : ℕ), 2 ≤ N →
    (∀ j, N ∣ n j) → (∀ j, 4 ≤ n j / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N → ∀ κ : ℝ, 1 ≤ κ →
    ∀ (Y S : Finset (CS n N)) (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ),
    (∀ u v, m u v = m v u) → (∀ u v, R < dst u.1 v.1 → m u v = 0) →
    (∀ F, κ⁻¹ * dotP (plaqsY N Y) F F ≤ dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F)) →
    (∀ F, dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F) ≤ κ * dotP (plaqsY N Y) F F) →
    ∀ (X : Lat3.Link n → ℝ), Adm N Y S X → ∀ J : Lat3.Site n × Fin 3 → ℝ,
    (∀ B, Adm N Y S B → dotP (plaqsY N Y) (dT B) (mulP (plaqsY N Y) m (dT X)) =
        dotP (plaqsY N Y) (dT B) (mulP (plaqsY N Y) m J)) →
    ∀ W : ℝ, C0 * κ ^ 2 * Real.log (2 * N) ≤ W → ∀ w : Lat3.Site n → ℝ, WeightOK N W w →
    ∑ u ∈ plaqsY N Y, w u.1 ^ 2 * dT X u ^ 2 ≤ 64 * κ ^ 4 * ∑ u ∈ plaqsY N Y, w u.1 ^ 2 * J u ^ 2 := by
  obtain ⟨Cg, hCg0, hCg⟩ := gluing_final
  refine ⟨648 + 64 * 221184 * Cg, by positivity, ?_⟩
  intro n _ N hN2 hd hge R hR hRN κ hκ Y S m hsym hrange hlow hup X hX J hE W hW w hw
  set P := plaqsY N Y with hP
  set L := Real.log (2 * N) with hL
  have hL1 : 1 ≤ L := log_ge_one hN2
  have hN1 : 1 ≤ N := by omega
  have hκ0 : 0 < κ := by linarith
  have hκ2 : 1 ≤ κ ^ 2 := by nlinarith
  set C0 : ℝ := 648 + 64 * 221184 * Cg with hC0
  have hC01 : 1 ≤ C0 := by rw [hC0]; nlinarith
  have hW648 : 648 * κ ^ 2 ≤ W := by
    have : 648 * κ ^ 2 ≤ C0 * κ ^ 2 * L := by
      have h1 : 648 ≤ C0 := by rw [hC0]; nlinarith
      nlinarith [mul_le_mul h1 hL1 (by norm_num) (by linarith)]
    linarith
  have hW4 : 4 ≤ W := by nlinarith
  have hW0 : 0 < W := by linarith
  obtain ⟨χ, h0, h1, h2, h3⟩ := hCg N n hN2 hd hge Y X hX.1
  set Xt := addGradT X χ with hXt
  have hdT : ∀ u, dT Xt u = dT X u := fun u => dT_grad X χ u
  have hBadm := adm_weighted hN1 hd hge Y S X χ w hX h1 h3
  have hent : ∀ u ∈ P, ∀ v ∈ P, |m u v| ≤ κ := fun u hu v hv =>
    entry_bound P m κ hκ hsym hlow hup hu hv
  obtain ⟨hrow, hcol⟩ := schur_hyp hN1 R hR hRN W κ hκ hW648 hw P m hsym hrange hent
  have hε : 162 * κ / W ≤ 1 / (4 * κ) := by
    rw [div_le_div_iff₀ hW0 (by positivity)]; nlinarith
  have hrs := r_sum hw hN1 hd hge hW4 Y X Xt Cg L hCg0.le (by linarith) h2 hdT
  set r : Lat3.Site n × Fin 3 → ℝ := fun u => dT (fun l => w l.1 ^ 2 * Xt l) u - w u.1 ^ 2 * dT Xt u with hr
  have hEE : dotP P (fun u => w u.1 ^ 2 * dT X u + r u) (mulP P m (dT X)) =
      dotP P (fun u => w u.1 ^ 2 * dT X u + r u) (mulP P m J) := by
    have hfun : (fun u => w u.1 ^ 2 * dT X u + r u) = dT (fun l => w l.1 ^ 2 * Xt l) := by
      funext u; simp only [hr, hdT]; ring
    rw [hfun]
    exact hE _ hBadm
  have hsq : ∀ f : Lat3.Site n × Fin 3 → ℝ, nrmP P f ^ 2 = dotP P f f := fun f =>
    Real.sq_sqrt (dotP_self_nonneg P f)
  have ha2 : nrmP P (fun u => w u.1 * dT X u) ^ 2 = ∑ u ∈ P, w u.1 ^ 2 * dT X u ^ 2 := by
    rw [hsq]; unfold dotP; exact Finset.sum_congr rfl (fun u _ => by ring)
  have hj2 : nrmP P (fun u => w u.1 * J u) ^ 2 = ∑ u ∈ P, w u.1 ^ 2 * J u ^ 2 := by
    rw [hsq]; unfold dotP; exact Finset.sum_congr rfl (fun u _ => by ring)
  have hb2 : nrmP P (fun u => r u / w u.1) ^ 2 =
      ∑ u ∈ P, (r u / w u.1) ^ 2 := by
    rw [hsq]; unfold dotP; exact Finset.sum_congr rfl (fun u _ => by ring)
  have hrbound : nrmP P (fun u => r u / w u.1) ≤ nrmP P (fun u => w u.1 * dT X u) / (8 * κ ^ 2) := by
    set a := nrmP P (fun u => w u.1 * dT X u) with ha
    set b := nrmP P (fun u => r u / w u.1) with hb
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hb2' : b ^ 2 ≤ 221184 * Cg * L / W ^ 2 * a ^ 2 := by
      rw [hb2, ha2]; exact hrs
    have hWW : 64 * 221184 * Cg * L * κ ^ 4 ≤ W ^ 2 := by
      have h1' : C0 * κ ^ 2 * L ≤ W := hW
      have h2' : (C0 * κ ^ 2 * L) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by positivity) h1' 2
      have h3' : 64 * 221184 * Cg ≤ C0 := by rw [hC0]; linarith
      have h4 : (C0 * κ ^ 2 * L) ^ 2 = C0 ^ 2 * κ ^ 4 * L ^ 2 := by ring
      have h5 : 64 * 221184 * Cg * L * κ ^ 4 ≤ C0 ^ 2 * κ ^ 4 * L ^ 2 := by
        have : 64 * 221184 * Cg * L ≤ C0 ^ 2 * L ^ 2 := by
          have hc : C0 ≤ C0 ^ 2 := by nlinarith
          have hl : L ≤ L ^ 2 := by nlinarith
          nlinarith [mul_le_mul h3' hl (by linarith) (by linarith)]
        nlinarith [pow_pos hκ0 4]
      linarith
    have hfrac : 221184 * Cg * L / W ^ 2 ≤ 1 / (64 * κ ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hb3 : b ^ 2 ≤ (a / (8 * κ ^ 2)) ^ 2 := by
      calc b ^ 2 ≤ 221184 * Cg * L / W ^ 2 * a ^ 2 := hb2'
        _ ≤ 1 / (64 * κ ^ 4) * a ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg a)
        _ = (a / (8 * κ ^ 2)) ^ 2 := by field_simp; ring
    have hd0 : 0 ≤ a / (8 * κ ^ 2) := div_nonneg ha0 (by positivity)
    by_contra hcon
    push Not at hcon
    nlinarith
  have hfin := alg65 P m κ (162 * κ / W) hκ (by positivity) hε hsym hlow hup (fun u => w u.1)
    (fun u _ => hw.1 u.1) (fun u hu => hrow u hu) (fun v hv => hcol v hv) (dT X) J r hEE hrbound
  have hnn : 0 ≤ nrmP P (fun u => w u.1 * dT X u) := Real.sqrt_nonneg _
  have := pow_le_pow_left₀ hnn hfin 2
  rw [ha2, mul_pow, hj2] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end
end Cube
end UVLean
