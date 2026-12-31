/- Job Eb5: 5c, `|log 𝒜_e| ≤ C Λ³p₀²√τ` on the good event. -/
import LongTable.Eb5e

open Finset UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 UVLean.Chain MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G} {d : G → ℝ} {D0 : ℕ} {L : ℕ} [NeZero L]

open Step

/-- summation by parts for a sequence vanishing at both ends -/
theorem abel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y ξ : ℕ → E) (n : ℕ)
    (h0 : y 0 = 0) (h1 : y (n + 1) = 0) :
    ∑ i ∈ range (n + 1), ⟪y (i + 1) - y i, ξ i⟫
      = -∑ i ∈ Ioo 0 (n + 1), ⟪ξ i - ξ (i - 1), y i⟫ := by
  have hI : Ioo 0 (n + 1) = (Finset.range n).map (addRightEmbedding 1) := by
    ext i
    simp only [mem_Ioo, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply]
    constructor
    · intro h; exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [hI, sum_map]
  simp only [addRightEmbedding_apply, Nat.add_sub_cancel, inner_sub_left, inner_sub_right,
    sum_sub_distrib]
  have a : ∑ i ∈ range (n + 1), ⟪y (i + 1), ξ i⟫ = ∑ i ∈ range n, ⟪y (i + 1), ξ i⟫ := by
    rw [sum_range_succ, h1, inner_zero_left, add_zero]
  have b : ∑ i ∈ range (n + 1), ⟪y i, ξ i⟫ = ∑ i ∈ range n, ⟪y (i + 1), ξ (i + 1)⟫ := by
    rw [sum_range_succ', h0, inner_zero_left, add_zero]
  rw [a, b, neg_sub]
  congr 1 <;> exact sum_congr rfl fun i _ => real_inner_comm _ _

/-- one sub-step: the logarithm of the ratio of heat kernels -/
theorem step_ratio (hH : HeatFacts D d D0) (hC : ∃ C : ℝ, Chart Lg C)
    (hdist : ∀ g, Lg.dist1 g < 1 / 4 → d g = ‖Lg.Log g‖) (hde : ∀ y, d (Lg.expo y) ≤ ‖y‖)
    {C3 : ℝ} (hC3 : 0 ≤ C3)
    (h3 : ∀ α y : Lg.𝔤, ‖α‖ ≤ 1 / 100 → ‖y‖ ≤ 1 / 100 → ‖Dg Lg α y‖ ≤ C3 * ‖α‖ * ‖y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ Λ : ℝ) (g : G) (b : Lg.𝔤), 0 < δ → δ ≤ 1 / 4 → 1 ≤ Λ →
      Λ * Real.sqrt δ ≤ 1 / 100 → ‖b‖ ≤ Real.sqrt δ → ‖b‖ ≤ 1 / 100 →
      Lg.dist1 g < 1 / 4 → ‖Lg.Log g‖ ≤ Λ * Real.sqrt δ →
      |Real.log (D.p δ (Lg.expo b * g)) - Real.log (D.p δ g)
          + (2 * ⟪Lg.Log g, b⟫ + ‖b‖ ^ 2) / (2 * δ)| ≤ C * Λ ^ 2 * ‖b‖ := by
  obtain ⟨Cc, hc⟩ := hC
  obtain ⟨Cn, hCn, hn⟩ := hH.near
  refine ⟨Cn + C3 * (4 + 2 * C3), by positivity, ?_⟩
  intro δ Λ g b hδ hδ4 hΛ hΛδ hbδ hb1 hg hα
  set α := Lg.Log g with hαd
  set r := Λ * Real.sqrt δ with hr
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hr0 : 0 < r := mul_pos (lt_of_lt_of_le one_pos hΛ) hsδ
  have hbr : ‖b‖ ≤ r := hbδ.trans (le_mul_of_one_le_left hsδ.le hΛ)
  have hge : Lg.expo α = g := Lg.expo_Log g hg
  have dg : d g = ‖α‖ := hdist g hg
  have hdα : d g ≤ r := dg ▸ hα
  have dist_g : Lg.dist1 g ≤ 1 / 100 := by
    rw [← hge]; exact (hc.dist_expo α).trans (hα.trans hΛδ)
  have hg' : Lg.dist1 (Lg.expo b * g) < 1 / 4 := by
    have := (hc.dist_mul (Lg.expo b) g).trans (add_le_add ((hc.dist_expo b).trans hb1) dist_g)
    linarith
  have hlog : Lg.Log (Lg.expo b * g) = b + α + Dg Lg b α := by
    unfold Dg; rw [hge]; abel
  have dg' : d (Lg.expo b * g) = ‖b + α + Dg Lg b α‖ := by rw [hdist _ hg', hlog]
  have t1 : d (Lg.expo b * g) ≤ ‖b‖ + d g := (hH.d_mul _ _).trans (add_le_add (hde b) le_rfl)
  have t2 : d g ≤ ‖b‖ + d (Lg.expo b * g) := by
    have e : g = (Lg.expo b)⁻¹ * (Lg.expo b * g) := by rw [inv_mul_cancel_left]
    conv_lhs => rw [e]
    refine (hH.d_mul _ _).trans (add_le_add ?_ le_rfl)
    rw [hH.d_inv]; exact hde b
  have hab : |d (Lg.expo b * g) - d g| ≤ ‖b‖ := abs_le.2 ⟨by linarith, by linarith⟩
  have h1 := hn δ hδ hδ4 (Lg.expo b * g) g
    (by have : r ≤ 1 / 100 := hΛδ
        linarith [t1]) (by have : r ≤ 1 / 100 := hΛδ
                           linarith)
  have hD : ‖Dg Lg b α‖ ≤ C3 * ‖b‖ * ‖α‖ :=
    h3 b α hb1 (hα.trans hΛδ)
  have quad : |d (Lg.expo b * g) ^ 2 - d g ^ 2 - (2 * ⟪α, b⟫ + ‖b‖ ^ 2)|
      ≤ C3 * (4 + 2 * C3) * r ^ 2 * ‖b‖ := by
    rw [dg', dg]
    set E := Dg Lg b α with hE
    have e : ‖b + α + E‖ ^ 2 - ‖α‖ ^ 2 - (2 * ⟪α, b⟫ + ‖b‖ ^ 2)
        = 2 * ⟪b + α, E⟫ + ‖E‖ ^ 2 := by
      rw [norm_add_sq_real (b + α) E, norm_add_sq_real b α, real_inner_comm b α]; ring
    rw [e]
    have hE1 : ‖E‖ ≤ C3 * ‖b‖ * r :=
      hD.trans (mul_le_mul_of_nonneg_left hα (by positivity))
    have i1 : |⟪b + α, E⟫| ≤ (2 * r) * (C3 * ‖b‖ * r) := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ hE1 (norm_nonneg _) (by positivity))
      exact (norm_add_le _ _).trans (by linarith)
    have hr1 : r ≤ 1 := le_trans hΛδ (by norm_num)
    have i2 : ‖E‖ ^ 2 ≤ 2 * C3 ^ 2 * r ^ 2 * ‖b‖ := by
      have := pow_le_pow_left₀ (norm_nonneg _) hE1 2
      refine this.trans ?_
      have hb2 : ‖b‖ ^ 2 ≤ ‖b‖ := by
        nlinarith [norm_nonneg b]
      have : (C3 * ‖b‖ * r) ^ 2 = C3 ^ 2 * r ^ 2 * ‖b‖ ^ 2 := by ring
      rw [this]
      have h2 : C3 ^ 2 * r ^ 2 * ‖b‖ ^ 2 ≤ C3 ^ 2 * r ^ 2 * ‖b‖ :=
        mul_le_mul_of_nonneg_left hb2 (by positivity)
      have h3' : (0 : ℝ) ≤ C3 ^ 2 * r ^ 2 * ‖b‖ := by positivity
      linarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖E‖)]
    have : C3 * (4 + 2 * C3) * r ^ 2 * ‖b‖ = 2 * ((2 * r) * (C3 * ‖b‖ * r))
        + 2 * C3 ^ 2 * r ^ 2 * ‖b‖ := by ring
    rw [this]
    exact add_le_add (mul_le_mul_of_nonneg_left i1 (by norm_num)) i2
  have h2 : |Real.log (D.p δ (Lg.expo b * g)) - Real.log (D.p δ g)
      + (d (Lg.expo b * g) ^ 2 - d g ^ 2) / (2 * δ)| ≤ Cn * ‖b‖ :=
    h1.trans (mul_le_mul_of_nonneg_left hab hCn)
  have hr2 : r ^ 2 = Λ ^ 2 * δ := by rw [hr, mul_pow, Real.sq_sqrt hδ.le]
  have q2 : |(d (Lg.expo b * g) ^ 2 - d g ^ 2 - (2 * ⟪α, b⟫ + ‖b‖ ^ 2)) / (2 * δ)|
      ≤ C3 * (4 + 2 * C3) * Λ ^ 2 * ‖b‖ := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * δ), div_le_iff₀ (by positivity)]
    refine quad.trans ?_
    rw [hr2]
    have : (0 : ℝ) ≤ C3 * (4 + 2 * C3) * Λ ^ 2 * ‖b‖ * δ := by positivity
    nlinarith
  have split : Real.log (D.p δ (Lg.expo b * g)) - Real.log (D.p δ g)
        + (2 * ⟪α, b⟫ + ‖b‖ ^ 2) / (2 * δ)
      = (Real.log (D.p δ (Lg.expo b * g)) - Real.log (D.p δ g)
          + (d (Lg.expo b * g) ^ 2 - d g ^ 2) / (2 * δ))
        - (d (Lg.expo b * g) ^ 2 - d g ^ 2 - (2 * ⟪α, b⟫ + ‖b‖ ^ 2)) / (2 * δ) := by ring
  rw [split]
  refine (abs_sub _ _).trans ((add_le_add h2 q2).trans ?_)
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have : Cn * ‖b‖ ≤ Cn * Λ ^ 2 * ‖b‖ := by
    have := le_mul_of_one_le_right hCn hΛ2
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  nlinarith

/-- what every part of Eb5 needs about one step at scale `a`, for small `a` -/
structure Num (s : Step G L) (p0a a Cc : ℝ) (k : ℕ) : Prop where
  hτ : 0 < s.τ
  hτa : s.τ ≤ a
  hτ4 : s.τ ≤ 1 / 4
  hj : s.j = k + 1 + k
  hp1 : 1 ≤ p0a
  hM1 : p0a * Real.sqrt s.τ ≤ 1 / 300
  hM2 : 8 * Cc * (p0a * Real.sqrt s.τ) ≤ 1
  hκ0 : 0 ≤ s.κ Lg
  hκ1 : s.κ Lg ≤ 1 / 16
  hS : 9 * p0a ^ 2 ≤ (s.S : ℝ)

theorem num_exists (Cc : ℝ) (hCc : 0 ≤ Cc) (K : ℕ) (p0 : ℝ → ℝ) (hp : P0 p0) (c : ℝ) (hc : 0 < c)
    (hc1 : c ≤ Lg.ρ / 4) : ∃ a0 > 0, ∀ a, 0 < a → a < a0 → ∀ (L : ℕ) [NeZero L] (s : Step G L),
      s.c = c → s.At K a → ∃ k, Num (Lg := Lg) s (p0 a) a Cc k := by
  have hρ := Lg.ρ_pos
  obtain ⟨a0, ha0, hsm⟩ := small_a p0 hp (min (1 / 300) (1 / (8 * Cc + 1)))
    (lt_min (by norm_num) (by positivity))
  refine ⟨a0, ha0, ?_⟩
  intro a ha haa L _ s hsc hAt
  obtain ⟨ha4, hp1, hpa⟩ := hsm a ha haa
  obtain ⟨hτa, hj, hm⟩ := hAt
  have hτ : 0 < s.τ := by rcases hτa with h | h <;> rw [h] <;> linarith
  have hτle : s.τ ≤ a := by rcases hτa with h | h <;> rw [h]; linarith
  obtain ⟨k, hk⟩ := jOf_even K ha (by linarith : a < 1)
  set M : ℝ := p0 a * Real.sqrt s.τ with hMd
  have hMle : M ≤ min (1 / 300) (1 / (8 * Cc + 1)) :=
    le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hτle) (by linarith)) hpa
  have hM1 : M ≤ 1 / 300 := hMle.trans (min_le_left _ _)
  have hM2 : 8 * Cc * M ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Cc + 1)).1 (hMle.trans (min_le_right _ _))
    have h0 : 0 ≤ M := by rw [hMd]; exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    nlinarith
  refine ⟨k, hτ, hτle, by linarith, by rw [hj, hk], hp1, hM1, hM2,
    by unfold Step.κ; positivity, ?_, ?_⟩
  · unfold Step.κ
    rw [hsc, div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ hc.le hc1 2
    nlinarith
  · have hS : ((s.S : ℕ) : ℝ) = (UVLean.Sfun (2 * K + 14) a : ℝ) := by
      unfold Step.S
      rw [hj]; unfold jOf
      have : 1 ≤ UVLean.Sfun (2 * K + 14) a := by unfold UVLean.Sfun; exact Nat.one_le_two_pow
      congr 1
      omega
    rw [hS]
    refine le_trans ?_ (UVLean.Sfun_ge (2 * K + 14) ha)
    have h2a : 1 ≤ 2 / a := by rw [le_div_iff₀ ha]; linarith
    have hpsq : p0 a ^ 2 * a ≤ (1 / 300) ^ 2 := by
      have h0 : 0 ≤ p0 a * Real.sqrt a := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      have := pow_le_pow_left₀ h0 (hpa.trans (min_le_left _ _)) 2
      rwa [mul_pow, Real.sq_sqrt ha.le] at this
    have h9 : 9 * p0 a ^ 2 ≤ 2 / a := by
      rw [le_div_iff₀ ha]; nlinarith
    exact h9.trans (le_self_pow₀ h2a (by omega))

end

end UVLean.Eb
