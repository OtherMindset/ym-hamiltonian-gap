/- Reply 32, job K1c (part 5): real arithmetic for the final bound (no group theory).  No `sorry`. -/
import Mathlib

namespace UVLean
namespace Lat3
namespace Blk

theorem sq_add_le' (a e : ℝ) : (a + e) ^ 2 ≤ 2 * a ^ 2 + 2 * e ^ 2 := by nlinarith [sq_nonneg (a - e)]

theorem sq_le_self' (g : ℝ) (h0 : 0 < g) (h1 : g ≤ 1) : g ^ 2 ≤ g := by nlinarith

/-- the right-hand side of `K1c_sum` for `s = g σ`, `σ = s_z + C g T²`, is at most
`A (R+1)⁷ s_z² + B (R+1)²³ (1+M)(1+T)⁴ g`, with `A = 18432 κ²`, `B = 18432 κ² C² + 1008 K'²`,
`K' = 87616 C κ²`; none of these depends on `M = N³` or on `R`. -/
theorem K1c_arith (κ C g sz T R M : ℝ) (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hg : 0 < g) (hg1 : g ≤ 1)
    (hsz : 0 ≤ sz) (hT : 0 ≤ T) (hR : 0 ≤ R) (hM : 0 ≤ M) (hσ : sz + C * g * T ^ 2 ≤ 1) :
    (72 * (R + 1) ^ 3) *
        (g⁻¹ * κ * (8 * R * R * (g * (sz + C * g * T ^ 2))) +
          g⁻¹ * (C * (4 * (κ * ((36 * (R + 1) ^ 3 + 1) * (2 * R * R * (g * (sz + C * g * T ^ 2)))))) ^ 2)) ^ 2 +
      (864 * (R + 1) ^ 3 * M) *
        (g⁻¹ * (C * (4 * (κ * ((36 * (R + 1) ^ 3 + 1) * (2 * R * R * (g * (sz + C * g * T ^ 2)))))) ^ 2)) ^ 2 ≤
    (18432 * κ ^ 2) * (R + 1) ^ 7 * sz ^ 2 +
      (18432 * κ ^ 2 * C ^ 2 + 1008 * (87616 * C * κ ^ 2) ^ 2) * (R + 1) ^ 23 * (1 + M) * (1 + T) ^ 4 * g := by
  set σ := sz + C * g * T ^ 2 with hσd
  set r := R + 1 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith
  have hr0 : 0 ≤ r := by linarith
  have hRr : R ≤ r := by rw [hr]; linarith
  have hσ0 : 0 ≤ σ := by rw [hσd]; positivity
  set K' := 87616 * C * κ ^ 2 with hK'
  have hK'0 : 0 ≤ K' := by rw [hK']; positivity
  -- a
  have ha : g⁻¹ * κ * (8 * R * R * (g * σ)) = 8 * κ * R ^ 2 * σ := by field_simp
  have ha_le : 8 * κ * R ^ 2 * σ ≤ 8 * κ * r ^ 2 * σ := by
    have : R ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hR hRr 2
    gcongr
  -- e
  have he : g⁻¹ * (C * (4 * (κ * ((36 * r ^ 3 + 1) * (2 * R * R * (g * σ))))) ^ 2) =
      g * (64 * C * κ ^ 2 * (36 * r ^ 3 + 1) ^ 2 * R ^ 4 * σ ^ 2) := by field_simp; ring
  have h36 : 36 * r ^ 3 + 1 ≤ 37 * r ^ 3 := by
    have : 1 ≤ r ^ 3 := one_le_pow₀ hr1
    linarith
  have hR4 : R ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ hR hRr 4
  have he_le : g * (64 * C * κ ^ 2 * (36 * r ^ 3 + 1) ^ 2 * R ^ 4 * σ ^ 2) ≤ g * (K' * r ^ 10 * σ ^ 2) := by
    have h1 : (36 * r ^ 3 + 1) ^ 2 ≤ (37 * r ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h36 2
    have h3 : 64 * C * κ ^ 2 * (36 * r ^ 3 + 1) ^ 2 * R ^ 4 * σ ^ 2 ≤
        64 * C * κ ^ 2 * (37 * r ^ 3) ^ 2 * r ^ 4 * σ ^ 2 := by gcongr
    have h4 : 64 * C * κ ^ 2 * (37 * r ^ 3) ^ 2 * r ^ 4 * σ ^ 2 = K' * r ^ 10 * σ ^ 2 := by
      rw [hK']; ring
    exact mul_le_mul_of_nonneg_left (h3.trans h4.le) hg.le
  have hσ1 : σ ≤ 1 := hσ
  have hσ2 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ0 hσ1
  have he_le2 : g * (K' * r ^ 10 * σ ^ 2) ≤ K' * r ^ 10 * g := by
    have h0 : 0 ≤ K' * r ^ 10 := by positivity
    have h1 : K' * r ^ 10 * σ ^ 2 ≤ K' * r ^ 10 * 1 := mul_le_mul_of_nonneg_left hσ2 h0
    have h2 := mul_le_mul_of_nonneg_left h1 hg.le
    calc g * (K' * r ^ 10 * σ ^ 2) ≤ g * (K' * r ^ 10 * 1) := h2
      _ = K' * r ^ 10 * g := by ring
  set e := g⁻¹ * (C * (4 * (κ * ((36 * r ^ 3 + 1) * (2 * R * R * (g * σ))))) ^ 2) with hed
  set a := g⁻¹ * κ * (8 * R * R * (g * σ)) with had
  clear_value a e
  have he0 : 0 ≤ e := by rw [he]; positivity
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have heK : e ≤ K' * r ^ 10 * g := by rw [he]; exact he_le.trans he_le2
  have haK : a ≤ 8 * κ * r ^ 2 * σ := by rw [ha]; exact ha_le
  have hsq : (a + e) ^ 2 ≤ 2 * a ^ 2 + 2 * e ^ 2 := sq_add_le' a e
  have ha2 : a ^ 2 ≤ 64 * κ ^ 2 * r ^ 4 * σ ^ 2 := by
    have := pow_le_pow_left₀ ha0 haK 2
    calc a ^ 2 ≤ (8 * κ * r ^ 2 * σ) ^ 2 := this
      _ = 64 * κ ^ 2 * r ^ 4 * σ ^ 2 := by ring
  have he2 : e ^ 2 ≤ K' ^ 2 * r ^ 20 * g ^ 2 := by
    have := pow_le_pow_left₀ he0 heK 2
    calc e ^ 2 ≤ (K' * r ^ 10 * g) ^ 2 := this
      _ = K' ^ 2 * r ^ 20 * g ^ 2 := by ring
  have hσsq : σ ^ 2 ≤ 2 * sz ^ 2 + 2 * C ^ 2 * g ^ 2 * T ^ 4 := by
    have := sq_add_le' sz (C * g * T ^ 2)
    rw [hσd]
    calc (sz + C * g * T ^ 2) ^ 2 ≤ 2 * sz ^ 2 + 2 * (C * g * T ^ 2) ^ 2 := this
      _ = 2 * sz ^ 2 + 2 * C ^ 2 * g ^ 2 * T ^ 4 := by ring
  have hg2 : g ^ 2 ≤ g := sq_le_self' g hg hg1
  have hpow7 : r ^ 7 ≤ r ^ 23 := pow_le_pow_right₀ hr1 (by norm_num)
  have hpow20 : r ^ 20 ≤ r ^ 20 := le_refl _
  -- the two parts
  have P1 : (72 * r ^ 3) * (a + e) ^ 2 ≤
      (72 * r ^ 3) * (128 * κ ^ 2 * r ^ 4 * (2 * sz ^ 2 + 2 * C ^ 2 * g ^ 2 * T ^ 4) + 2 * (K' ^ 2 * r ^ 20 * g ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : 2 * a ^ 2 ≤ 2 * (64 * κ ^ 2 * r ^ 4 * (2 * sz ^ 2 + 2 * C ^ 2 * g ^ 2 * T ^ 4)) := by
      have : 64 * κ ^ 2 * r ^ 4 * σ ^ 2 ≤ 64 * κ ^ 2 * r ^ 4 * (2 * sz ^ 2 + 2 * C ^ 2 * g ^ 2 * T ^ 4) := by
        gcongr
      linarith
    linarith [hsq, this, he2]
  have P2 : (864 * r ^ 3 * M) * e ^ 2 ≤ (864 * r ^ 3 * M) * (K' ^ 2 * r ^ 20 * g ^ 2) := by
    apply mul_le_mul_of_nonneg_left he2 (by positivity)
  refine (add_le_add P1 P2).trans ?_
  -- final collection
  have hT4 : T ^ 4 ≤ (1 + T) ^ 4 := pow_le_pow_left₀ hT (by linarith) 4
  have hM1 : 0 ≤ 1 + M := by linarith
  have hr23 : 0 ≤ r ^ 23 := by positivity
  have s1 : (72 * r ^ 3) * (128 * κ ^ 2 * r ^ 4 * (2 * sz ^ 2 + 2 * C ^ 2 * g ^ 2 * T ^ 4)) =
      18432 * κ ^ 2 * r ^ 7 * sz ^ 2 + 18432 * κ ^ 2 * C ^ 2 * r ^ 7 * g ^ 2 * T ^ 4 := by ring
  have s2 : (72 * r ^ 3) * (2 * (K' ^ 2 * r ^ 20 * g ^ 2)) = 144 * K' ^ 2 * r ^ 23 * g ^ 2 := by ring
  have s3 : (864 * r ^ 3 * M) * (K' ^ 2 * r ^ 20 * g ^ 2) = 864 * K' ^ 2 * r ^ 23 * M * g ^ 2 := by ring
  have t1 : 18432 * κ ^ 2 * C ^ 2 * r ^ 7 * g ^ 2 * T ^ 4 ≤
      18432 * κ ^ 2 * C ^ 2 * r ^ 23 * (1 + M) * (1 + T) ^ 4 * g := by
    have h1 : r ^ 7 * g ^ 2 * T ^ 4 ≤ r ^ 23 * (1 + M) * (1 + T) ^ 4 * g := by
      have e1 : r ^ 7 * g ^ 2 * T ^ 4 ≤ r ^ 23 * g * T ^ 4 := by
        have := mul_le_mul hpow7 hg2 (by positivity) hr23
        have h5 : r ^ 7 * g ^ 2 ≤ r ^ 23 * g := this
        exact mul_le_mul_of_nonneg_right h5 (by positivity)
      have e2 : r ^ 23 * g * T ^ 4 ≤ r ^ 23 * g * (1 + T) ^ 4 := by gcongr
      have e3 : r ^ 23 * g * (1 + T) ^ 4 ≤ r ^ 23 * (1 + M) * (1 + T) ^ 4 * g := by
        have : r ^ 23 * (1 + M) * (1 + T) ^ 4 * g - r ^ 23 * g * (1 + T) ^ 4 =
            r ^ 23 * M * (1 + T) ^ 4 * g := by ring
        have : 0 ≤ r ^ 23 * M * (1 + T) ^ 4 * g := by positivity
        linarith
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 18432 * κ ^ 2 * C ^ 2)
    calc 18432 * κ ^ 2 * C ^ 2 * r ^ 7 * g ^ 2 * T ^ 4 = 18432 * κ ^ 2 * C ^ 2 * (r ^ 7 * g ^ 2 * T ^ 4) := by ring
      _ ≤ 18432 * κ ^ 2 * C ^ 2 * (r ^ 23 * (1 + M) * (1 + T) ^ 4 * g) := this
      _ = _ := by ring
  have t2 : 144 * K' ^ 2 * r ^ 23 * g ^ 2 + 864 * K' ^ 2 * r ^ 23 * M * g ^ 2 ≤
      1008 * K' ^ 2 * r ^ 23 * (1 + M) * (1 + T) ^ 4 * g := by
    have h1T : 1 ≤ (1 + T) ^ 4 := one_le_pow₀ (by linarith)
    have hK2 : 0 ≤ K' ^ 2 * r ^ 23 := by positivity
    have : 144 * K' ^ 2 * r ^ 23 * g ^ 2 + 864 * K' ^ 2 * r ^ 23 * M * g ^ 2 ≤
        (144 + 864 * M) * (K' ^ 2 * r ^ 23) * g := by
      have : (144 + 864 * M) * (K' ^ 2 * r ^ 23) * g ^ 2 ≤ (144 + 864 * M) * (K' ^ 2 * r ^ 23) * g :=
        mul_le_mul_of_nonneg_left hg2 (by positivity)
      linarith [this]
    refine this.trans ?_
    have h2 : (144 + 864 * M) ≤ 1008 * (1 + M) * (1 + T) ^ 4 := by
      have := mul_le_mul_of_nonneg_left h1T (by positivity : (0 : ℝ) ≤ 1008 * (1 + M))
      linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hK2) hg.le
    calc (144 + 864 * M) * (K' ^ 2 * r ^ 23) * g ≤ 1008 * (1 + M) * (1 + T) ^ 4 * (K' ^ 2 * r ^ 23) * g := this
      _ = _ := by ring
  have hfinal : 18432 * κ ^ 2 * r ^ 7 * sz ^ 2 + 18432 * κ ^ 2 * C ^ 2 * r ^ 7 * g ^ 2 * T ^ 4 +
      144 * K' ^ 2 * r ^ 23 * g ^ 2 + 864 * K' ^ 2 * r ^ 23 * M * g ^ 2 ≤
      18432 * κ ^ 2 * r ^ 7 * sz ^ 2 +
        (18432 * κ ^ 2 * C ^ 2 + 1008 * K' ^ 2) * r ^ 23 * (1 + M) * (1 + T) ^ 4 * g := by
    linarith [t1, t2]
  rw [mul_add (72 * r ^ 3), s1, s2, s3]
  linarith [hfinal]

end Blk
end Lat3
end UVLean
