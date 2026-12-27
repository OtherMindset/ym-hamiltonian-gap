/- Theorem 8a: numerical facts on the parameters `N₁, N, k`, the meshes and `g_i`. -/
import LongTable.Params2
import LongTable.Poly8a

open Set Filter Topology

namespace UVLean
namespace Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem two_rpow_ell {a : ℝ} (ha : 0 < a) : (2 : ℝ) ^ (ell a) = 1 / a := by
  unfold ell; rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]

theorem rpow_two_ell {a : ℝ} (ha : 0 < a) (s : ℝ) : (2 : ℝ) ^ (s * ell a) = a ^ (-s) := by
  rw [mul_comm, Real.rpow_mul (by norm_num), two_rpow_ell ha, one_div, Real.inv_rpow ha.le,
    ← Real.rpow_neg ha.le]

theorem natpow_two_le {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {s : ℝ} (hs : 0 ≤ s) :
    (((2 : ℕ) ^ ⌈s * ell a⌉₊ : ℕ) : ℝ) ≤ 2 * a ^ (-s) := by
  have hl := ell_pos ha ha1
  have h1 : ((⌈s * ell a⌉₊ : ℕ) : ℝ) ≤ s * ell a + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  push_cast
  rw [← Real.rpow_natCast]
  calc (2 : ℝ) ^ ((⌈s * ell a⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (s * ell a + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = 2 * a ^ (-s) := by rw [Real.rpow_add (by norm_num), rpow_two_ell ha, Real.rpow_one]; ring

theorem natpow_two_ge {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {s : ℝ} (hs : 0 ≤ s) :
    a ^ (-s) ≤ (((2 : ℕ) ^ ⌈s * ell a⌉₊ : ℕ) : ℝ) := by
  push_cast
  rw [← Real.rpow_natCast, ← rpow_two_ell ha s]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)

theorem NN_le {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : (NN a : ℝ) ≤ 2 * a ^ (-(nn : ℝ)) :=
  natpow_two_le ha ha1 (by norm_num [nn, eps, n1])

theorem NN_ge {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : a ^ (-(nn : ℝ)) ≤ (NN a : ℝ) :=
  natpow_two_ge ha ha1 (by norm_num [nn, eps, n1])

theorem N1_le {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : (N1 a : ℝ) ≤ 2 * a ^ (-(n1 : ℝ)) :=
  natpow_two_le ha ha1 (by norm_num [n1])

theorem N1_ge {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : a ^ (-(n1 : ℝ)) ≤ (N1 a : ℝ) :=
  natpow_two_ge ha ha1 (by norm_num [n1])

/-- `a^{-s} ≥ M` for small `a` (`s > 0`). -/
theorem rpow_neg_ge {s M : ℝ} (hs : 0 < s) : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, 0 < a → a < a₀ → M ≤ a ^ (-s) := by
  refine ⟨min 1 ((max M 1)⁻¹ ^ (1 / s)), by positivity, fun a ha ha0 => ?_⟩
  have h1 : a < 1 := lt_of_lt_of_le ha0 (min_le_left _ _)
  have h2 : a < (max M 1)⁻¹ ^ (1 / s) := lt_of_lt_of_le ha0 (min_le_right _ _)
  have hM : 0 < max M 1 := lt_max_of_lt_right one_pos
  have h3 : a ^ s < (max M 1)⁻¹ := by
    have := Real.rpow_lt_rpow ha.le h2 hs
    rwa [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hs.ne', Real.rpow_one] at this
  rw [Real.rpow_neg ha.le]
  have h4 : 0 < a ^ s := Real.rpow_pos_of_pos ha _
  calc M ≤ max M 1 := le_max_left _ _
    _ ≤ (a ^ s)⁻¹ := by
      rw [le_inv_comm₀ hM h4]; exact h3.le

theorem mesh_eq (a : ℝ) : ∀ i : ℕ, 1 ≤ i → mesh a i = a * 2 ^ (r1 a + (i - 1) * rr a)
  | 0, h => by omega
  | 1, _ => by simp [mesh, N1]; ring
  | (i + 2), _ => by
      have ih := mesh_eq a (i + 1) (by omega)
      show NN a * mesh a (i + 1) = _
      rw [ih]
      have : r1 a + (i + 2 - 1) * rr a = rr a + (r1 a + (i + 1 - 1) * rr a) := by
        have h1 : i + 2 - 1 = i + 1 := by omega
        have h2 : i + 1 - 1 = i := by omega
        rw [h1, h2]; ring
      rw [this, pow_add]; unfold NN; push_cast; ring

theorem gg_succ (a : ℝ) (ha : 0 < a) (i : ℕ) (hi : 1 ≤ i) : gg a (i + 1) = Real.sqrt (NN a : ℝ) * gg a i := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  unfold gg
  show Real.sqrt (NN a * mesh a (m + 1)) = _
  rw [Real.sqrt_mul (by positivity)]

theorem mesh_le {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {i : ℕ} (hi : 1 ≤ i) (hik : i ≤ kk a) :
    mesh a i ≤ 2 * a ^ (eps : ℝ) := by
  rw [mesh_eq a i hi]
  have hbe := block_exp_le ha ha1
  have h1 : (2 : ℝ) ^ (r1 a + (i - 1) * rr a) ≤ 2 ^ (r1 a + (kk a - 1) * rr a) := by
    apply pow_le_pow_right₀ (by norm_num)
    have : (i - 1) * rr a ≤ (kk a - 1) * rr a := Nat.mul_le_mul_right _ (by omega)
    omega
  have h2 : (2 : ℝ) ^ (r1 a + (kk a - 1) * rr a) ≤ (2 : ℝ) ^ (max ((1 - (eps : ℝ)) * ell a) ((n1 : ℝ) * ell a + 1)) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    exact hbe
  have hε : (0 : ℝ) < eps := by norm_num [eps, n1]
  have hε1 : (eps : ℝ) ≤ 1 - n1 := by norm_num [eps, n1]
  have h3 : a * (2 : ℝ) ^ (max ((1 - (eps : ℝ)) * ell a) ((n1 : ℝ) * ell a + 1)) ≤ 2 * a ^ (eps : ℝ) := by
    rcases max_cases ((1 - (eps : ℝ)) * ell a) ((n1 : ℝ) * ell a + 1) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm, rpow_two_ell ha]
      have : a * a ^ (-(1 - (eps : ℝ))) = a ^ (eps : ℝ) := by
        have h := Real.rpow_add ha 1 (-(1 - (eps : ℝ)))
        rw [Real.rpow_one] at h
        rw [← h]; congr 1; ring
      rw [this]; linarith [Real.rpow_nonneg ha.le (eps : ℝ)]
    · rw [hm, Real.rpow_add (by norm_num), rpow_two_ell ha, Real.rpow_one]
      have : a * (a ^ (-(n1 : ℝ)) * 2) = 2 * a ^ (1 - (n1 : ℝ)) := by
        have : a ^ (1 - (n1 : ℝ)) = a * a ^ (-(n1 : ℝ)) := by
          conv_lhs => rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one]
        rw [this]; ring
      rw [this]
      have : a ^ (1 - (n1 : ℝ)) ≤ a ^ (eps : ℝ) := Real.rpow_le_rpow_of_exponent_ge ha ha1.le hε1
      linarith
  calc a * (2 : ℝ) ^ (r1 a + (i - 1) * rr a) ≤ a * (2 : ℝ) ^ (r1 a + (kk a - 1) * rr a) :=
        mul_le_mul_of_nonneg_left h1 ha.le
    _ ≤ a * (2 : ℝ) ^ (max ((1 - (eps : ℝ)) * ell a) ((n1 : ℝ) * ell a + 1)) :=
        mul_le_mul_of_nonneg_left h2 ha.le
    _ ≤ _ := h3

theorem gg_le {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {i : ℕ} (hi : 1 ≤ i) (hik : i ≤ kk a) :
    gg a i ≤ 2 * a ^ ((eps : ℝ) / 2) := by
  unfold gg
  have h := mesh_le ha ha1 hi hik
  have hε : (0 : ℝ) < eps := by norm_num [eps, n1]
  have e : (2 * a ^ (eps : ℝ)) = (Real.sqrt 2 * a ^ ((eps : ℝ) / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  calc Real.sqrt (mesh a i) ≤ Real.sqrt ((Real.sqrt 2 * a ^ ((eps : ℝ) / 2)) ^ 2) := by
        apply Real.sqrt_le_sqrt; rw [← e]; exact h
    _ = Real.sqrt 2 * a ^ ((eps : ℝ) / 2) := Real.sqrt_sq (by positivity)
    _ ≤ 2 * a ^ ((eps : ℝ) / 2) := by
        have : Real.sqrt 2 ≤ 2 := by
          rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        have h0 : 0 ≤ a ^ ((eps : ℝ) / 2) := Real.rpow_nonneg ha.le _
        nlinarith

end Params
end UVLean
