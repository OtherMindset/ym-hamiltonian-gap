/- Reply 29, B3: the error-term algebra. All size parameters are at most `K`; the error of `B3_box` is at most
`4·10^10 K^16 (s+ε)^2`. No `sorry`. -/
import Mathlib

namespace UVLean
namespace Lat3
namespace Blk

theorem err_alg (C Cz Mk Bx R X A Z S P s ε K : ℝ) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hCz : 0 ≤ Cz) (hMk : 0 ≤ Mk) (hBx : 0 ≤ Bx) (hR : 0 ≤ R) (hX : 0 ≤ X) (hA : 0 ≤ A)
    (hZ : 0 ≤ Z) (hS : 0 ≤ S) (hP : 0 ≤ P) (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (hC' : C ≤ K) (hCz' : Cz ≤ K) (hMk' : Mk ≤ K) (hBx' : Bx ≤ K) (hR' : R ≤ K) (hX' : X ≤ K)
    (hA' : A ≤ K) (hZ' : Z ≤ K) (hS' : S ≤ K) (hP' : P ≤ K) :
    8 * ((6 * C * s * X) ^ 2 +
        48 * ((Cz * (432 * Mk * Bx * C * (s + 3 * R * s) * (X + A) + 108 * Mk * Bx * Z * ε)) ^ 2 * S) +
        (6 * C * s * A) ^ 2 + P * ε ^ 2) ≤ 4 * 10 ^ 10 * K ^ 16 * (s + ε) ^ 2 := by
  set t := s + ε with ht
  have hst : s ≤ t := by linarith
  have hεt : ε ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hpw : ∀ k : ℕ, k ≤ 16 → K ^ k ≤ K ^ 16 := fun k hk => pow_le_pow_right₀ hK hk
  have e1 : 6 * C * s * X ≤ 6 * K * t * K := by gcongr
  have e2 : 6 * C * s * A ≤ 6 * K * t * K := by gcongr
  have e3 : Cz * (432 * Mk * Bx * C * (s + 3 * R * s) * (X + A) + 108 * Mk * Bx * Z * ε) ≤
      K * (432 * K * K * K * (t + 3 * K * t) * (K + K) + 108 * K * K * K * t) := by
    gcongr <;> first | assumption | linarith
  have e0 : 0 ≤ 6 * C * s * X := by positivity
  have e0' : 0 ≤ 6 * C * s * A := by positivity
  have e30 : 0 ≤ Cz * (432 * Mk * Bx * C * (s + 3 * R * s) * (X + A) + 108 * Mk * Bx * Z * ε) := by positivity
  have f1 : (6 * C * s * X) ^ 2 ≤ (6 * K * t * K) ^ 2 := by gcongr
  have f2 : (6 * C * s * A) ^ 2 ≤ (6 * K * t * K) ^ 2 := by gcongr
  have f3 : (Cz * (432 * Mk * Bx * C * (s + 3 * R * s) * (X + A) + 108 * Mk * Bx * Z * ε)) ^ 2 * S ≤
      (K * (432 * K * K * K * (t + 3 * K * t) * (K + K) + 108 * K * K * K * t)) ^ 2 * K := by gcongr
  have f4 : P * ε ^ 2 ≤ K * t ^ 2 := by gcongr
  have h1 : (6 * K * t * K) ^ 2 = 36 * K ^ 4 * t ^ 2 := by ring
  have h2 : (K * (432 * K * K * K * (t + 3 * K * t) * (K + K) + 108 * K * K * K * t)) ^ 2 * K
      = t ^ 2 * (K ^ 3 * (864 * K ^ 4 * (1 + 3 * K) + 108 * K ^ 3) ^ 2) := by ring
  have k1 : K ^ 4 ≤ K ^ 16 := hpw 4 (by norm_num)
  have k2 : K ^ 1 ≤ K ^ 16 := hpw 1 (by norm_num)
  have k3 : K ^ 13 ≤ K ^ 16 := hpw 13 (by norm_num)
  have hpoly : K ^ 3 * (864 * K ^ 4 * (1 + 3 * K) + 108 * K ^ 3) ^ 2 ≤ 10 ^ 8 * K ^ 16 := by
    have a1 : 864 * K ^ 4 * (1 + 3 * K) + 108 * K ^ 3 ≤ 3600 * K ^ 5 := by
      have h5 : K ^ 4 ≤ K ^ 5 := pow_le_pow_right₀ hK (by norm_num)
      have h3 : K ^ 3 ≤ K ^ 5 := pow_le_pow_right₀ hK (by norm_num)
      have e : 864 * K ^ 4 * (1 + 3 * K) = 864 * K ^ 4 + 2592 * K ^ 5 := by ring
      have : 0 ≤ K ^ 5 := by positivity
      rw [e]; linarith
    have a0 : 0 ≤ 864 * K ^ 4 * (1 + 3 * K) + 108 * K ^ 3 := by positivity
    calc K ^ 3 * (864 * K ^ 4 * (1 + 3 * K) + 108 * K ^ 3) ^ 2 ≤ K ^ 3 * (3600 * K ^ 5) ^ 2 := by gcongr
      _ = 12960000 * K ^ 13 := by ring
      _ ≤ 10 ^ 8 * K ^ 16 := by
        have : 0 ≤ K ^ 16 := by positivity
        linarith
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have g2 : (K * (432 * K * K * K * (t + 3 * K * t) * (K + K) + 108 * K * K * K * t)) ^ 2 * K ≤
      t ^ 2 * (10 ^ 8 * K ^ 16) := by rw [h2]; exact mul_le_mul_of_nonneg_left hpoly ht2
  have g1 : 36 * K ^ 4 * t ^ 2 ≤ 36 * K ^ 16 * t ^ 2 := by
    have : 0 ≤ K ^ 16 * t ^ 2 := by positivity
    have : K ^ 4 * t ^ 2 ≤ K ^ 16 * t ^ 2 := mul_le_mul_of_nonneg_right k1 ht2
    linarith
  have g4 : K * t ^ 2 ≤ K ^ 16 * t ^ 2 := mul_le_mul_of_nonneg_right (by simpa using k2) ht2
  rw [h1] at f1 f2
  have hp : 0 ≤ K ^ 16 * t ^ 2 := by positivity
  linarith [f1, f2, f3, f4, g1, g2, g4]

end Blk
end Lat3
end UVLean
