/- Job Eb3, `3d` on the lattice: the linear term is `curlU` itself.  No `sorry`. -/
import LongTable.Eb3b
import LongTable.Curl2

open UVLean.Lat3 UVLean.SU2k UVLean.Curl2

namespace UVLean.Eb

variable {a b : ℕ} [NeZero a] [NeZero b]

/-- the holonomy of the spatial plaquette at `z` -/
def holS {G : Type} [Group G] (U : LinkS a b → G) (z : Curl2.P a b) : G :=
  U (z, 0) * U (z + e0, 1) * (U (z + e1, 0))⁻¹ * (U (z, 1))⁻¹

/-- **3d for `SU(2)` on the torus**, plaquette by plaquette. -/
theorem three_d_curlU_SU2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℕ) [NeZero a] [NeZero b]
    (U : LinkS a b → S3) (y : EE a b lieSU2.𝔤) (z : Curl2.P a b),
    lieSU2.dist1 (holS U z) < 1 / 4 → ‖lieSU2.Log (holS U z)‖ ≤ 1 / 100 →
    ‖y (z, 0)‖ ≤ 1 / 100 → ‖y (z + e0, 1)‖ ≤ 1 / 100 → ‖y (z + e1, 0)‖ ≤ 1 / 100 →
    ‖y (z, 1)‖ ≤ 1 / 100 →
    ‖lieSU2.Log (holS (fun l => U l * lieSU2.expo (y l)) z) - lieSU2.Log (holS U z)
        - curlU lieSU2 U y z‖
      ≤ C * (‖lieSU2.Log (holS U z)‖
              * (‖y (z, 0)‖ + ‖y (z + e0, 1)‖ + ‖y (z + e1, 0)‖ + ‖y (z, 1)‖)
          + (‖y (z, 0)‖ + ‖y (z + e0, 1)‖ + ‖y (z + e1, 0)‖ + ‖y (z, 1)‖) ^ 2) := by
  obtain ⟨C, hC, h⟩ := three_d_SU2
  refine ⟨C, hC, fun a b _ _ U y z h1 h2 h3 h4 h5 h6 => ?_⟩
  exact h _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6

/-- **3d for `U(1)` on the torus**: the identity is exact. -/
theorem three_d_curlU_U1 (U : LinkS a b → Circle) (y : EE a b lieU1.𝔤) (z : Curl2.P a b)
    (hψ : ‖lieU1.Log (holS U z)‖ ≤ 1 / 100) (h1 : ‖y (z, 0)‖ ≤ 1 / 100)
    (h2 : ‖y (z + e0, 1)‖ ≤ 1 / 100) (h3 : ‖y (z + e1, 0)‖ ≤ 1 / 100)
    (h4 : ‖y (z, 1)‖ ≤ 1 / 100) :
    lieU1.Log (holS (fun l => U l * lieU1.expo (y l)) z)
      = lieU1.Log (holS U z) + curlU lieU1 U y z := by
  exact three_d_U1 _ _ _ _ _ _ _ _ hψ h1 h2 h3 h4

/-- the hypotheses of `3d` hold together: `U = 1`, `y = 0` -/
theorem three_d_sat : ∃ (U : LinkS 2 2 → S3) (y : EE 2 2 lieSU2.𝔤) (z : Curl2.P 2 2),
    lieSU2.dist1 (holS U z) < 1 / 4 ∧ ‖lieSU2.Log (holS U z)‖ ≤ 1 / 100 ∧
    ∀ l, ‖y l‖ ≤ 1 / 100 := by
  refine ⟨fun _ => 1, 0, 0, ?_, ?_, fun l => ?_⟩
  · have h : holS (fun _ : LinkS 2 2 => (1 : S3)) 0 = 1 := by simp [holS]
    rw [h]
    show ‖S3.val 1 - 1‖ < 1 / 4
    rw [val_one, sub_self, norm_zero]; norm_num
  · have h : holS (fun _ : LinkS 2 2 => (1 : S3)) 0 = 1 := by simp [holS]
    rw [h, lieSU2.Log_one, norm_zero]; norm_num
  · rw [PiLp.zero_apply, norm_zero]; norm_num

end UVLean.Eb
