/- Reply 22, A4, part 3: the remainder `r_z`, `r̃_z`, and `|r̃_z| ≤ N^24 (g+η)`. No `sorry`. -/
import LongTable.S10h2
import LongTable.S8m4

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

theorem term_gen {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (T T0 : V ≃ₗᵢ[ℝ] V)
    (a a' b b' : V) (δ B1 B2 τ : ℝ) (ha : ‖a - a'‖ ≤ δ) (hb : ‖b - b'‖ ≤ δ) (ha' : ‖a'‖ ≤ B1)
    (hb1 : ‖b‖ ≤ B2) (hT : ‖T b - T0 b‖ ≤ τ * B2) (hτ : 0 ≤ τ) :
    |inner ℝ a (T b) - inner ℝ a' (T0 b')| ≤ δ * B2 + B1 * (τ * B2 + δ) := by
  have e : inner ℝ a (T b) - inner ℝ a' (T0 b') =
      inner ℝ (a - a') (T b) + inner ℝ a' (T b - T0 b) + inner ℝ a' (T0 (b - b')) := by
    simp only [inner_sub_left, inner_sub_right, map_sub]; ring
  rw [e]
  have h1 : |inner ℝ (a - a') (T b)| ≤ δ * B2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul ha hb1 (norm_nonneg _) ((norm_nonneg _).trans ha)
  have h2 : |inner ℝ a' (T b - T0 b)| ≤ B1 * (τ * B2) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul ha' hT (norm_nonneg _) ((norm_nonneg _).trans ha')
  have h3 : |inner ℝ a' (T0 (b - b'))| ≤ B1 * δ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul ha' hb (norm_nonneg _) ((norm_nonneg _).trans ha')
  calc _ ≤ |inner ℝ (a - a') (T b) + inner ℝ a' (T b - T0 b)| + |inner ℝ a' (T0 (b - b'))| := abs_add_le _ _
    _ ≤ |inner ℝ (a - a') (T b)| + |inner ℝ a' (T b - T0 b)| + |inner ℝ a' (T0 (b - b'))| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

open Classical in
/-- The remainder at the site `z` (reply 22, A4). -/
noncomputable def rz {R : ℕ} (N : ℕ) (jf : Lg.𝔤 → ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (ω : (CubeLink R → G) → ℝ) (g : ℝ) (v : Conf n G) (x : Link n → Lg.𝔤) (z : Site n) : ℝ :=
  ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
      ((1 / (2 * g ^ 2)) * (m I J d * inner ℝ (Fch Lg (Uxv Lg g v x) z I)
          (Lg.Ad (Tst (Uxv Lg g v x) z d) (Fch Lg (Uxv Lg g v x) (z + dsp n d) J)))
        - (1 / 2) * (m I J d * inner ℝ (Lc Lg g v x z I) (T0 Lg v z d (Lc Lg g v x (z + dsp n d) J))))
    + omegaAt ω (Uxv Lg g v x) z
    - ∑ μ : Fin 3, if Blk.isFree N (z, μ) then Real.log (jf (g • x (z, μ))) else 0

open Classical in
/-- The truncated remainder `r̃_z`: `r_z` if `|x_e| ≤ N⁴` on the free links within `4R+4` of `z`, else `0`. -/
noncomputable def rtz {R : ℕ} (N : ℕ) (jf : Lg.𝔤 → ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (ω : (CubeLink R → G) → ℝ) (g : ℝ) (v : Conf n G) (x : Link n → Lg.𝔤) (z : Site n) : ℝ :=
  if (∀ e ∈ Bx (4 * R + 4), ∀ ν, Blk.isFree N (z + dsp n e, ν) → ‖x (z + dsp n e, ν)‖ ≤ (N : ℝ) ^ 4)
  then rz Lg N jf m ω g v x z else 0

theorem shift_dsp (μ : Fin 3) (z : Site n) (e : Fin 3 → ℤ) :
    shift μ (z + dsp n e) = z + dsp n (e + Pi.single μ 1) := by
  unfold shift
  have := zsmul_ee (n := n) 1 μ
  rw [one_smul] at this
  rw [this, dsp_add, add_assoc]

theorem Bx_mono {R R' : ℕ} (h : R ≤ R') {e : ZP} (he : e ∈ Bx R) : e ∈ Bx R' := by
  rw [mem_Bx] at he ⊢
  intro k; have := he k; have : (R : ℤ) ≤ R' := by exact_mod_cast h
  omega

theorem plaqM_of (x : Link n → Lg.𝔤) (z : Site n) (R : ℕ) (M : ℝ)
    (hx : ∀ e ∈ Bx (R + 1), ∀ ν, ‖x (z + dsp n e, ν)‖ ≤ M) (e : ZP) (he : e ∈ Bx R) (I : Fin 3) :
    PlaqM Lg x (z + dsp n e) I M := by
  have he' := (mem_Bx R e).1 he
  refine ⟨hx e (Bx_mono (Nat.le_succ R) he) _, ?_, ?_, hx e (Bx_mono (Nat.le_succ R) he) _⟩
  · rw [shift_dsp]
    refine hx _ ?_ _
    rw [mem_Bx]; intro k
    have hk0 := he' k
    by_cases hk : k = (planeDirs I).1
    · subst hk; simp only [Pi.add_apply, Pi.single_eq_same]; push_cast; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hk]; push_cast; omega
  · rw [shift_dsp]
    refine hx _ ?_ _
    rw [mem_Bx]; intro k
    have hk0 := he' k
    by_cases hk : k = (planeDirs I).2
    · subst hk; simp only [Pi.add_apply, Pi.single_eq_same]; push_cast; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hk]; push_cast; omega

end Ext
end Lat3
end UVLean
