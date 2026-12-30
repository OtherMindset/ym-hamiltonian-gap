/- Reply 24, job B1, `V = 1`, Lie-algebra valued form. No `sorry`. -/
import LongTable.S11h4

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- **B1 for `V = 1`** (Lie-algebra valued). The constant `C₀` depends only on the group data.
`x ∈ 𝓧_S`, `⟨y, H₁ x⟩ = Σ⟨y_l, j_l⟩` for all `y ∈ 𝓧_S`, `W ≥ C₀ κ² log(2N)` and `w` slowly varying give
`Σ w² |x|² ≤ C Σ w² |j|²`, `C = 16384 (2κ)⁶ · 3(N+1)³ · (3(2N+1)³)² · (8πρN²)⁴`. -/
theorem B1_Lie (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n' : Tor) (N : ℕ) [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N →
    ∀ (κ : ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ), KernelOK κ R m →
    ∀ (Wa : ℕ), 1 ≤ Wa → 24 * κ ^ 2 * R * Cov.cR R ≤ Wa → (∀ i, Wa + R + 1 ≤ n' i) →
    ∀ (S : Finset (Cube.CS n' N)) (x : Link n' → Lg.𝔤),
    (∀ l, ¬ isFree N l → x l = 0) → (∀ c, c ∉ S → ∀ l, linkInClosedCell N c l → x l = 0) →
    ∀ j : Link n' → Lg.𝔤,
    (∀ y : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → y l = 0) → (∀ c, c ∉ S → ∀ l, linkInClosedCell N c l → y l = 0) →
      Ext.Hb Lg R m (1 : Conf n' G) x y = ∑ l, inner ℝ (y l) (j l)) →
    ∀ W : ℝ, C0 * κ ^ 2 * Real.log (2 * N) ≤ W → ∀ w : Site n' → ℝ, Cube.WeightOK N W w →
    ∑ l : Link n', w l.1 ^ 2 * ‖x l‖ ^ 2 ≤
      16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4 * ∑ l : Link n', w l.1 ^ 2 * ‖j l‖ ^ 2 := by
  obtain ⟨C0s, hC0s, hB1⟩ := B1_scalar
  refine ⟨4 * C0s, by positivity, ?_⟩
  intro n' N _ _ hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' S x hx1 hx2 j hH W hW w hw
  have hκ := hm.one_le
  have hN0 : 0 < N := by omega
  have hRN' : R ≤ N := (Nat.le_self_pow (by norm_num) R).trans hRN
  have hR2 : ∀ i, R ≤ n' i / 2 := fun i => by
    have := (Nat.le_div_iff_mul_le hN0).mp (h4 i)
    omega
  have hρ0 : 0 < Lg.ρ := by linarith
  set K : ℝ := 8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hWC : C0s * (2 * κ) ^ 2 * Real.log (2 * N) ≤ W := by
    have : C0s * (2 * κ) ^ 2 * Real.log (2 * N) = 4 * C0s * κ ^ 2 * Real.log (2 * N) := by ring
    linarith
  have hPu : Cube.plaqsY N (Finset.univ : Finset (Cube.CS n' N)) = Finset.univ :=
    Finset.eq_univ_of_forall (fun u => plaqsY_univ hN0 hd u)
  set b := stdOrthonormalBasis ℝ Lg.𝔤 with hb
  have key : ∀ a, ∑ l : Link n', w l.1 ^ 2 * (inner ℝ (x l) (b a)) ^ 2 ≤
      16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 * K ^ 4 *
        ∑ l : Link n', w l.1 ^ 2 * (inner ℝ (j l) (b a)) ^ 2 := by
    intro a
    have he : ‖b a‖ = 1 := b.orthonormal.1 a
    refine hB1 n' N hN2 hd h4 R hR hRN (2 * κ) (by linarith) S (mP R m)
      (mP_symm R m hm.symm) (fun u v h => mP_range R m hR2 u v h) ?_ ?_ K hK0
      (fun l => hfb_scalar Lg E E3 hρ N hN0 hd (b a) he l) (fun l => inner ℝ (x l) (b a)) ?_
      (fun l => inner ℝ (j l) (b a)) ?_ W hWC w hw
    · intro F
      rw [hPu]; exact (scalar_form_bounds Lg E κ R Wa m hm hWa1 hWa hn' (b a) he F).1
    · intro F
      rw [hPu]; exact (scalar_form_bounds Lg E κ R Wa m hm hWa1 hWa hn' (b a) he F).2
    · exact ⟨fun l hl => by simp [hx1 l hl], fun c hc l hl => by simp [hx2 c hc l hl]⟩
    · intro y hy
      rw [hPu]
      have h1 := hH (fun l => y l • b a) (fun l hl => by simp [hy.1 l hl])
        (fun c hc l hl => by simp [hy.2 c hc l hl])
      rw [Hb_scalar Lg R m hm.symm (b a) he x y] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_smul_left, real_inner_comm]
  have hsum : ∀ f : Link n' → Lg.𝔤, ∑ a, ∑ l : Link n', w l.1 ^ 2 * (inner ℝ (f l) (b a)) ^ 2 =
      ∑ l : Link n', w l.1 ^ 2 * ‖f l‖ ^ 2 := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have := b.sum_sq_norm_inner_right (f l)
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  rw [← hsum x, ← hsum j, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => key a

end Blk
end Lat3
end UVLean
