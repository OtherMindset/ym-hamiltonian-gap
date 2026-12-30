/- Reply 28 (B3 lift), step 5: the flat part. For the flat solution `x¹` (`Estat` at `V = 1` with source
`A = a^♯`), `flat_claim` applied to each colour gives
`Σ_{u ∈ plaqsY(B_1(c₀))} ‖L⁰_1(x¹ + A)_u‖² ≤ dim 𝔤 · 810000 (2κ)⁴ W³ M²`.  No `sorry`. -/
import LongTable.S11bb4
import LongTable.S11h5

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem flat_part (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N →
    ∀ (κ : ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ), KernelOK κ R m →
    ∀ (Wa : ℕ), 1 ≤ Wa → 24 * κ ^ 2 * R * Cov.cR R ≤ Wa → (∀ i, Wa + R + 1 ≤ n' i) →
    (∀ i, R ≤ n' i / 2) →
    ∀ (c0 : Cube.CS n' N) (r : ℕ), 3 ≤ r → (∀ i, 2 * ((r + 1) * N) ≤ n' i) →
    ∀ (a : Link (cn n' N) → Lg.𝔤) (x1 : Link n' → Lg.𝔤),
    Estat Lg R m (1 : Conf n' G) N (Ball N r c0) (asharpL Lg N a) x1 →
    ∀ M Pφ : ℝ, 0 ≤ M → 0 ≤ Pφ →
    (∀ e : Lg.𝔤, ‖e‖ = 1 → ∀ q, Cube.cdc q c0 ≤ r + 3 →
      ∑ u ∈ plaqsOf N q, Cube.dT (Atil N (fun b => inner ℝ (a b) e)) u ^ 2 ≤ 12 * M ^ 2) →
    (∀ e : Lg.𝔤, ‖e‖ = 1 → ∀ q, Cube.cdc q c0 ≤ r + 3 → ∀ u ∈ plaqsOf N q,
      |Cube.dT (asharp N (fun b => inner ℝ (a b) e)) u| ≤ Pφ) →
    ∀ W : ℝ, C1 * κ ^ 2 * Real.log (2 * N) ≤ W →
    (2 * (r : ℝ) + 7) ^ 3 * (3 * ((N : ℝ) + 1) ^ 3) *
        (4 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * (4 * M + Pφ) + Pφ) ^ 2 * Real.exp (-(2 * ((r : ℝ) - 1) / W)) ≤
      W ^ 3 * M ^ 2 →
    ∑ u ∈ Cube.plaqsY N (Ball N 1 c0), ‖Ext.L0 Lg (1 : Conf n' G) (x1 + asharpL Lg N a) u.1 u.2‖ ^ 2 ≤
      Module.finrank ℝ Lg.𝔤 * (810000 * (2 * κ) ^ 4 * W ^ 3 * M ^ 2) := by
  obtain ⟨C0, hC0, hflat⟩ := flat_claim
  refine ⟨4 * C0, by positivity, ?_⟩
  intro n' _ N _ hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' hR2 c0 r hr hbig a x1 hx1 M Pφ hM hP hA hφ W hW hout
  have hκ := hm.one_le
  have hN0 : 0 < N := by omega
  have hWC : C0 * (2 * κ) ^ 2 * Real.log (2 * N) ≤ W := by
    have : C0 * (2 * κ) ^ 2 * Real.log (2 * N) = 4 * C0 * κ ^ 2 * Real.log (2 * N) := by ring
    linarith
  have hPu : Cube.plaqsY N (Finset.univ : Finset (Cube.CS n' N)) = Finset.univ :=
    Finset.eq_univ_of_forall (fun u => plaqsY_univ hN0 hd u)
  set b := stdOrthonormalBasis ℝ Lg.𝔤 with hb
  have key : ∀ a' : Fin (Module.finrank ℝ Lg.𝔤),
      ∑ u ∈ Cube.plaqsY N (Ball N 1 c0),
        (Cube.dT (fun l => inner ℝ (x1 l) (b a')) u + Cube.dT (asharp N (fun b' => inner ℝ (a b') (b a'))) u) ^ 2 ≤
      810000 * (2 * κ) ^ 4 * W ^ 3 * M ^ 2 := by
    intro a'
    have he : ‖b a'‖ = 1 := b.orthonormal.1 a'
    refine hflat n' N hN2 hd h4 R hR hRN (2 * κ) (by linarith) c0 r hr hbig (mP R m)
      (mP_symm R m hm.symm) (fun u v h => mP_range R m hR2 u v h) ?_ ?_
      (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) (by have : 0 < Lg.ρ := by linarith
                                             positivity)
      (fun l => hfb_scalar Lg E E3 hρ N hN0 hd (b a') he l)
      (fun b' => inner ℝ (a b') (b a')) (fun l => inner ℝ (x1 l) (b a')) (XSL_comp Lg x1 hx1.1 (b a'))
      ?_ M Pφ hM hP (hA (b a') he) (hφ (b a') he) W hWC hout
    · intro F
      rw [hPu]; exact (scalar_form_bounds Lg E κ R Wa m hm hWa1 hWa hn' (b a') he F).1
    · intro F
      rw [hPu]; exact (scalar_form_bounds Lg E κ R Wa m hm hWa1 hWa hn' (b a') he F).2
    · intro y hy
      have h := x1_colour Lg R m hm.symm N (Ball N r c0) (asharpL Lg N a) x1 hx1 (b a') he y hy
      rw [hPu, asharpL_inner] at *
      exact h
  have hsum : ∑ u ∈ Cube.plaqsY N (Ball N 1 c0), ‖Ext.L0 Lg (1 : Conf n' G) (x1 + asharpL Lg N a) u.1 u.2‖ ^ 2 =
      ∑ a' : Fin (Module.finrank ℝ Lg.𝔤), ∑ u ∈ Cube.plaqsY N (Ball N 1 c0),
        (Cube.dT (fun l => inner ℝ (x1 l) (b a')) u +
          Cube.dT (asharp N (fun b' => inner ℝ (a b') (b a'))) u) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have := b.sum_sq_norm_inner_right (Ext.L0 Lg (1 : Conf n' G) (x1 + asharpL Lg N a) u.1 u.2)
    rw [← this]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm, inner_L0_one]
    have e1 : (fun l : Link n' => inner ℝ ((x1 + (asharpL Lg N a : Link n' → Lg.𝔤)) l) (b a')) =
        fun l : Link n' => inner ℝ (x1 l) (b a') + asharp N (fun b' => inner ℝ (a b') (b a')) l := by
      funext l
      have := congrFun (asharpL_inner Lg N a (b a')) l
      simp only [Pi.add_apply, inner_add_left]
      rw [this]
    rw [e1]
    unfold Cube.dT
    ring
  rw [hsum]
  calc _ ≤ ∑ a' : Fin (Module.finrank ℝ Lg.𝔤), (810000 * (2 * κ) ^ 4 * W ^ 3 * M ^ 2) :=
        Finset.sum_le_sum fun a' _ => key a'
    _ = _ := by simp

end Blk
end Lat3
end UVLean
