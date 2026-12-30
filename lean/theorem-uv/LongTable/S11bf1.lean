/- Reply 29, B3 in the box gauge: `B3_stage1` with the concrete sets of `S11be5`. The configuration `Vb` is
small (`dist1 ≤ s`) on the coarse links of the box of radius `r+8` around `c0`. No `sorry`. -/
import LongTable.S11be6

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem R_succ_le (R N : ℕ) (hR : 1 ≤ R) (hRN : R ^ 4 ≤ N) (hN : 2 ≤ N) : R + 1 ≤ N := by
  rcases Nat.lt_or_ge R 2 with h | h
  · have : R = 1 := by omega
    subst this; omega
  · have h8 : 8 ≤ R * R * R := by nlinarith
    have : R ^ 4 = R * (R * R * R) := by ring
    nlinarith

theorem B3_box (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N →
    ∀ (κ : ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ), KernelOK κ R m →
    ∀ (Wa : ℕ), 1 ≤ Wa → 24 * κ ^ 2 * R * Cov.cR R ≤ Wa → (∀ i, Wa + R + 1 ≤ n' i) →
    (∀ i, R ≤ n' i / 2) →
    ∀ (c0 : Cube.CS n' N) (r : ℕ), 3 ≤ r → (∀ i, 2 * ((r + 1) * N) ≤ n' i) →
    ∀ (Mk : ℝ), (∀ I J d, |m I J d| ≤ Mk) →
    ∀ (Vb : Conf (cn n' N) G) (g : ℝ), 0 < g →
    ∀ (x : Link n' → Lg.𝔤), DirStat Lg R m g (Ucfg N (1 : Link n' → G) Vb) N (Ball N r c0) x →
    ∀ (s : ℝ), 0 ≤ s → s ≤ 1 / 400 →
    (∀ b ∈ boxLinks N c0 (r + 8), Lg.dist1 (Vb b) ≤ s) →
    ∀ (Fm : ℝ), (∀ p ∈ cpS N c0 (r + 4), ‖Fhol Lg (hol Vb p.1 p.2)‖ ≤ Fm) →
    ∀ (B ε : ℝ), 0 ≤ B → 0 ≤ ε → g⁻¹ * ((16 * E.C + 2 * E.C * (Real.pi * Lg.ρ / 2)) * s ^ 2) ≤ ε →
    (g⁻¹ * Fm + g⁻¹ * ((16 * E.C + 2 * E.C * (Real.pi * Lg.ρ / 2) + 2 * E.C * (Real.pi * Lg.ρ / 2)) * s ^ 2)) /
        Real.sqrt N ≤ B →
    ∀ (Cz : ℝ), 0 < Cz →
    (∀ w : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → w l = 0) →
      ∑ l, ‖w l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m (1 : Conf n' G) w w) →
    ∀ W : ℝ, C1 * κ ^ 2 * Real.log (2 * N) ≤ W →
    (2 * (r : ℝ) + 7) ^ 3 * (3 * ((N : ℝ) + 1) ^ 3) *
        (4 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * (4 * B + Real.sqrt N * B) + Real.sqrt N * B) ^ 2 *
          Real.exp (-(2 * ((r : ℝ) - 1) / W)) ≤ W ^ 3 * B ^ 2 →
    ∑ u ∈ plaqsY N (Ball N 1 c0), ‖Ext.Lc Lg g (Ucfg N (1 : Link n' → G) Vb) x u.1 u.2‖ ^ 2 ≤
      2 * (Module.finrank ℝ Lg.𝔤 * (810000 * (2 * κ) ^ 4 * W ^ 3 * B ^ 2)) +
      8 * ((6 * E.C * s * Ext.nx1 Lg x) ^ 2 +
        48 * ((Cz * (432 * Mk * (Cube7.Bx R).card * E.C * (s + 3 * R * s) *
          (Ext.nx1 Lg x + Ext.nx1 Lg (asharpL Lg N (aBox Lg g Vb (cbS N c0 (r + 5))) : Link n' → Lg.𝔤)) +
          108 * Mk * (Cube7.Bx R).card * (fsS N c0 (r + 1)).card * ε)) ^ 2 * (flS N c0 (r + 5)).card) +
        (6 * E.C * s * Ext.nx1 Lg (asharpL Lg N (aBox Lg g Vb (cbS N c0 (r + 5))) : Link n' → Lg.𝔤)) ^ 2 +
        ((plaqsY N (Ball N 1 c0)).card * ε ^ 2)) := by
  obtain ⟨C1, hC1, hS⟩ := B3_stage1 Lg E E3 hρ
  refine ⟨C1, hC1, ?_⟩
  intro n' _ N _ hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' hR2 c0 r hr hbig Mk hMk Vb g hg x hx s hs0 hs hVb
    Fm hF B ε hB0 hε0 hεd hBd Cz hCz hCoer W hW hout
  have hN0 : 0 < N := by omega
  have h2 : ∀ i, 2 ≤ n' i / N := fun i => by have := h4 i; omega
  have hRN' : R + 1 ≤ N := R_succ_le R N hR hRN hN2
  refine hS n' N hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' hR2 c0 r hr hbig Mk hMk Vb g hg x hx
    (cbS N c0 (r + 5)) s hs0 hs ?_ (boxLinks N c0 (r + 8)) hVb (flS N c0 (r + 5)) (flS N c0 r) ?_ ?_ ?_ ?_
    (fsS N c0 (r + 1)) ?_ ?_ ?_ (cpS N c0 (r + 4)) ?_ ?_ ?_ B ε hB0 hε0 hεd ?_ Cz hCz hCoer W hW hout
  · intro b hb; exact hVb b (G_BsBd c0 r b hb)
  · intro l hl
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by have := (Finset.mem_filter.1 hl).2; omega⟩
  · intro y hy l hl
    exact G_sup0 hN0 hd c0 r y hy.2 l hl
  · intro l hl e he ν _
    exact G_Gg hN0 hd h2 R hRN' c0 r l hl e he ν
  · intro l _ hb
    exact G_Ga c0 r l hb
  · intro l hl δ hδ
    exact G_Zs hN0 hd h2 R hRN' c0 r l hl δ hδ
  · intro u hu
    exact G_YZs hN0 hd h4 c0 r (by omega) u hu
  · intro z hz I _
    exact G_Gz h2 c0 r z hz I
  · intro q hq u hu hf
    exact G_P1 hN0 hd h4 c0 q r hq u hu
  · intro q hq y
    exact G_P2 h2 c0 q r hq y
  · intro p hp
    exact G_P3 h2 c0 r p hp
  · intro p hp
    refine le_trans ?_ hBd
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have := hF p hp
    have hg' : 0 ≤ g⁻¹ := (inv_pos.2 hg).le
    nlinarith [mul_le_mul_of_nonneg_left this hg']

end Blk
end Lat3
end UVLean
