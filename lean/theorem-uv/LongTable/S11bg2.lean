/- Reply 29, B3 for a general configuration `V`: gauge transport with `k = kbox` of the box of radius `r+8`
around `c0` (chosen after `c0`), `B3_box` for `Vb = V^k`, and `err_alg`. The size parameters `K` are explicit.
No `sorry`. -/
import LongTable.S11bg1
import LongTable.S11bf2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem B3_gen (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N →
    ∀ (κ : ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ), KernelOK κ R m →
    ∀ (Wa : ℕ), 1 ≤ Wa → 24 * κ ^ 2 * R * Cov.cR R ≤ Wa → (∀ i, Wa + R + 1 ≤ n' i) →
    (∀ i, R ≤ n' i / 2) →
    ∀ (c0 : Cube.CS n' N) (r : ℕ), 3 ≤ r → (∀ i, 2 * ((r + 1) * N) ≤ n' i) → (∀ i, 2 * (r + 8) < n' i / N) →
    ∀ (Mk : ℝ), (∀ I J d, |m I J d| ≤ Mk) →
    ∀ (V : Conf (cn n' N) G) (g : ℝ), 0 < g →
    ∀ (x : Link n' → Lg.𝔤), DirStat Lg R m g (Ucfg N (1 : Link n' → G) V) N (Ball N r c0) x →
    ∀ (s0 : ℝ), 0 ≤ s0 →
    (∀ c : Cube.CS n' N, Cube.cdc c c0 ≤ r + 8 → ∀ I : Fin 3, Lg.dist1 (hol V c I) ≤ s0) →
    ∀ (Fm : ℝ), (∀ p ∈ cpS N c0 (r + 4), ‖Fhol Lg (hol V p.1 p.2)‖ ≤ Fm) →
    ∀ (s : ℝ), 2 * (2 * ((r + 8 : ℕ) : ℝ)) * s0 ≤ s → s ≤ 1 / 400 →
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
    ∀ K : ℝ, 1 ≤ K → E.C ≤ K → Cz ≤ K → Mk ≤ K → ((Cube7.Bx R).card : ℝ) ≤ K → (R : ℝ) ≤ K →
      Ext.nx1 Lg x ≤ K →
      Ext.nx1 Lg (asharpL Lg N (aBox Lg g (gact (Cube7.kbox V (boxO N c0 (r + 8)) (2 * (r + 8))) V)
        (cbS N c0 (r + 5))) : Link n' → Lg.𝔤) ≤ K →
      ((fsS N c0 (r + 1)).card : ℝ) ≤ K → ((flS N c0 (r + 5)).card : ℝ) ≤ K →
      ((plaqsY N (Ball N 1 c0)).card : ℝ) ≤ K → 0 ≤ Mk →
    ∑ u ∈ plaqsY N (Ball N 1 c0), ‖Ext.Lc Lg g (Ucfg N (1 : Link n' → G) V) x u.1 u.2‖ ^ 2 ≤
      2 * (Module.finrank ℝ Lg.𝔤 * (810000 * (2 * κ) ^ 4 * W ^ 3 * B ^ 2)) +
        4 * 10 ^ 10 * K ^ 16 * (s + ε) ^ 2 := by
  obtain ⟨C1, hC1, hS⟩ := B3_box Lg E E3 hρ
  refine ⟨C1, hC1, ?_⟩
  intro n' _ N _ hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' hR2 c0 r hr hbig hbox Mk hMk V g hg x hx s0 hs00 hsmall Fm hF s hss hsle B ε hB0 hε0 hεd hBd Cz hCz hCoer W hW hout K hK hCK hCzK hMkK hBxK hRK hxK hAK hZK hSK hPK hMk0
  have hN0 : 0 < N := by omega
  set ρ : ℕ := r + 8 with hρdef
  set kb := Cube7.kbox V (boxO N c0 ρ) (2 * ρ) with hkb
  set kk : Site n' → G := fun z => kb (csS (n := cn n' N) N z) with hkk
  have hdiv : ∀ i, n' i = N * (cn n' N i) := fun i => by
    obtain ⟨k, hk⟩ := hd i
    show n' i = N * (n' i / N)
    rw [hk]; simp [Nat.mul_div_cancel_left _ hN0]
  have hpos : ∀ i, 0 < cn n' N i := fun i => by show 0 < n' i / N; have := hbox i; omega
  haveI : ∀ i, NeZero (cn n' N i) := fun i => ⟨(hpos i).ne'⟩
  have hgauge := Ext.Ucfg_one_gauge (n := cn n' N) (n' := n') N hN0 hdiv hpos kb V
  have hx' : DirStat Lg R m g (Ucfg N (1 : Link n' → G) (gact kb V)) N (Ball N r c0) (Ext.xg Lg kk x) := by
    rw [hgauge]; exact DirStat_gauge Lg R m g _ N _ kk x hx
  have hVb := box_small Lg E N V c0 ρ hbox s0 hs00 hsmall
  have hs : 2 * (2 * (ρ : ℝ)) * s0 ≤ s := hss
  have hVb' : ∀ b ∈ boxLinks N c0 ρ, Lg.dist1 (gact kb V b) ≤ s := fun b hb => (hVb b hb).trans hs
  have hFb : ∀ p ∈ cpS N c0 (r + 4), ‖Fhol Lg (hol (gact kb V) p.1 p.2)‖ ≤ Fm := fun p hp => by
    rw [Fhol_norm_gauge]; exact hF p hp
  have hs0' : 0 ≤ s := by
    have : 0 ≤ 2 * (2 * (ρ : ℝ)) * s0 := by positivity
    linarith
  have key := hS n' N hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' hR2 c0 r hr hbig Mk hMk (gact kb V) g hg
    (Ext.xg Lg kk x) hx' s hs0' hsle hVb' Fm hFb B ε hB0 hε0 hεd hBd Cz hCz hCoer W hW hout
  have hinv : ∑ u ∈ plaqsY N (Ball N 1 c0), ‖Ext.Lc Lg g (Ucfg N (1 : Link n' → G) V) x u.1 u.2‖ ^ 2 =
      ∑ u ∈ plaqsY N (Ball N 1 c0),
        ‖Ext.Lc Lg g (Ucfg N (1 : Link n' → G) (gact kb V)) (Ext.xg Lg kk x) u.1 u.2‖ ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hgauge, Lc_norm_gauge]
  rw [hinv]
  refine key.trans ?_
  have hnx : Ext.nx1 Lg (Ext.xg Lg kk x) = Ext.nx1 Lg x := by
    unfold Ext.nx1; exact Finset.sum_congr rfl fun l _ => Ext.xg_norm Lg kk x l
  rw [hnx]
  have hq := err_alg E.C Cz Mk ((Cube7.Bx R).card : ℝ) (R : ℝ) (Ext.nx1 Lg x)
    (Ext.nx1 Lg (asharpL Lg N (aBox Lg g (gact kb V) (cbS N c0 (r + 5))) : Link n' → Lg.𝔤))
    ((fsS N c0 (r + 1)).card : ℝ) ((flS N c0 (r + 5)).card : ℝ) ((plaqsY N (Ball N 1 c0)).card : ℝ) s ε K hK
    (by linarith [E.C_ge]) hCz.le hMk0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Ext.nx1_nonneg Lg _) (Ext.nx1_nonneg Lg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hs0' hε0 hCK hCzK hMkK hBxK hRK hxK hAK hZK hSK hPK
  linarith

end Blk
end Lat3
end UVLean
