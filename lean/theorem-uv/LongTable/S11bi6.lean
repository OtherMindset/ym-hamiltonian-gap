/- Reply 29, B3 complete (ℓ² form for `x^♭`). No `sorry`. -/
import LongTable.S11bi5

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- **B3.** Statement: see `B3_final`; here the bounds on `nx1 x`, `nx1 a^♯` and the differences of the cell problems are
derived from the `ℓ²` bound `x_l2`, with `X2 = CzU · Mk · 3|Bx| (3 Zc g⁻¹ Fm)²`, `Zc ≥ |fsS N c' (r+2)|`, and `Sx = 4 X2`.
The packaged facts used are `hpsd`, `hCoerU`, `hUp`. -/
theorem B3_complete (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N → R + 2 ≤ N →
    (∀ i, R + 2 ≤ n' i / 2) →
    ∀ (κ : ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ), KernelOK κ R m →
    ∀ (Wa : ℕ), 1 ≤ Wa → 24 * κ ^ 2 * R * Cov.cR R ≤ Wa → (∀ i, Wa + R + 1 ≤ n' i) →
    ∀ (c0 : Cube.CS n' N) (r0 r : ℕ), 3 ≤ r0 → r = r0 + 2 → (∀ i, 2 * ((r + 1) * N) ≤ n' i) →
    (∀ i, 2 * (r + 8) < n' i / N) →
    ∀ (Mk : ℝ), (∀ I J d, |m I J d| ≤ Mk) →
    ∀ (V : Conf (cn n' N) G) (g : ℝ), 0 < g →
    ∀ (xs : Cube.CS n' N → Link n' → Lg.𝔤),
    (∀ c', Cube.cdc c' c0 ≤ 2 → DirStat Lg R m g (Ucfg N (1 : Link n' → G) V) N (Ball N r c') (xs c')) →
    ∀ (s0 : ℝ), 0 ≤ s0 →
    (∀ c : Cube.CS n' N, Cube.cdc c c0 ≤ r + 8 → ∀ I : Fin 3, Lg.dist1 (hol V c I) ≤ s0) →
    ∀ (Fm : ℝ), 0 ≤ Fm → (∀ p ∈ cpS N c0 (r + 4), ‖Fhol Lg (hol V p.1 p.2)‖ ≤ Fm) →
    ∀ (s : ℝ), 2 * (2 * ((r + 8 : ℕ) : ℝ)) * s0 ≤ s → s ≤ 1 / 400 →
    ∀ (B ε : ℝ), 0 ≤ B → 0 ≤ ε → g⁻¹ * ((16 * E.C + 2 * E.C * (Real.pi * Lg.ρ / 2)) * s ^ 2) ≤ ε →
    (g⁻¹ * Fm + g⁻¹ * ((16 * E.C + 2 * E.C * (Real.pi * Lg.ρ / 2) + 2 * E.C * (Real.pi * Lg.ρ / 2)) * s ^ 2)) /
        Real.sqrt N ≤ B →
    ∀ (Cz : ℝ), 0 < Cz →
    (∀ w : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → w l = 0) →
      ∑ l, ‖w l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m (1 : Conf n' G) w w) →
    ∀ W : ℝ, 0 < W → C1 * κ ^ 2 * Real.log (2 * N) ≤ W →
    (2 * (r : ℝ) + 7) ^ 3 * (3 * ((N : ℝ) + 1) ^ 3) *
        (4 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * (4 * B + Real.sqrt N * B) + Real.sqrt N * B) ^ 2 *
          Real.exp (-(2 * ((r : ℝ) - 1) / W)) ≤ W ^ 3 * B ^ 2 →
    ∀ (CzU Zc : ℝ), 0 < CzU → (∀ c', Cube.cdc c' c0 ≤ 2 → ((fsS N c' (r + 2)).card : ℝ) ≤ Zc) →
    (∀ a, 0 ≤ Ext.qb Lg R m (Ext.T0 Lg (Ucfg N (1 : Link n' → G) V)) a a) →
    (∀ w : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → w l = 0) →
      ∑ l, ‖w l‖ ^ 2 ≤ CzU * Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) w w) →
    ∀ K : ℝ, 1 ≤ K → E.C ≤ K → Cz ≤ K → Mk ≤ K → ((Cube7.Bx R).card : ℝ) ≤ K → (R : ℝ) ≤ K →
      ((flS N c0 r).card : ℝ) *
        (CzU * (Mk * (3 * (Cube7.Bx R).card * (Zc * 3 * (g⁻¹ * Fm)) * (Zc * 3 * (g⁻¹ * Fm))))) ≤ K ^ 2 →
      ((flS N c0 (r + 5)).card : ℝ) * (g⁻¹ * (Real.pi * Lg.ρ / 2 * s)) ≤ K →
      ((fsS N c0 (r + 1)).card : ℝ) ≤ K → ((flS N c0 (r + 5)).card : ℝ) ≤ K →
      ((plaqsY N (Ball N 1 c0)).card : ℝ) ≤ K →
    8 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
      (432 * Mk * (Cube7.Bx R).card * E.C * (s + 3 * R * s)) ^ 2 * (3 * (2 * ((R : ℝ) + 2) + 1) ^ 3) ^ 2 ≤ 1 / 2 →
    ∀ (Cup : ℝ), 0 ≤ Cup →
    (∀ y, Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) y y ≤ Cup * ∑ l, ‖y l‖ ^ 2) →
    ∑ u ∈ plaqsY N (Ball N 1 c0), ‖Ext.Lc Lg g (Ucfg N (1 : Link n' → G) V) (xflat Lg N xs) u.1 u.2‖ ^ 2 ≤
      2 * (2 * (Module.finrank ℝ Lg.𝔤 * (810000 * (2 * κ) ^ 4 * W ^ 3 * B ^ 2)) +
        4 * 10 ^ 10 * K ^ 16 * (s + ε) ^ 2) +
      32 * (plaqsY N (Ball N 1 c0)).card *
        (4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
          (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
          (Real.exp (2 * 2 / W) * Real.exp (-2 * ((r0 : ℝ) - 1) / W)) *
          (Cup ^ 2 * (4 * (CzU * (Mk * (3 * (Cube7.Bx R).card * (Zc * 3 * (g⁻¹ * Fm)) * (Zc * 3 * (g⁻¹ * Fm)))))))) := by
  obtain ⟨C1, hC1, H⟩ := B3_final Lg E E3 hρ
  refine ⟨C1, hC1, ?_⟩
  intro n' _ N _ hN2 hd h4 R hR hRN hRN2 hn2 κ m hm Wa hWa1 hWa hn' c0 r0 r hr0 hrr hbig hbox Mk hMk V g hg xs hxs
    s0 hs00 hsmall Fm hFm0 hF s hss hsle B ε hB0 hε0 hεd hBd Cz hCz hCoer W hWpos hW hout CzU Zc hCzU hZc hpsd hCoerU
    K hK hCK hCzK hMkK hBxK hRK hXK hAK hZK hSK hPK hB2s Cup hCup hUp
  have hN0 : 0 < N := by omega
  have h2 : ∀ i, 2 ≤ n' i / N := fun i => by have := h4 i; omega
  have hMk0 : 0 ≤ Mk := (abs_nonneg _).trans (hMk 0 0 0)
  set U : Conf n' G := Ucfg N (1 : Link n' → G) V with hU
  set X2 : ℝ := CzU * (Mk * (3 * (Cube7.Bx R).card * (Zc * 3 * (g⁻¹ * Fm)) * (Zc * 3 * (g⁻¹ * Fm)))) with hX2
  -- the `ℓ²` bound for every cell problem within distance `2`
  have hl2 : ∀ c', Cube.cdc c' c0 ≤ 2 → ∑ l, ‖xs c' l‖ ^ 2 ≤ X2 := by
    intro c' hc'
    have hxl := x_l2 Lg N hN0 hd h2 R (by omega) m Mk hMk r c' V g hg hpsd CzU hCzU hCoerU Fm hFm0
      (fun p hp => hF p (by
        have := (Finset.mem_filter.1 hp).2
        have := Cube.cdc_tri p.1 c' c0
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)) (xs c') (hxs c' hc')
    refine hxl.trans ?_
    have hZ0 : ((fsS N c' (r + 2)).card : ℝ) ≤ Zc := hZc c' hc'
    have hg' : 0 ≤ g⁻¹ * Fm := mul_nonneg (inv_pos.2 hg).le hFm0
    have hS : ((fsS N c' (r + 2)).card : ℝ) * 3 * (g⁻¹ * Fm) ≤ Zc * 3 * (g⁻¹ * Fm) := by gcongr
    have hS0 : 0 ≤ ((fsS N c' (r + 2)).card : ℝ) * 3 * (g⁻¹ * Fm) := by positivity
    have hB0' : (0 : ℝ) ≤ 3 * ((Cube7.Bx R).card : ℝ) := by positivity
    have hZ00 : 0 ≤ Zc := le_trans (Nat.cast_nonneg _) hZ0
    have hz3 : 0 ≤ Zc * 3 * (g⁻¹ * Fm) := mul_nonneg (by positivity) hg'
    rw [hX2]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hMk0) hCzU.le
    gcongr
  have hc00 : Cube.cdc c0 c0 ≤ 2 := by
    unfold Cube.cdc; exact Finset.sup_le fun i _ => by simp [cd]
  have hxK : Ext.nx1 Lg (xs c0) ≤ K :=
    nx1_le_of_l2 Lg (flS N c0 r) (xs c0)
      (fun l hl => by
        by_contra hne
        exact hl (Finset.mem_filter.2 ⟨Finset.mem_univ _, xsupp_cell Lg N hN0 hd r c0 (xs c0) (hxs c0 hc00).1 l hne⟩))
      X2 K (by linarith) (hl2 c0 hc00) hXK
  have hSx : ∀ c', Cube.cdc c' c0 ≤ 2 → ∑ l, ‖(xs c0 - xs c') l‖ ^ 2 ≤ 4 * X2 := by
    intro c' hc'
    have := sq_sub_le Lg (xs c0) (xs c') X2 X2 (hl2 c0 hc00) (hl2 c' hc')
    linarith
  have hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y := fun y => by
    have : Ext.Hb Lg R m U y y = Ext.qb Lg R m (Ext.T0 Lg U) (Ext.L0 Lg U y) (Ext.L0 Lg U y) := by
      unfold Ext.Hb; ring
    rw [this]; exact hpsd _
  -- `nx1 a^♯`
  have hdd : ∀ i, n' i = N * (cn n' N i) := fun i => by
    obtain ⟨k, hk⟩ := hd i
    show n' i = N * (n' i / N)
    rw [hk]; simp [Nat.mul_div_cancel_left _ hN0]
  have hpos : ∀ i, 0 < cn n' N i := fun i => by show 0 < n' i / N; have := hbox i; omega
  set ρ : ℕ := r + 8 with hρdef
  set kb := Cube7.kbox V (boxO N c0 ρ) (2 * ρ) with hkb
  have hVb := box_small Lg E N V c0 ρ hbox s0 hs00 hsmall
  have hVb' : ∀ b ∈ boxLinks N c0 ρ, Lg.dist1 (gact kb V b) ≤ s := fun b hb => (hVb b hb).trans hss
  have hs0' : 0 ≤ s := by
    have : 0 ≤ 2 * (2 * ((r + 8 : ℕ) : ℝ)) * s0 := by positivity
    linarith
  have hAK' : Ext.nx1 Lg (asharpL Lg N (aBox Lg g (gact kb V) (cbS N c0 (r + 5))) : Link n' → Lg.𝔤) ≤ K :=
    (nx1_asharp_le Lg N g hg (gact kb V) (cbS N c0 (r + 5)) s hs0' hsle
      (fun b hb => hVb' b (G_BsBd c0 r b hb)) (flS N c0 (r + 5)) (fun l _ hb => G_Ga c0 r l hb)).trans hAK
  exact H n' N hN2 hd h4 R hR hRN hRN2 hn2 κ m hm Wa hWa1 hWa hn' c0 r0 r hr0 hrr hbig hbox Mk hMk V g hg xs hxs
    s0 hs00 hsmall Fm hF s hss hsle B ε hB0 hε0 hεd hBd Cz hCz hCoer W hWpos hW hout K hK hCK hCzK hMkK hBxK hRK
    hxK hAK' hZK hSK hPK hB2s Cup hCup hP hUp (4 * X2) hSx

end Blk
end Lat3
end UVLean
