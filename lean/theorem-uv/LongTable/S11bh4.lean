/- Reply 29, B3 in the ℓ² form for `x^♭`. No `sorry`. Full statement of the result is in the docstring of `B3_final`. -/
import LongTable.S11bh3

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- **B3 (ℓ² form for `x^♭`).** Let `V` be a coarse configuration whose plaquette holonomies are within `s0` of `1`
for the cells within `r+8` of `c0` (`r = r₀+2`), and `xs c'` the Dirichlet minimisers on `B_r(c')` for the cells `c'` within
`2` of `c0`. Then for `x^♭_l = xs (root cell of l) l` the sum of `‖L_u(x^♭;V)‖²` over the plaquettes of the closed cells
within distance `1` of `c0` is at most `2·(2·dim·810000(2κ)⁴W³B² + 4·10¹⁰K¹⁶(s+ε)²) + 32·|plaqs|·Δ`, where
`Δ = 4·D·e^{4/W}e^{-2(r₀-1)/W}·Cup²·Sx` is the `B2_cell` error. -/
theorem B3_final (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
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
    ∀ (Fm : ℝ), (∀ p ∈ cpS N c0 (r + 4), ‖Fhol Lg (hol V p.1 p.2)‖ ≤ Fm) →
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
    ∀ K : ℝ, 1 ≤ K → E.C ≤ K → Cz ≤ K → Mk ≤ K → ((Cube7.Bx R).card : ℝ) ≤ K → (R : ℝ) ≤ K →
      Ext.nx1 Lg (xs c0) ≤ K →
      Ext.nx1 Lg (asharpL Lg N (aBox Lg g (gact (Cube7.kbox V (boxO N c0 (r + 8)) (2 * (r + 8))) V)
        (cbS N c0 (r + 5))) : Link n' → Lg.𝔤) ≤ K →
      ((fsS N c0 (r + 1)).card : ℝ) ≤ K → ((flS N c0 (r + 5)).card : ℝ) ≤ K →
      ((plaqsY N (Ball N 1 c0)).card : ℝ) ≤ K →
    8 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
      (432 * Mk * (Cube7.Bx R).card * E.C * (s + 3 * R * s)) ^ 2 * (3 * (2 * ((R : ℝ) + 2) + 1) ^ 3) ^ 2 ≤ 1 / 2 →
    ∀ (Cup : ℝ), 0 ≤ Cup → (∀ y, 0 ≤ Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) y y) →
    (∀ y, Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) y y ≤ Cup * ∑ l, ‖y l‖ ^ 2) →
    ∀ Sx : ℝ, (∀ c', Cube.cdc c' c0 ≤ 2 → ∑ l, ‖(xs c0 - xs c') l‖ ^ 2 ≤ Sx) →
    ∑ u ∈ plaqsY N (Ball N 1 c0), ‖Ext.Lc Lg g (Ucfg N (1 : Link n' → G) V) (xflat Lg N xs) u.1 u.2‖ ^ 2 ≤
      2 * (2 * (Module.finrank ℝ Lg.𝔤 * (810000 * (2 * κ) ^ 4 * W ^ 3 * B ^ 2)) +
        4 * 10 ^ 10 * K ^ 16 * (s + ε) ^ 2) +
      32 * (plaqsY N (Ball N 1 c0)).card *
        (4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
          (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
          (Real.exp (2 * 2 / W) * Real.exp (-2 * ((r0 : ℝ) - 1) / W)) * (Cup ^ 2 * Sx)) := by
  obtain ⟨C1, hC1, hS⟩ := B3_gen Lg E E3 hρ
  obtain ⟨C0, hC0, hB2⟩ := B2_cell Lg E E3 hρ
  refine ⟨max C0 C1, lt_max_of_lt_left hC0, ?_⟩
  intro n' _ N _ hN2 hd h4 R hR hRN hRN2 hn2 κ m hm Wa hWa1 hWa hn' c0 r0 r hr0 hrr hbig hbox Mk hMk V g hg xs hxs
    s0 hs00 hsmall Fm hF s hss hsle B ε hB0 hε0 hεd hBd Cz hCz hCoer W hWpos hW hout K hK hCK hCzK hMkK hBxK hRK hxK
    hAK hZK hSK hPK hB2s Cup hCup hP hUp Sx hSx
  have hN0 : 0 < N := by omega
  have hlog0 : 0 ≤ κ ^ 2 * Real.log (2 * N) := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
    exact mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))
  have hW1 : C1 * κ ^ 2 * Real.log (2 * N) ≤ W := by
    calc C1 * κ ^ 2 * Real.log (2 * N) = C1 * (κ ^ 2 * Real.log (2 * N)) := by ring
      _ ≤ max C0 C1 * (κ ^ 2 * Real.log (2 * N)) := mul_le_mul_of_nonneg_right (le_max_right _ _) hlog0
      _ = max C0 C1 * κ ^ 2 * Real.log (2 * N) := by ring
      _ ≤ W := hW
  have hW0 : C0 * κ ^ 2 * Real.log (2 * N) ≤ W := by
    calc C0 * κ ^ 2 * Real.log (2 * N) = C0 * (κ ^ 2 * Real.log (2 * N)) := by ring
      _ ≤ max C0 C1 * (κ ^ 2 * Real.log (2 * N)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0
      _ = max C0 C1 * κ ^ 2 * Real.log (2 * N) := by ring
      _ ≤ W := hW
  subst hrr
  have hr3 : 3 ≤ r0 + 2 := by omega
  have hMk0 : 0 ≤ Mk := (abs_nonneg _).trans (hMk 0 0 0)
  have hc00 : Cube.cdc c0 c0 ≤ 2 := by
    unfold Cube.cdc
    exact Finset.sup_le fun i _ => by simp [cd]
  have hs0' : 0 ≤ s := by
    have : 0 ≤ 2 * (2 * ((r0 + 2 + 8 : ℕ) : ℝ)) * s0 := by positivity
    linarith
  have hmain := hS n' N hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' (fun i => by have := hn2 i; omega) c0 (r0 + 2)
    hr3 hbig hbox Mk hMk V g hg (xs c0) (hxs c0 hc00) s0 hs00 hsmall Fm hF s hss hsle B ε hB0 hε0 hεd hBd Cz hCz
    hCoer W hW1 hout K hK hCK hCzK hMkK hBxK hRK hxK hAK hZK hSK hPK hMk0
  -- gauge: `k = kbox` of the box of radius `r+8`
  set ρ : ℕ := r0 + 2 + 8 with hρdef
  set kb := Cube7.kbox V (boxO N c0 ρ) (2 * ρ) with hkb
  set kk : Site n' → G := fun z => kb (csS (n := cn n' N) N z) with hkk
  have hdiv : ∀ i, n' i = N * (cn n' N i) := fun i => by
    obtain ⟨k, hk⟩ := hd i
    show n' i = N * (n' i / N)
    rw [hk]; simp [Nat.mul_div_cancel_left _ hN0]
  have hpos : ∀ i, 0 < cn n' N i := fun i => by show 0 < n' i / N; have := hbox i; omega
  haveI : ∀ i, NeZero (cn n' N i) := fun i => ⟨(hpos i).ne'⟩
  have hgauge := Ext.Ucfg_one_gauge (n := cn n' N) (n' := n') N hN0 hdiv hpos kb V
  have hVb := box_small Lg E N V c0 ρ hbox s0 hs00 hsmall
  have hVb' : ∀ b ∈ boxLinks N c0 ρ, Lg.dist1 (gact kb V b) ≤ s := fun b hb => (hVb b hb).trans hss
  have h2 : ∀ i, 2 ≤ n' i / N := fun i => by have := h4 i; omega
  have hgood : ∀ l : Link n', isFree N l → (∀ u, u ∉ Ball N r0 c0 → ¬ linkInClosedCell N u l) →
      ∀ e' ∈ Cube7.Bx (R + 1), ∀ ν, Lg.dist1 (gact kk (Ucfg N (1 : Link n' → G) V) (l.1 + dsp n' e', ν)) ≤ s := by
    intro l _ hl e' he' ν
    rw [← hgauge]
    refine gauge_dist_good Lg N hN0 hd h2 R (by omega) c0 (r0 + 2) (gact kb V) s hs0' hVb' l ?_ e' he' ν
    have hown := own_link N hN0 hd l
    have hmem : csS (n := cn n' N) N l.1 ∈ Ball N r0 c0 := by
      by_contra hn; exact hl _ hn hown
    have := (mem_Ball N r0 c0 _).1 hmem
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  have hΔ : ∀ q : CS n' N, Cube.cdc q c0 ≤ 1 → ∀ l0 : Link n', linkInClosedCell N q l0 →
      ‖(xs c0 - xs (csS (n := cn n' N) N l0.1)) l0‖ ^ 2 ≤
        4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
          (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
          (Real.exp (2 * 2 / W) * Real.exp (-2 * ((r0 : ℝ) - 1) / W)) * (Cup ^ 2 * Sx) := by
    intro q hq l0 hl0
    have hc' := csS_closed N hN0 hd h4 q l0 hl0
    have hcc : Cube.cdc c0 (csS (n := cn n' N) N l0.1) ≤ 2 := by
      rw [Cube.cdc_symm]
      have := Cube.cdc_tri (csS (n := cn n' N) N l0.1) q c0
      omega
    have hc'2 : Cube.cdc (csS (n := cn n' N) N l0.1) c0 ≤ 2 := by rw [Cube.cdc_symm]; exact hcc
    have hb := hB2 n' N hN2 hd h4 R hR hRN hRN2 hn2 κ m hm Wa hWa1 hWa hn' Mk hMk0 hMk (Ucfg N (1 : Link n' → G) V)
      kk s hs0' r0 hr0 c0 (csS (n := cn n' N) N l0.1) hcc hgood hB2s g Cup hCup hP hUp (xs c0)
      (xs (csS (n := cn n' N) N l0.1)) (hxs c0 hc00) (hxs _ hc'2) W hWpos hW0 q hq l0 hl0
    refine hb.trans ?_
    have hD : 0 ≤ 4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
          (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
          (Real.exp (2 * 2 / W) * Real.exp (-2 * ((r0 : ℝ) - 1) / W)) := by
      have : 0 ≤ Lg.ρ := by linarith
      positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSx _ hc'2) (sq_nonneg _)) hD
  have hfl := B3_flat Lg N hN0 hd h4 g (Ucfg N (1 : Link n' → G) V) xs c0 _ hΔ
  linarith

end Blk
end Lat3
end UVLean
