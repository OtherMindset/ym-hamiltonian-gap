/- Reply 29, B3 stage 1: the lift for `U = Ucfg N 1 Vb`, `a = g⁻¹ Log Vb` on a set `Bs` of coarse links.
All geometry is in the hypotheses `hGg`, `hGa`, `hZs`, `hGz`, `hP1` to `hP3`. No `sorry`. -/
import LongTable.S11bd5
import LongTable.S11bd2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem dT_eq_dC {n' : Tor} (N : ℕ) (hN0 : 0 < N) (b : Link (cn n' N) → ℝ) (c : CS n' N) (I : Fin 3) :
    Cube.dT b (c, I) = Real.sqrt N * Cube.dC (fun p : CS n' N × Fin 3 => b p / Real.sqrt N) (c, I) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hN0
  have hs : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  unfold Cube.dT Cube.dC
  simp only [cshift_eq]
  field_simp

theorem B3_stage1 (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N →
    ∀ (κ : ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ), KernelOK κ R m →
    ∀ (Wa : ℕ), 1 ≤ Wa → 24 * κ ^ 2 * R * Cov.cR R ≤ Wa → (∀ i, Wa + R + 1 ≤ n' i) →
    (∀ i, R ≤ n' i / 2) →
    ∀ (c0 : Cube.CS n' N) (r : ℕ), 3 ≤ r → (∀ i, 2 * ((r + 1) * N) ≤ n' i) →
    ∀ (Mk : ℝ), (∀ I J d, |m I J d| ≤ Mk) →
    ∀ (Vb : Conf (cn n' N) G) (g : ℝ), 0 < g →
    ∀ (x : Link n' → Lg.𝔤), DirStat Lg R m g (Ucfg N (1 : Link n' → G) Vb) N (Ball N r c0) x →
    ∀ (Bs : Finset (Link (cn n' N))) (s : ℝ), 0 ≤ s → s ≤ 1 / 400 →
    (∀ b ∈ Bs, Lg.dist1 (Vb b) ≤ s) →
    ∀ (Bd : Finset (Link (cn n' N))), (∀ b ∈ Bd, Lg.dist1 (Vb b) ≤ s) →
    ∀ (Sup Sup₀ : Finset (Link n')), Sup₀ ⊆ Sup →
    (∀ y, XSL Lg N (Ball N r c0) y → ∀ l, l ∉ Sup₀ → y l = 0) →
    (∀ l ∈ Sup, ∀ e ∈ Cube7.Bx (R + 1), ∀ ν, rm N (l.1 + dsp n' e) ν + 1 = N →
      cl N (l.1 + dsp n' e, ν) ∈ Bd) →
    (∀ l : Link n', rm N l.1 l.2 + 1 = N → cl N l ∈ Bs → l ∈ Sup) →
    ∀ (Zs : Finset (Site n')), (∀ l ∈ Sup₀, ∀ δ ∈ Cube7.Bx (R + 1), l.1 + dsp n' δ ∈ Zs) →
    (∀ u ∈ plaqsY N (Ball N 1 c0), u.1 ∈ Zs) →
    (∀ z ∈ Zs, ∀ I, rm N z (planeDirs I).1 + 1 = N ∧ rm N z (planeDirs I).2 + 1 = N →
      (csS N z, (planeDirs I).1) ∈ Bs ∧ (shift (planeDirs I).1 (csS N z), (planeDirs I).2) ∈ Bs ∧
      (shift (planeDirs I).2 (csS N z), (planeDirs I).1) ∈ Bs ∧ (csS N z, (planeDirs I).2) ∈ Bs) →
    ∀ (Pc : Finset (CS n' N × Fin 3)),
    (∀ q, Cube.cdc q c0 ≤ r + 3 → ∀ u ∈ plaqsOf N q,
      rm N u.1 (planeDirs u.2).1 + 1 = N ∧ rm N u.1 (planeDirs u.2).2 + 1 = N → (csS N u.1, u.2) ∈ Pc) →
    (∀ q, Cube.cdc q c0 ≤ r + 3 → ∀ y : Fin 3 × Bool, gf (q, y) ∈ Pc) →
    (∀ p ∈ Pc, (p.1, (planeDirs p.2).1) ∈ Bs ∧ (shift (planeDirs p.2).1 p.1, (planeDirs p.2).2) ∈ Bs ∧
      (shift (planeDirs p.2).2 p.1, (planeDirs p.2).1) ∈ Bs ∧ (p.1, (planeDirs p.2).2) ∈ Bs) →
    ∀ (B ε : ℝ), 0 ≤ B → 0 ≤ ε → g⁻¹ * ((16 * E.C + 2 * E.C * (Real.pi * Lg.ρ / 2)) * s ^ 2) ≤ ε →
    (∀ p ∈ Pc, (g⁻¹ * ‖Fhol Lg (hol Vb p.1 p.2)‖ +
        g⁻¹ * ((16 * E.C + 2 * E.C * (Real.pi * Lg.ρ / 2) + 2 * E.C * (Real.pi * Lg.ρ / 2)) * s ^ 2)) /
        Real.sqrt N ≤ B) →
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
          (Ext.nx1 Lg x + Ext.nx1 Lg (asharpL Lg N (aBox Lg g Vb Bs) : Link n' → Lg.𝔤)) +
          108 * Mk * (Cube7.Bx R).card * Zs.card * ε)) ^ 2 * Sup.card) +
        (6 * E.C * s * Ext.nx1 Lg (asharpL Lg N (aBox Lg g Vb Bs) : Link n' → Lg.𝔤)) ^ 2 +
        ((plaqsY N (Ball N 1 c0)).card * ε ^ 2)) := by
  obtain ⟨C1, hC1, hL⟩ := B3_lift_abs3 Lg E E3 hρ
  obtain ⟨C0c, hC0c, hcell⟩ := cell_curl_le
  refine ⟨C1, hC1, ?_⟩
  intro n' _ N _ hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' hR2 c0 r hr hbig Mk hMk Vb g hg x hx Bs s hs0 hs hBs Bd hBdd
    Sup Sup₀ hS0 hsup0 hGg hGa Zs hZs hYZs hGz Pc hP1 hP2 hP3 B ε hB0 hε0 hεd hBd Cz hCz hCoer W hW hout
  have hN0 : 0 < N := by omega
  have hh : ∀ i, n' i = N * cn n' N i := fun i => by
    obtain ⟨k, hk⟩ := hd i
    show n' i = N * (n' i / N)
    rw [hk]; simp [Nat.mul_div_cancel_left _ hN0]
  have hnpos : ∀ i, 0 < cn n' N i := fun i => by
    have := h4 i; show 0 < n' i / N; omega
  set a := aBox Lg g Vb Bs with ha
  have hsq : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  refine hL n' N hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' hR2 c0 r hr hbig Mk hMk (Ucfg N (1 : Link n' → G) Vb) g x hx
    a Sup s hs0 ?_ Sup₀ hS0 hsup0 ?_ Zs hZs hYZs ε hε0 ?_ Cz hCz hCoer B (Real.sqrt N * B) hB0 (mul_nonneg hsq hB0)
    ?_ ?_ W hW hout
  · -- hgood
    intro l hl e he ν
    rw [Ucfg_one]
    by_cases hc : rm N (l.1 + dsp n' e) ν + 1 = N
    · rw [if_pos hc]; exact hBdd _ (hGg l hl e he ν hc)
    · rw [if_neg hc, Lg.dist1_one]; exact hs0
  · -- support of a♯
    intro l hl
    unfold asharpL
    by_cases hc : rm N l.1 l.2 + 1 = N
    · rw [if_pos hc]
      have : cl N l ∉ Bs := fun hb => hl (hGa l hc hb)
      simp [ha, aBox, this]
    · rw [if_neg hc]
  · -- hΔ
    intro z hz I
    refine (eps_far Lg E N hN0 hh hnpos g hg Vb Bs s hs0 hs hBs z I (hGz z hz I)).trans hεd
  · -- hA
    intro e he q hq
    have hunit : ∀ y : Fin 3 × Bool, |Cube.dC (fun p : CS n' N × Fin 3 => inner ℝ (a p) e / Real.sqrt N)
        (gf (q, y))| ≤ B := by
      intro y
      have hp := hP2 q hq y
      obtain ⟨b1, b2, b3, b4⟩ := hP3 _ hp
      have := dC_aBox_le Lg E N g hg Vb Bs s hs0 hs hBs (gf (q, y)).1 (gf (q, y)).2 b1 b2 b3 b4 e he
      exact this.trans (hBd _ hp)
    exact hcell n' N hN2 hd h4 q (fun p : CS n' N × Fin 3 => inner ℝ (a p) e) B hunit
  · -- hφ
    intro e he q hq u hu
    rw [dT_asharp N hN0 hh hnpos]
    by_cases hc : rm N u.1 (planeDirs u.2).1 + 1 = N ∧ rm N u.1 (planeDirs u.2).2 + 1 = N
    · rw [if_pos hc]
      have hp := hP1 q hq u hu hc
      obtain ⟨b1, b2, b3, b4⟩ := hP3 _ hp
      have := dC_aBox_le Lg E N g hg Vb Bs s hs0 hs hBs (csS N u.1) u.2 b1 b2 b3 b4 e he
      have h2 := hBd _ hp
      rw [dT_eq_dC N hN0, abs_mul, abs_of_nonneg hsq]
      exact mul_le_mul_of_nonneg_left (this.trans h2) hsq
    · rw [if_neg hc, abs_zero]; exact mul_nonneg hsq hB0

end Blk
end Lat3
end UVLean
