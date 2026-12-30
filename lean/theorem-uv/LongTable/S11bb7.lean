/- Reply 28 (B3 lift), step 7: the lift in abstract form. For a fine configuration `U`, `x` Dirichlet
stationary on `B_r(c₀)`, `A = a^♯` and `x¹` the `Estat` solution at `V = 1`:
`Σ_{u ∈ plaqsY(B_1(c₀))} ‖L_u(x;U)‖² ≤ 2·dim·810000(2κ)⁴W³M² + 8(error terms)`.  No `sorry`. -/
import LongTable.S11bb6

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem L0_sub (Lg : LieData G) {n' : Tor} (v : Conf n' G) (x y : Link n' → Lg.𝔤) :
    Ext.L0 Lg v (x - y) = Ext.L0 Lg v x - Ext.L0 Lg v y := by
  funext z I
  simp only [Ext.L0, Pi.sub_apply, map_sub]
  abel

theorem sum_Y_le {n' : Tor} [∀ i, NeZero (n' i)] (Y : Finset (Site n' × Fin 3)) (g : Site n' × Fin 3 → ℝ)
    (hg : ∀ u, 0 ≤ g u) : ∑ u ∈ Y, g u ≤ ∑ z : Site n', ∑ I : Fin 3, g (z, I) := by
  calc ∑ u ∈ Y, g u ≤ ∑ u, g u := Finset.sum_le_univ_sum_of_nonneg hg
    _ = _ := Fintype.sum_prod_type _

theorem hcoer_pos (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (N : ℕ) (S : Finset (Cube.CS n' N)) (Cz : ℝ) (hCz : 0 < Cz)
    (hCoer : ∀ w : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → w l = 0) →
      ∑ l, ‖w l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m (1 : Conf n' G) w w) :
    ∀ y, XSL Lg N S y → y ≠ 0 → 0 < Ext.Hb Lg R m (1 : Conf n' G) y y := by
  intro y hy hne
  have h := hCoer y hy.1
  have hpos : 0 < ∑ l, ‖y l‖ ^ 2 := by
    obtain ⟨l, hl⟩ : ∃ l, y l ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (funext hcon)
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨l, Finset.mem_univ _, ?_⟩
    positivity
  by_contra hle
  push Not at hle
  nlinarith

theorem B3_lift_abs (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N →
    ∀ (κ : ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ), KernelOK κ R m →
    ∀ (Wa : ℕ), 1 ≤ Wa → 24 * κ ^ 2 * R * Cov.cR R ≤ Wa → (∀ i, Wa + R + 1 ≤ n' i) →
    (∀ i, R ≤ n' i / 2) →
    ∀ (c0 : Cube.CS n' N) (r : ℕ), 3 ≤ r → (∀ i, 2 * ((r + 1) * N) ≤ n' i) →
    ∀ (Mk : ℝ), (∀ I J d, |m I J d| ≤ Mk) →
    ∀ (U : Conf n' G) (g : ℝ) (x : Link n' → Lg.𝔤), DirStat Lg R m g U N (Ball N r c0) x →
    ∀ (a : Link (cn n' N) → Lg.𝔤) (Sup : Finset (Link n')) (t : ℝ), 0 ≤ t →
    (∀ l ∈ Sup, ∀ e ∈ Cube7.Bx (R + 1), ∀ ν, Lg.dist1 (U (l.1 + dsp n' e, ν)) ≤ t) →
    (∀ y, XSL Lg N (Ball N r c0) y → ∀ l, l ∉ Sup → y l = 0) →
    (∀ l, l ∉ Sup → asharpL Lg N a l = 0) →
    ∀ (P : Finset (Site n' × Fin 3)) (ε : ℝ), 0 ≤ ε →
    (∀ z I, ‖Ext.L0 Lg U (asharpL Lg N a) z I - Ext.phiC Lg g U z I‖ ≤ if (z, I) ∈ P then ε else 0) →
    ∀ (Cz : ℝ), 0 < Cz →
    (∀ w : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → w l = 0) →
      ∑ l, ‖w l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m (1 : Conf n' G) w w) →
    ∀ M Pφ : ℝ, 0 ≤ M → 0 ≤ Pφ →
    (∀ e : Lg.𝔤, ‖e‖ = 1 → ∀ q, Cube.cdc q c0 ≤ r + 3 →
      ∑ u ∈ plaqsOf N q, Cube.dT (Atil N (fun b => inner ℝ (a b) e)) u ^ 2 ≤ 12 * M ^ 2) →
    (∀ e : Lg.𝔤, ‖e‖ = 1 → ∀ q, Cube.cdc q c0 ≤ r + 3 → ∀ u ∈ plaqsOf N q,
      |Cube.dT (asharp N (fun b => inner ℝ (a b) e)) u| ≤ Pφ) →
    ∀ W : ℝ, C1 * κ ^ 2 * Real.log (2 * N) ≤ W →
    (2 * (r : ℝ) + 7) ^ 3 * (3 * ((N : ℝ) + 1) ^ 3) *
        (4 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * (4 * M + Pφ) + Pφ) ^ 2 * Real.exp (-(2 * ((r : ℝ) - 1) / W)) ≤
      W ^ 3 * M ^ 2 →
    ∑ u ∈ plaqsY N (Ball N 1 c0), ‖Ext.Lc Lg g U x u.1 u.2‖ ^ 2 ≤
      2 * (Module.finrank ℝ Lg.𝔤 * (810000 * (2 * κ) ^ 4 * W ^ 3 * M ^ 2)) +
      8 * ((6 * E.C * t * Ext.nx1 Lg x) ^ 2 +
        48 * ((Cz * (432 * Mk * (Cube7.Bx R).card * E.C * (t + 3 * R * t) *
          (Ext.nx1 Lg x + Ext.nx1 Lg (asharpL Lg N a : Link n' → Lg.𝔤)) +
          36 * Mk * (Cube7.Bx R).card * P.card * ε)) ^ 2 * Sup.card) +
        (6 * E.C * t * Ext.nx1 Lg (asharpL Lg N a : Link n' → Lg.𝔤)) ^ 2 + (P.card * ε) ^ 2) := by
  obtain ⟨C1, hC1, hfp⟩ := flat_part Lg E E3 hρ
  refine ⟨C1, hC1, ?_⟩
  intro n' _ N _ hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' hR2 c0 r hr hbig Mk hMk U g x hx a Sup t ht hgood
    hsup hAsup P ε hε hΔ Cz hCz hCoer M Pφ hM hP hA hφ W hW hout
  set A : Link n' → Lg.𝔤 := asharpL Lg N a with hAdef
  obtain ⟨x1, hx1⟩ := Estat_exists Lg R m (1 : Conf n' G) N (Ball N r c0) (hcoer_pos Lg R m N _ Cz hCz hCoer) A
  have hflat := hfp n' N hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' hR2 c0 r hr hbig a x1 hx1 M Pφ hM hP hA hφ W hW hout
  have hDl := D_l2 Lg E R m Mk hMk U g N (Ball N r c0) Sup t ht hgood hsup x x1 A hx hx1 hAsup P ε hε hΔ Cz hCz hCoer
  have hsx : ∀ l, l ∉ Sup → x l = 0 := hsup x hx.1
  have hv1 := hv_of_good Lg Sup U R t hgood x hsx
  have hv2 := hv_of_good Lg Sup U R t hgood A hAsup
  have sa := Ext.S1_L0_diff Lg E U x t ht hv1
  have sc := Ext.S1_L0_diff Lg E U A t ht hv2
  -- the four error sums
  set aF : Site n' → Fin 3 → Lg.𝔤 := Ext.L0 Lg U x - Ext.L0 Lg 1 x with haF
  set cF : Site n' → Fin 3 → Lg.𝔤 := Ext.L0 Lg U A - Ext.L0 Lg 1 A with hcF
  set dF : Site n' → Fin 3 → Lg.𝔤 := fun z I => Ext.phiC Lg g U z I - Ext.L0 Lg U A z I with hdF
  have hS1a0 : 0 ≤ Ext.S1 Lg aF := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hS1c0 : 0 ≤ Ext.S1 Lg cF := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have SA : ∑ z : Site n', ∑ I : Fin 3, ‖aF z I‖ ^ 2 ≤ (6 * E.C * t * Ext.nx1 Lg x) ^ 2 :=
    (l2_le_l1 Lg aF).trans (pow_le_pow_left₀ hS1a0 sa 2)
  have SC : ∑ z : Site n', ∑ I : Fin 3, ‖cF z I‖ ^ 2 ≤ (6 * E.C * t * Ext.nx1 Lg A) ^ 2 :=
    (l2_le_l1 Lg cF).trans (pow_le_pow_left₀ hS1c0 sc 2)
  have hdF' : ∀ z I, ‖dF z I‖ ≤ if (z, I) ∈ P then ε else 0 := by
    intro z I
    rw [hdF]; dsimp only
    rw [norm_sub_rev]; exact hΔ z I
  have hS1d := S1_le_card Lg P ε hε dF hdF'
  have hS1d0 : 0 ≤ Ext.S1 Lg dF := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have SD : ∑ z : Site n', ∑ I : Fin 3, ‖dF z I‖ ^ 2 ≤ (P.card * ε) ^ 2 :=
    (l2_le_l1 Lg dF).trans (pow_le_pow_left₀ hS1d0 hS1d 2)
  have SB := L0_one_l2 Lg (x - x1)
  -- pointwise decomposition
  have hpt : ∀ u : Site n' × Fin 3, ‖Ext.Lc Lg g U x u.1 u.2‖ ^ 2 ≤
      2 * ‖Ext.L0 Lg (1 : Conf n' G) (x1 + A) u.1 u.2‖ ^ 2 +
      8 * (‖aF u.1 u.2‖ ^ 2 + ‖Ext.L0 Lg (1 : Conf n' G) (x - x1) u.1 u.2‖ ^ 2 + ‖cF u.1 u.2‖ ^ 2 +
        ‖dF u.1 u.2‖ ^ 2) := by
    intro u
    have hid : Ext.Lc Lg g U x u.1 u.2 = Ext.L0 Lg (1 : Conf n' G) (x1 + A) u.1 u.2 +
        (aF u.1 u.2 + Ext.L0 Lg (1 : Conf n' G) (x - x1) u.1 u.2 + cF u.1 u.2 + dF u.1 u.2) := by
      have e1 : Ext.L0 Lg (1 : Conf n' G) (x1 + A) = Ext.L0 Lg 1 x1 + Ext.L0 Lg 1 A := Ext.L0_add Lg _ _ _
      have e2 := L0_sub Lg (1 : Conf n' G) x x1
      rw [e1, e2]
      simp only [Ext.Lc, haF, hcF, hdF, Pi.add_apply, Pi.sub_apply]
      abel
    rw [hid]
    have h1 := norm_add_sq_le (Ext.L0 Lg (1 : Conf n' G) (x1 + A) u.1 u.2)
      (aF u.1 u.2 + Ext.L0 Lg (1 : Conf n' G) (x - x1) u.1 u.2 + cF u.1 u.2 + dF u.1 u.2)
    have h2 := norm_add4_sq_le (aF u.1 u.2) (Ext.L0 Lg (1 : Conf n' G) (x - x1) u.1 u.2) (cF u.1 u.2) (dF u.1 u.2)
    linarith
  have hnn : ∀ (f : Site n' → Fin 3 → Lg.𝔤) (u : Site n' × Fin 3), 0 ≤ ‖f u.1 u.2‖ ^ 2 := fun f u => sq_nonneg _
  calc ∑ u ∈ plaqsY N (Ball N 1 c0), ‖Ext.Lc Lg g U x u.1 u.2‖ ^ 2
      ≤ ∑ u ∈ plaqsY N (Ball N 1 c0), (2 * ‖Ext.L0 Lg (1 : Conf n' G) (x1 + A) u.1 u.2‖ ^ 2 +
      8 * (‖aF u.1 u.2‖ ^ 2 + ‖Ext.L0 Lg (1 : Conf n' G) (x - x1) u.1 u.2‖ ^ 2 + ‖cF u.1 u.2‖ ^ 2 +
        ‖dF u.1 u.2‖ ^ 2)) := Finset.sum_le_sum fun u _ => hpt u
    _ = 2 * ∑ u ∈ plaqsY N (Ball N 1 c0), ‖Ext.L0 Lg (1 : Conf n' G) (x1 + A) u.1 u.2‖ ^ 2 +
        8 * (∑ u ∈ plaqsY N (Ball N 1 c0), ‖aF u.1 u.2‖ ^ 2 +
          ∑ u ∈ plaqsY N (Ball N 1 c0), ‖Ext.L0 Lg (1 : Conf n' G) (x - x1) u.1 u.2‖ ^ 2 +
          ∑ u ∈ plaqsY N (Ball N 1 c0), ‖cF u.1 u.2‖ ^ 2 + ∑ u ∈ plaqsY N (Ball N 1 c0), ‖dF u.1 u.2‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * (Module.finrank ℝ Lg.𝔤 * (810000 * (2 * κ) ^ 4 * W ^ 3 * M ^ 2)) +
        8 * ((6 * E.C * t * Ext.nx1 Lg x) ^ 2 + 48 * ∑ l, ‖(x - x1) l‖ ^ 2 +
          (6 * E.C * t * Ext.nx1 Lg A) ^ 2 + (P.card * ε) ^ 2) := by
        have ya := (sum_Y_le (plaqsY N (Ball N 1 c0)) (fun u => ‖aF u.1 u.2‖ ^ 2) (hnn aF)).trans SA
        have yb := (sum_Y_le (plaqsY N (Ball N 1 c0)) (fun u => ‖Ext.L0 Lg (1 : Conf n' G) (x - x1) u.1 u.2‖ ^ 2) (hnn _)).trans
          (SB.trans (le_refl _))
        have yc := (sum_Y_le (plaqsY N (Ball N 1 c0)) (fun u => ‖cF u.1 u.2‖ ^ 2) (hnn cF)).trans SC
        have yd := (sum_Y_le (plaqsY N (Ball N 1 c0)) (fun u => ‖dF u.1 u.2‖ ^ 2) (hnn dF)).trans SD
        linarith
    _ ≤ _ := by
        have : 48 * ∑ l, ‖(x - x1) l‖ ^ 2 ≤ 48 * ((Cz * (432 * Mk * (Cube7.Bx R).card * E.C * (t + 3 * R * t) *
          (Ext.nx1 Lg x + Ext.nx1 Lg A) + 36 * Mk * (Cube7.Bx R).card * P.card * ε)) ^ 2 * Sup.card) := by
          linarith
        linarith

end Blk
end Lat3
end UVLean
