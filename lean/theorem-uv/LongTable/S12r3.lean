/- Reply 33, `inst`, good layer (part 3): `Hpt` for `Ucfg N 1 V_c` from `B3_complete`.  No `sorry`. -/
import LongTable.S12r2

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)

theorem hol_one_triv {n : Tor} [∀ i, NeZero (n i)] (z : Site n) (I : Fin 3) : hol (1 : Conf n G) z I = 1 := by
  simp [hol]

section hp
variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
  (s : ℝ) (Ns : NumS Lg R m N s)

theorem Ucfg_one_one (N : ℕ) {n : Tor} [∀ i, NeZero (n i)] (l : Link n') :
    Ucfg N (1 : Link n' → G) (1 : Conf n G) l = 1 := by
  rw [Ucfg_one]; split_ifs <;> rfl

theorem single_le_sumY {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (a : α) (ha : a ∈ s) :
    f a ≤ ∑ u ∈ s, f u := Finset.single_le_sum (fun u _ => hf u) ha

theorem xfl_eq_xflat {n' : Tor} [∀ i, NeZero (n' i)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U : Conf n' G)
    (N : ℕ) [∀ i, NeZero (n' i / N)] (r : ℕ) :
    xfl Lg R m g U N r = xflat Lg N (fun c => xloc Lg R m g U N r c) := rfl

/-- the `Q` factor of the `Hpt` bound -/
noncomputable def HptQ (N R r : ℕ) (κ ρ M g W Cz Cup : ℝ) : ℝ :=
  4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
          (8 * Real.pi * ρ * (N : ℝ) ^ 2) ^ 4) *
        (Real.exp (2 * 2 / W) * Real.exp (-2 * (((r - 2 : ℕ) : ℝ) - 1) / W)) *
        (Cup ^ 2 * (4 * (Cz * (M * (3 * ((Cube7.Bx R).card : ℝ) *
          (((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * (ρ * Real.pi))) *
          (((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * (ρ * Real.pi))))))))

theorem HptQ_nonneg (N R r : ℕ) (κ ρ M g W Cz Cup : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hM : 0 ≤ M) (hg : 0 < g)
    (hCz : 0 ≤ Cz) : 0 ≤ HptQ N R r κ ρ M g W Cz Cup := by
  unfold HptQ; positivity

/-- the explicit right-hand side of the `Hpt` bound -/
noncomputable def HptBound (N R r : ℕ) (κ ρ M g W B ε K sB Cz Cup : ℝ) (fr : ℕ) : ℝ :=
  2 * (2 * (fr * (810000 * (2 * κ) ^ 4 * W ^ 3 * B ^ 2)) + 4 * 10 ^ 10 * K ^ 16 * (sB + ε) ^ 2) +
    32 * (81 * ((N : ℝ) + 1) ^ 3) * HptQ N R r κ ρ M g W Cz Cup

set_option maxHeartbeats 3200000 in
theorem Hpt_Ucfg (g : ℝ) (hg : 0 < g) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (hN2 : 2 ≤ N) (hd : ∀ i, N ∣ n' i)
      (hn4 : ∀ i, 4 ≤ n' i / N) (hR1 : 1 ≤ R) (hRN : R ^ 4 ≤ N) (hRN2 : R + 2 ≤ N) (hn2 : ∀ i, R + 2 ≤ n' i / 2)
      (hnW : ∀ i, Ns.W + R + 1 ≤ n' i) (M : ℝ) (hM0 : 0 ≤ M) (hmM : ∀ I J d, |m I J d| ≤ M)
      (Vc : Conf (cn n' N) G) (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s) (r : ℕ) (hr : 5 ≤ r)
      (hbig : ∀ i, 2 * ((r + 1) * N) ≤ n' i) (hbox : ∀ i, 2 * (r + 8) < n' i / N)
      (sB : ℝ) (hsB : 2 * (2 * ((r + 8 : ℕ) : ℝ)) * s ≤ sB) (hsB' : sB ≤ 1 / 400)
      (B ε : ℝ) (hB0 : 0 ≤ B) (hε0 : 0 ≤ ε)
      (hε : g⁻¹ * ((16 * Ns.E.C + 2 * Ns.E.C * (Real.pi * Lg.ρ / 2)) * sB ^ 2) ≤ ε)
      (hB : (g⁻¹ * (Lg.ρ * Real.pi) + g⁻¹ * ((16 * Ns.E.C + 2 * Ns.E.C * (Real.pi * Lg.ρ / 2) +
          2 * Ns.E.C * (Real.pi * Lg.ρ / 2)) * sB ^ 2)) / Real.sqrt N ≤ B)
      (W : ℝ) (hW : 0 < W) (hWC : C1 * Ns.κ ^ 2 * Real.log (2 * N) ≤ W)
      (hbigW : (2 * (r : ℝ) + 7) ^ 3 * (3 * ((N : ℝ) + 1) ^ 3) *
          (4 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * (4 * B + Real.sqrt N * B) + Real.sqrt N * B) ^ 2 *
            Real.exp (-(2 * ((r : ℝ) - 1) / W)) ≤ W ^ 3 * B ^ 2)
      (K : ℝ) (hK : 1 ≤ K) (hCK : Ns.E.C ≤ K) (hCzK : CzOf Lg R m N s Ns ≤ K) (hMK : M ≤ K)
      (hBxK : ((Cube7.Bx R).card : ℝ) ≤ K) (hRK : (R : ℝ) ≤ K)
      (hXK : (3 * ((N : ℝ) ^ 3 * (2 * (r : ℝ) + 1) ^ 3)) *
        (CzOf Lg R m N s Ns * (M * (3 * ((Cube7.Bx R).card : ℝ) *
          (((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * (Lg.ρ * Real.pi))) *
          (((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * (Lg.ρ * Real.pi)))))) ≤ K ^ 2)
      (hAK : (3 * ((N : ℝ) ^ 3 * (2 * ((r + 5 : ℕ) : ℝ) + 1) ^ 3)) * (g⁻¹ * (Real.pi * Lg.ρ / 2 * sB)) ≤ K)
      (hZK : (N : ℝ) ^ 3 * (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 3 ≤ K)
      (hSK : 3 * ((N : ℝ) ^ 3 * (2 * ((r + 5 : ℕ) : ℝ) + 1) ^ 3) ≤ K)
      (hPK : 81 * ((N : ℝ) + 1) ^ 3 ≤ K)
      (hT : TSmall R N Ns.κ M sB Ns.E.C Lg.ρ) (z : Site n') (I : Fin 3),
      ‖Ext.Lc Lg g (Ucfg N (1 : Link n' → G) Vc) (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r) z I‖ ^ 2 ≤
        HptBound N R r Ns.κ Lg.ρ M g W B ε K sB (CzOf Lg R m N s Ns) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
          (finrank ℝ Lg.𝔤) := by
  obtain ⟨C1, hC1, H⟩ := B3_complete Lg Ns.E Ns.E3 Ns.hρ
  refine ⟨C1, hC1, ?_⟩
  intro hN2 hd hn4 hR1 hRN hRN2 hn2 hnW M hM0 hmM Vc hs r hr hbig hbox sB hsB hsB' B ε hB0 hε0 hε hB W hW hWC hbigW
    K hK hCK hCzK hMK hBxK hRK hXK hAK hZK hSK hPK hT z I
  have hN : 0 < N := by omega
  have hh : ∀ i, n' i = N * cn n' N i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hn : ∀ i, 0 < cn n' N i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  have h2 : ∀ i, 2 ≤ n' i / N := fun i => by have := hn4 i; omega
  have hn2c : ∀ i, 2 ≤ cn n' N i := fun i => h2 i
  set U : Conf n' G := Ucfg N (1 : Link n' → G) Vc with hU
  have PV : Pkg Lg R m g N r U := Pkg_Ucfg Lg N R m s Ns g r hN hh hn hn2c hnW Vc hs
  have hpl := fine_plaq_small Lg N hN hh hn Vc s Ns.hs0 hs
  have hCz := CzOf_pos Lg R m N hN s Ns
  have hcz := Hb_cz_Ucfg Lg N R m s Ns hN hh hn hn2c hnW Vc hs
  have hb := fun x => Hb_bounds Lg Ns.E N Vc Ns.κ Ns.hκ R Ns.W m Ns.hm Ns.hW1 Ns.hW hnW s Ns.hs0 Ns.hs' hpl x
  have hρ0 : 0 < Lg.ρ := lt_of_lt_of_le one_pos Ns.hρ
  set Cup : ℝ := 48 * (Ns.κ + 1 / (4 * Ns.κ)) with hCup
  have hCup0 : 0 ≤ Cup := by have := Ns.hκ; positivity
  have hpsd : ∀ a, 0 ≤ Ext.qb Lg R m (Ext.T0 Lg U) a a := fun a => by
    have := (Ext.A6_pos Lg R m U Ns.E Ns.κ Ns.W Ns.hm Ns.hW1 Ns.hW hnW s Ns.hs0 Ns.hs' hpl a).1
    have h0 : 0 ≤ 3 / (4 * Ns.κ) * Cov.sq a := mul_nonneg (by have := Ns.hκ; positivity) (Cov.sq_nonneg' _)
    exact h0.trans this
  have hs24 := NumS_s_small Lg R m N hN s Ns
  have hFm : ∀ (c0 : Cube.CS n' N), ∀ p ∈ cpS N c0 (r + 4), ‖Fhol Lg (hol Vc p.1 p.2)‖ ≤ Lg.ρ * Real.pi := by
    intro c0 p _
    have hlt : Lg.dist1 (hol Vc p.1 p.2) < 1 / 4 := lt_of_le_of_lt (hs _ _) (by linarith)
    rw [Fhol_eq Lg hlt]
    exact Lg.Log_le _ hlt
  have hZ : ∀ c0 : Cube.CS n' N, ((fsS N c0 (r + 2)).card : ℝ) ≤ (N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3 :=
    fun c0 => by simpa using card_fsS_le N hN hd c0 (r + 2)
  -- the trivial configuration
  have hcz1 : ∀ w : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → w l = 0) →
      ∑ l, ‖w l‖ ^ 2 ≤ CzOf Lg R m N s Ns * Ext.Hb Lg R m (1 : Conf n' G) w w := by
    intro w hw
    have h1 := Hb_cz_Ucfg Lg N R m s Ns hN hh hn hn2c hnW (1 : Conf (cn n' N) G)
      (fun z I => by rw [hol_one_triv, Lg.dist1_one]; exact Ns.hs0) w hw
    have e : Ucfg N (1 : Link n' → G) (1 : Conf (cn n' N) G) = (1 : Conf n' G) := funext fun l => Ucfg_one_one N l
    rw [e] at h1; exact h1
  have hxs : ∀ c' : Cube.CS n' N, DirStat Lg R m g U N (Ball N r c') (xloc Lg R m g U N r c') :=
    fun c' => xloc_dir Lg R m g U N r PV c'
  have hsB0 : 0 ≤ sB := le_trans (by have := Ns.hs0; positivity) hsB
  set c0 : Cube.CS n' N := csS (n := cn n' N) N z with hc0
  have hFm0 : 0 ≤ Lg.ρ * Real.pi := by positivity
  have hXK' : ((flS N c0 r).card : ℝ) * (CzOf Lg R m N s Ns * (M * (3 * ((Cube7.Bx R).card : ℝ) *
          (((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * (Lg.ρ * Real.pi))) *
          (((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * (Lg.ρ * Real.pi)))))) ≤ K ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right (card_flS_le N hN hd c0 r) ?_) hXK
    have := Ns.hκ; positivity
  have hAK' : ((flS N c0 (r + 5)).card : ℝ) * (g⁻¹ * (Real.pi * Lg.ρ / 2 * sB)) ≤ K := by
    refine le_trans (mul_le_mul_of_nonneg_right (card_flS_le N hN hd c0 (r + 5)) ?_) hAK
    positivity
  have hZK' : ((fsS N c0 (r + 1)).card : ℝ) ≤ K := le_trans (card_fsS_le N hN hd c0 (r + 1)) hZK
  have hSK' : ((flS N c0 (r + 5)).card : ℝ) ≤ K := le_trans (card_flS_le N hN hd c0 (r + 5)) hSK
  have hPK' : ((Cube.plaqsY N (Ball N 1 c0)).card : ℝ) ≤ K := le_trans (card_plaqsY_le N hN c0) hPK
  have key := H n' N hN2 hd hn4 R hR1 hRN hRN2 hn2 Ns.κ m Ns.hm Ns.W Ns.hW1 Ns.hW hnW c0 (r - 2) r (by omega)
    (by omega) hbig hbox M hmM Vc g hg (fun c => xloc Lg R m g U N r c) (fun c' _ => hxs c') s Ns.hs0
    (fun c _ I => hs c I) (Lg.ρ * Real.pi) hFm0 (hFm c0) sB hsB hsB' B ε hB0 hε0 hε hB
    (CzOf Lg R m N s Ns) hCz hcz1 W hW hWC hbigW (CzOf Lg R m N s Ns) ((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) hCz
    (fun c' _ => hZ c') hpsd hcz K hK hCK hCzK hMK hBxK hRK
    hXK' hAK' hZK' hSK' hPK' hT Cup hCup0 (fun y => (hb y).2)
  rw [xfl_eq_xflat Lg R m g U N r]
  have hmem : (z, I) ∈ Cube.plaqsY N (Ball N 1 c0) := plaqsY_ball hN hd 1 (z, I)
  have h1 := single_le_sumY (Cube.plaqsY N (Ball N 1 c0))
    (fun u : Site n' × Fin 3 => ‖Ext.Lc Lg g U (xflat Lg N (fun c => xloc Lg R m g U N r c)) u.1 u.2‖ ^ 2)
    (fun u => sq_nonneg _) (z, I) hmem
  refine h1.trans (key.trans ?_)
  unfold HptBound
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (card_plaqsY_le N hN c0) (by norm_num : (0:ℝ) ≤ 32))
    (HptQ_nonneg N R r Ns.κ Lg.ρ M g W _ Cup Ns.hκ hρ0 hM0 hg hCz.le))

end hp

end Blk
end Lat3
end UVLean
