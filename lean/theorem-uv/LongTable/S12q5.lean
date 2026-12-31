/- Reply 33, `inst`, small layer (part 5): `hJ` for `Ucfg N 1 V_c` from `B2_grad`.  No `sorry`. -/
import LongTable.S12q4
import LongTable.S11o2
import LongTable.S11bi3
import LongTable.S11t1
import LongTable.S12m2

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

theorem good_fine_S {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N)
    (hd : ∀ i, N ∣ n' i) (h2 : ∀ i, 2 ≤ n' i / N) (R r : ℕ) (hRN : R + 1 ≤ N) (t : ℝ) (ht : 0 ≤ t)
    (Vc : Conf (cn n' N) G) (kc : Cube.CS n' N → Site (cn n' N) → G)
    (hk : ∀ c, ∀ b ∈ boxLinks N c (r + 8), Lg.dist1 (gact (kc c) Vc b) ≤ t)
    (S : Cube.CS n' N → Finset (Cube.CS n' N)) (hS : ∀ c c', c' ∈ S c → Cube.cdc c' c ≤ r)
    (c : Cube.CS n' N) (l : Link n') (hl' : ∀ c', c' ∉ S c → ¬ linkInClosedCell N c' l)
    (e' : ZP) (he : e' ∈ Bx (R + 1)) (ν : Fin 3) :
    Lg.dist1 (gact (fun z => kc c (csS (n := cn n' N) N z)) (Ucfg N (1 : Link n' → G) Vc) (l.1 + dsp n' e', ν)) ≤ t := by
  have hhn : ∀ i, n' i = N * cn n' N i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hgau : gact (fun z => kc c (csS (n := cn n' N) N z)) (Ucfg N (1 : Link n' → G) Vc) =
      Ucfg N (1 : Link n' → G) (gact (kc c) Vc) :=
    (Ext.Ucfg_one_gauge N hN hhn (fun i => Nat.pos_of_ne_zero (NeZero.ne _)) (kc c) Vc).symm
  rw [hgau, Ucfg_one]
  split_ifs
  · have hc1 : csS (n := cn n' N) N l.1 ∈ S c := by
      by_contra hcon
      exact hl' _ hcon (own_link N hN hd l)
    have hc2 := hS c _ hc1
    have hfl : l ∈ flS N c (r + 5) := Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    exact hk c _ (G_Gg hN hd h2 R hRN c r l hfl e' he ν)
  · rw [Lg.dist1_one]; exact ht

theorem xloc_dir {n' : Tor} [∀ i, NeZero (n' i)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U : Conf n' G)
    (N : ℕ) [∀ i, NeZero (n' i / N)] (r : ℕ) (P : Pkg Lg R m g N r U) (c : Cube.CS n' N) :
    DirStat Lg R m g U N (Ball N r c) (xloc Lg R m g U N r c) := by
  unfold xloc
  rw [dif_pos (P.ex c)]
  exact Classical.choose_spec (P.ex c)


/-- the bound `‖x^{(c)}‖² ≤ B_n` on the cell minimisers -/
noncomputable def BnOf (N R r : ℕ) (Cz M g ρ : ℝ) : ℝ :=
  Cz * (M * (3 * ((Cube7.Bx R).card : ℝ) *
    (((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * (ρ * Real.pi))) *
    (((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * (ρ * Real.pi)))))

/-- the pointwise gradient constant of `B2_grad` -/
noncomputable def Kgrad (N R : ℕ) (κ ρ W' : ℝ) (r0 : ℕ) (Cup Bn : ℝ) : ℝ :=
  Cup * Real.sqrt (3 * (2 * ((R : ℝ) + 2) + 1) ^ 3 *
        (4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
          (8 * Real.pi * ρ * (N : ℝ) ^ 2) ^ 4) *
        (Real.exp (2 * 2 / W') * Real.exp (-2 * ((r0 : ℝ) - 1) / W')) * (Cup ^ 2 * (4 * Bn))))


theorem NumS_s_small (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (N : ℕ) (hN : 0 < N) (s : ℝ) (Ns : NumS Lg R m N s) :
    s ≤ 1 / 24 := by
  have hρ : 1 ≤ Lg.ρ := Ns.hρ
  have hC : 1 ≤ Ns.E.C := Ns.E.C_ge
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ (8 * Real.pi * Lg.ρ) ^ 2 := by
    have : (1 : ℝ) ≤ 8 * Real.pi * Lg.ρ := by nlinarith [Real.pi_gt_three]
    nlinarith
  have h2 : (1 : ℝ) ≤ (N : ℝ) ^ 7 := one_le_pow₀ hN1
  have h3 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hq : (1 : ℝ) ≤ (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 := by
    have := mul_le_mul h1 h2 (by norm_num) (by positivity)
    have := mul_le_mul (by simpa using this) h3 (by norm_num) (by positivity)
    simpa using this
  have hs := Ns.hsmall
  have hs0 := Ns.hs0
  have e : 144 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (Ns.E.C * (2 * s)) ^ 2 =
      144 * ((8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3) * (Ns.E.C * (2 * s)) ^ 2 := by ring
  rw [e] at hs
  have hx : 0 ≤ (Ns.E.C * (2 * s)) ^ 2 := sq_nonneg _
  have : (Ns.E.C * (2 * s)) ^ 2 ≤ 1 / 144 := by nlinarith
  have h4 : Ns.E.C * (2 * s) ≤ 1 / 12 := by
    have h0 : 0 ≤ Ns.E.C * (2 * s) := by positivity
    nlinarith
  nlinarith

section hj
variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
  (s : ℝ) (Ns : NumS Lg R m N s)

theorem hJ_Ucfg (g : ℝ) (hg : 0 < g) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (hN2 : 2 ≤ N) (hd : ∀ i, N ∣ n' i)
      (hn4 : ∀ i, 4 ≤ n' i / N) (hR1 : 1 ≤ R) (hRN : R ^ 4 ≤ N) (hRN2 : R + 2 ≤ N) (hn2 : ∀ i, R + 2 ≤ n' i / 2)
      (hnW : ∀ i, Ns.W + R + 1 ≤ n' i) (M : ℝ) (hM0 : 0 ≤ M) (hmM : ∀ I J d, |m I J d| ≤ M)
      (Vc : Conf (cn n' N) G) (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s) (t : ℝ) (ht : 0 ≤ t) (r : ℕ) (hr : 5 ≤ r)
      (hk : CellGauge Lg N r t Vc)
      (hsm : TSmall R N Ns.κ M t Ns.E.C Lg.ρ) (W' : ℝ) (hW' : 0 < W') (hW'' : C0 * Ns.κ ^ 2 * Real.log (2 * N) ≤ W') (y : Fr N n' → Lg.𝔤),
      (Jlin Lg R m (Ucfg N (1 : Link n' → G) Vc) N g (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r) y) ^ 2 ≤
        ((Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
            (BnOf N R r (CzOf Lg R m N s Ns) M g Lg.ρ)) ^ 2 * (Fintype.card (Link n') : ℝ)) *
          ∑ l, ‖extZ Lg N y l‖ ^ 2 := by
  obtain ⟨C0, hC0, hB⟩ := B2_grad Lg Ns.E Ns.E3 Ns.hρ
  refine ⟨C0, hC0, ?_⟩
  intro hN2 hd hn4 hR1 hRN hRN2 hn2 hnW M hM0 hmM Vc hs t ht r hr hk hsm W' hW' hW'' y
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
  -- bound on the cell minimisers
  have hpsd : ∀ a, 0 ≤ Ext.qb Lg R m (Ext.T0 Lg U) a a := fun a => by
    have := (Ext.A6_pos Lg R m U Ns.E Ns.κ Ns.W Ns.hm Ns.hW1 Ns.hW hnW s Ns.hs0 Ns.hs' hpl a).1
    have h0 : 0 ≤ 3 / (4 * Ns.κ) * Cov.sq a := mul_nonneg (by have := Ns.hκ; positivity) (Cov.sq_nonneg' _)
    exact h0.trans this
  have hs24 := NumS_s_small Lg R m N hN s Ns
  have hFm : ∀ (c0 : Cube.CS n' N), ∀ p ∈ cpS N c0 (r + 2), ‖Fhol Lg (hol Vc p.1 p.2)‖ ≤ Lg.ρ * Real.pi := by
    intro c0 p _
    have hlt : Lg.dist1 (hol Vc p.1 p.2) < 1 / 4 := lt_of_le_of_lt (hs _ _) (by linarith)
    rw [Fhol_eq Lg hlt]
    exact Lg.Log_le _ hlt
  have hZ : ∀ c0 : Cube.CS n' N, ((fsS N c0 (r + 2)).card : ℝ) ≤ (N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3 := fun c0 => by
    have := card_fsS_le N hN hd c0 (r + 2)
    simpa using this
  have hBn : ∀ c : Cube.CS n' N, ∑ l, ‖xloc Lg R m g U N r c l‖ ^ 2 ≤ BnOf N R r (CzOf Lg R m N s Ns) M g Lg.ρ := by
    intro c
    have hx := x_l2 Lg N hN hd h2 R (by omega) m M hmM r c Vc g hg hpsd (CzOf Lg R m N s Ns) hCz hcz
      (Lg.ρ * Real.pi) (by positivity) (hFm c) (xloc Lg R m g U N r c) (xloc_dir Lg R m g U N r PV c)
    refine hx.trans ?_
    unfold BnOf
    have hgF : 0 ≤ g⁻¹ * (Lg.ρ * Real.pi) := by positivity
    have hZ0 : 0 ≤ ((fsS N c (r + 2)).card : ℝ) := Nat.cast_nonneg _
    have hA : ((fsS N c (r + 2)).card : ℝ) * 3 * (g⁻¹ * (Lg.ρ * Real.pi)) ≤
        ((N : ℝ) ^ 3 * (2 * ((r + 2 : ℕ) : ℝ) + 1) ^ 3) * 3 * (g⁻¹ * (Lg.ρ * Real.pi)) := by
      gcongr; exact hZ c
    have hA0 : 0 ≤ ((fsS N c (r + 2)).card : ℝ) * 3 * (g⁻¹ * (Lg.ρ * Real.pi)) := by positivity
    have hMk : 0 ≤ M := hM0
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hMk) hCz.le
    have hB0 : (0 : ℝ) ≤ 3 * ((Cube7.Bx R).card : ℝ) := by positivity
    have := mul_le_mul hA hA hA0 (le_trans hA0 hA)
    nlinarith [mul_le_mul_of_nonneg_left this hB0]
  -- the gauge hypothesis of `B2_grad`
  choose kc hkc using hk
  have hgood : ∀ c : Cube.CS n' N, ∀ l : Link n', isFree N l →
      (∀ u, u ∉ Ball N (r - 2) c → ¬ linkInClosedCell N u l) →
      ∀ e' ∈ Bx (R + 1), ∀ ν, Lg.dist1 (gact (fun z => kc c (csS (n := cn n' N) N z)) U (l.1 + dsp n' e', ν)) ≤ t := by
    intro c l _ hl' e' he ν
    exact good_fine_S Lg N hN hd h2 R r (by omega) t ht Vc kc hkc (fun c => Ball N (r - 2) c)
      (fun c c' hc' => by have := (mem_Ball N (r - 2) c c').1 hc'; omega) c l hl' e' he ν
  have hpt : ∀ e : Link n', isFree N e → ∀ b : Lg.𝔤,
      |Ext.Hb Lg R m U (xfl Lg R m g U N r) (Pi.single e b) + Ext.lb Lg R m g U (Pi.single e b)| ≤
        Kgrad N R Ns.κ Lg.ρ W' (r - 2) Cup (BnOf N R r (CzOf Lg R m N s Ns) M g Lg.ρ) * ‖b‖ := by
    intro e he b
    have key := hB n' N hN2 hd hn4 R hR1 hRN hRN2 hn2 Ns.κ m Ns.hm Ns.W Ns.hW1 Ns.hW hnW M hM0 hmM U
      (fun c z => kc c (csS (n := cn n' N) N z)) t ht (r - 2) (by omega) hgood
      (by exact hsm) g Cup hCup0 (fun y => (hb y).1) (fun y => (hb y).2)
      (fun c => xloc Lg R m g U N r c) (fun c => by
        have := xloc_dir Lg R m g U N r PV c
        have e2 : r - 2 + 2 = r := by omega
        rw [e2]; exact this)
      (BnOf N R r (CzOf Lg R m N s Ns) M g Lg.ρ) hBn (fun l => csS (n := cn n' N) N l.1)
      (fun l => own_link N hN hd l) (fun e e' hde => cc_dist N hN hd h2 R hRN2 e e' hde) W' hW' hW'' e he b
    exact key
  have hK0 : 0 ≤ Kgrad N R Ns.κ Lg.ρ W' (r - 2) Cup (BnOf N R r (CzOf Lg R m N s Ns) M g Lg.ρ) := by
    unfold Kgrad; positivity
  exact hJ_of_pointwise Lg R m U N g _ _ hK0 hpt y

end hj

end Blk
end Lat3
end UVLean
