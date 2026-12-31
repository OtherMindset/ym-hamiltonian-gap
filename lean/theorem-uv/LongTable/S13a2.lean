/- Reply 31, item 1: `good_Ucfg` with positivity and integrability of the good-set integral.  No `sorry`. -/
import LongTable.S12s12
import LongTable.S13a1

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)
variable {E : LieEst Lg} {E3 : LieEst3 Lg} {hρ : 1 ≤ Lg.ρ}

/-- the good-set fibre integrand is integrable and its integral is positive -/
def GoodPos {n' : Tor} [∀ i, NeZero (n' i)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (N : ℕ)
    [∀ i, NeZero (n' i / N)] (r : ℕ) (p : ℝ) (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (U : Conf n' G)
    (Vc : Conf (cn n' N) G) : Prop :=
  Integrable (fun y : Fr N n' → Lg.𝔤 => (if xfl Lg R m g U N r + extZ Lg N y ∈
          GsetL (n' := n') Lg N Vc p g then (1 : ℝ) else 0) *
        (Real.exp (-((1 / 2) * Ext.Qf Lg R m g U (xfl Lg R m g U N r + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xfl Lg R m g U N r + extZ Lg N y) z)))) ∧
  0 < ∫ y : Fr N n' → Lg.𝔤, (if xfl Lg R m g U N r + extZ Lg N y ∈
          GsetL (n' := n') Lg N Vc p g then (1 : ℝ) else 0) *
        (Real.exp (-((1 / 2) * Ext.Qf Lg R m g U (xfl Lg R m g U N r + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xfl Lg R m g U N r + extZ Lg N y) z)))

theorem good_Ucfg_pos (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C0 C0' : ℝ, 0 < C0 ∧ 0 < C0' ∧
    ∀ (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (R : ℕ)
      (m : Fin 3 → Fin 3 → ZP → ℝ) (s : ℝ) (Ns : NumS Lg E E3 hρ R m N s) (g : ℝ) (hg : 0 < g)
      (Fm : ℝ) (hFm0 : 0 ≤ Fm) (P : ℝ) (hP : g⁻¹ * Fm ≤ P) (hN16 : 16 ≤ N) (hd : ∀ i, N ∣ n' i) (hn4 : ∀ i, 4 ≤ n' i / N) (hR1 : 1 ≤ R) (hRN : R ^ 4 ≤ N)
      (hRN4 : 4 * R + 4 ≤ N) (hn2 : ∀ i, R + 2 ≤ n' i / 2)
      (hnW : ∀ i, Ns.W + R + 1 ≤ n' i) (M : ℝ) (hM0 : 0 ≤ M) (hmM : ∀ I J d, |m I J d| ≤ M)
      (Vc : Conf (cn n' N) G) (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s) (hFv : ∀ z I, ‖Fhol Lg (hol Vc z I)‖ ≤ Fm) (t : ℝ) (ht : 0 ≤ t) (r : ℕ) (hr : 5 ≤ r)
      (hbig : ∀ i, 2 * ((r + 1) * N) ≤ n' i) (hbox : ∀ i, 2 * (r + 8) < n' i / N)
      (hk : CellGauge Lg N r t Vc) (hsm : TSmall R N Ns.κ M t Ns.E.C Lg.ρ)
      (W' : ℝ) (hW' : 0 < W') (hW'' : C0 * Ns.κ ^ 2 * Real.log (2 * N) ≤ W')
      (hW''' : C0' * Ns.κ ^ 2 * Real.log (2 * N) ≤ W')
      (hCN : Ns.E.C ≤ N) (hκN : Ns.κ ≤ N) (hRNr : (R : ℝ) ≤ N)
      (ω : (CubeLink R → G) → ℝ) (hωm : Measurable ω) (η₀ : ℝ) (hη₀ : 0 ≤ η₀) (hωb : ∀ c, |ω c| ≤ η₀)
      (jf : Lg.𝔤 → ℝ) (hjm : Measurable jf) (hj : ∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → |Real.log (jf y)| ≤ ‖y‖ ^ 2)
      (E2 : LieEst2 Lg) (hg40 : g * (N : ℝ) ^ 40 ≤ 1 / 100)
      (hφ : g⁻¹ * (Real.pi * Lg.ρ / 2 * s) ≤ (N : ℝ) ^ 3)
      (T : ℝ) (hT : 0 ≤ T)
      (hδ : Real.sqrt (((Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
            (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (Fintype.card (Link n') : ℝ)) * CzOf Lg R m N s Ns *
            (1 + delta0C N r Ns.κ W' Lg.ρ)) / 2 + delta0C N r Ns.κ W' Lg.ρ / 2 ≤ 1 / 8)
      (hδ0h : delta0C N r Ns.κ W' Lg.ρ ≤ 1 / 2)
      (ebar : ℝ)
      (hη : (Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) *
          Real.exp (2 * ((Fintype.card (Site n') : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) + Real.log 2) + 1 - T / 8) ≤ 1 / 2)
      (hebar : (Real.sqrt (((Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
            (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (Fintype.card (Link n') : ℝ)) * CzOf Lg R m N s Ns *
            (1 + delta0C N r Ns.κ W' Lg.ρ)) / 2 + delta0C N r Ns.κ W' Lg.ρ / 2) * (1 + T) +
          2 * ((Real.sqrt 2) ^ finrank ℝ (Fr N n' → Lg.𝔤) *
            Real.exp (2 * ((Fintype.card (Site n') : ℝ) * ((N : ℝ) ^ 24 * (g + η₀)) + Real.log 2) + 1 - T / 8)) ≤ ebar)
      (p sC : ℝ) (hp : 0 ≤ p) (hsC0 : 0 ≤ sC) (hsC : (finrank ℝ Lg.𝔤 : ℝ) * sC ^ 2 ≤ (p / 4) ^ 2)
      (hsmall' : 2 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * Ns.E.C * t ≤ 1 / 2)
      (hxN : 2 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * (p / 2 + P) ≤ (N : ℝ) ^ 4)
      (hS : g * (4 * (N : ℝ) ^ 4 + P) ≤ 1 / 100)
      (hcurv : Ns.E.C * g * (4 * (N : ℝ) ^ 4 + P) ^ 2 ≤ p / 2)
      (hHpt : ∃ HB : ℝ, HB ≤ (p / 4) ^ 2 ∧ ∀ z I, ‖Ext.Lc Lg g (Ucfg N (1 : Link n' → G) Vc)
          (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r) z I‖ ^ 2 ≤ HB)
      {B Rhs : ℝ}
      (hθ : (Real.exp (2 * ebar) - 1 +
        ((Fintype.card (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)) : ℝ) *
          Real.exp (2 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))))) *
          (2 * Real.exp (-(sC ^ 2) / (4 * Ns.κ)))) * Real.exp (2 * ebar)) ≤ 1 / 2)
      (hF : ∃ ε : ℝ, |ε| ≤ B ∧
        -Real.log (∫ y : Fr N n' → Lg.𝔤, Real.exp (-((1 / 2) * Ext.Qf Lg R m g (Ucfg N (1 : Link n' → G) Vc)
            (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g (Ucfg N (1 : Link n' → G) Vc)
            (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y) z))) = Rhs + ε),
    GoodPos Lg R m g N r p jf ω (Ucfg N (1 : Link n' → G) Vc) Vc ∧
    ∃ ε : ℝ, |ε| ≤ B + 2 * ((Real.exp (2 * ebar) - 1 +
        ((Fintype.card (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)) : ℝ) *
          Real.exp (2 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) * ((N : ℝ) ^ 3 * ((N : ℝ) ^ 24 * (g + η₀))))) *
          (2 * Real.exp (-(sC ^ 2) / (4 * Ns.κ)))) * Real.exp (2 * ebar))) ∧
      -Real.log (∫ y : Fr N n' → Lg.𝔤, (if xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y ∈
          GsetL (n' := n') Lg N Vc p g then (1 : ℝ) else 0) *
        (Real.exp (-((1 / 2) * Ext.Qf Lg R m g (Ucfg N (1 : Link n' → G) Vc)
            (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g (Ucfg N (1 : Link n' → G) Vc)
            (xfl Lg R m g (Ucfg N (1 : Link n' → G) Vc) N r + extZ Lg N y) z)))) = Rhs + ε := by
  obtain ⟨C0, hC0, hC3⟩ := hC3_Ucfg Lg E E3 hρ
  obtain ⟨C0', hC0', hJ⟩ := hJ_Ucfg Lg E E3 hρ
  refine ⟨C0, C0', hC0, hC0', ?_⟩
  intro n' _ N _ R m s Ns g hg Fm hFm0 P hP hN16 hd hn4 hR1 hRN hRN4 hn2 hnW M hM0 hmM Vc hs hFv t ht r hr hbig hbox hk hsm W' hW' hW'' hW''' hCN hκN hRNr ω hωm η₀ hη₀ hωb jf hjm hj E2 hg40 hφ T hT hδ hδ0h ebar hη hebar p sC hp hsC0 hsC hsmall' hxN hS hcurv hHpt B' Rhs' hθ hF

  have hN : 0 < N := by omega
  haveI : NeZero N := ⟨by omega⟩
  have hh : ∀ i, n' i = N * cn n' N i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hn : ∀ i, 0 < cn n' N i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  have h2 : ∀ i, 2 ≤ n' i / N := fun i => by have := hn4 i; omega
  have h2c : ∀ i, 2 ≤ cn n' N i := fun i => h2 i
  have hN2 : 2 ≤ N := by omega
  have hRN2 : R + 2 ≤ N := by omega
  have hs24 := NumS_s_small Lg R m N hN s Ns
  set U : Conf n' G := Ucfg N (1 : Link n' → G) Vc with hU
  have PV : Pkg Lg R m g N r U := Pkg_Ucfg Lg N R m s Ns g r hN hh hn h2c hnW Vc hs
  have hpl := fine_plaq_small Lg N hN hh hn Vc s Ns.hs0 hs
  have hCz := CzOf_pos Lg R m N hN s Ns
  have hcz := Hb_cz_Ucfg Lg N R m s Ns hN hh hn h2c hnW Vc hs
  have hPnn := Hb_nonneg_Ucfg Lg N R m s Ns hN hh hn hnW Vc hs
  have hA6 := hA6_Ucfg Lg N R m s Ns hN hh hn hnW Vc hs
  have hxf : ∀ l, ¬ isFree N l → xfl Lg R m g U N r l = 0 := fun l hl => xfl_free Lg R m g N r U l hl
  have hrtb := hrtb_Ucfg Lg N R m s Ns r hN16 hd h2 hCN hκN hRNr ω η₀ hη₀ hωb jf hj g hg hg40 hφ Vc hs
  have hJ' := hJ n' N R m s Ns g hg Fm hFm0 hN2 hd hn4 hR1 hRN hRN2 hn2 hnW M hM0 hmM Vc hs hFv t ht r hr hk hsm W' hW' hW'''
  have hvd : ∀ z I, Lg.dist1 (hol U z I) < 1 / 4 := fun z I => lt_of_le_of_lt (hpl z I) (by linarith)
  have hphi : ∀ z I, ‖Ext.phiC Lg g U z I‖ ≤ P := fun z I =>
    (hphiF_Ucfg Lg N hN hh hn Vc g hg Fm hFm0 hFv z I).trans hP
  have hP0 : 0 ≤ P := le_trans (by positivity) hP
  have hkc := hk_cell Lg N hN hd hn4 r t ht Vc hk
  have hHptp : ∀ z I, ‖Ext.Lc Lg g U (xfl Lg R m g U N r) z I‖ ≤ p / 4 := by
    obtain ⟨HB, hHB, hHB'⟩ := hHpt
    intro z I
    exact abs_le_of_sq_le_sq' (by have := hHB' z I; nlinarith [norm_nonneg (Ext.Lc Lg g U (xfl Lg R m g U N r) z I)]) (by linarith) |>.2

  have hρ0 : 0 < Lg.ρ := lt_of_lt_of_le one_pos Ns.hρ
  set σ0 : Cube.CS n' N ≃ Fin (Fintype.card (Cube.CS n' N)) := Fintype.equivFin _ with hσ0
  set lab : Cube.CS n' N → ℝ := labσ N σ0 with hlabdef
  have hlab : Function.Injective lab := labσ_inj N σ0
  have hcoer := PV.coer lab hlab
  have hC3' := hC3 n' N R m s Ns hN2 hd hn4 hR1 hRN hRN2 hn2 hnW M hM0 hmM Vc hs t ht r (by omega) hbig hk hsm W' hW' hW'' lab hlab hcoer
  have hδ00 : 0 ≤ delta0C N r Ns.κ W' Lg.ρ := delta0C_nonneg Lg N R m s Ns r W' Lg.ρ Ns.hκ hρ0 hW'
  set j2 : ℝ := (Kgrad N R Ns.κ Lg.ρ W' (r - 2) (48 * (Ns.κ + 1 / (4 * Ns.κ)))
            (BnOf N R r (CzOf Lg R m N s Ns) M g Fm)) ^ 2 * (Fintype.card (Link n') : ℝ) with hj2d
  have hj2 : 0 ≤ j2 := by positivity
  set b1 : ℝ := (N : ℝ) ^ 24 * (g + η₀) with hb1d
  have hb1 : 0 ≤ b1 := by positivity
  set Λ : ℝ := (Fintype.card (Site n') : ℝ) * b1 with hΛd
  have hΛ0 : 0 ≤ Λ := by positivity
  have hrtb' : ∀ (y : Fr N n' → Lg.𝔤) (z : Site n'),
      |Ext.rtz Lg N jf m ω g U (xfl Lg R m g U N r + extZ Lg N y) z| ≤ b1 := fun y z => hrtb y z
  have hκ := Ns.hκ
  have hC5 := C5_complete Lg R m Vc N lab r hcoer Ns.E Ns.E3 Ns.hρ hN hd hh hn hn4 h2 hlab hRN4 E2 jf hjm ω hωm g hg
    (xfl Lg R m g U N r) hxf hCz hPnn hcz hδ00 hδ0h hC3' (Jlin Lg R m U N g (xfl Lg R m g U N r)) hj2 hJ'
    (Φ0 := (1 / 2) * Ext.Qf Lg R m g U (xfl Lg R m g U N r)) (Λ := Λ) (T := T) hT (b1 := b1) hb1 hrtb' le_rfl hδ hη
    (ebar := ebar) hebar (κ := Ns.κ) hκ hA6 (p := p) (s := sC) (P := P) (t := t) hp hP0 ht hsC0 hsC
    hvd hphi hkc hsmall' hxN hS hcurv hHptp

  -- integrability of the whole integrand, from `C5_int` with `bad ≡ 1`
  have hextc : Continuous (extZ (n' := n') Lg N) := (extZ (n' := n') Lg N).continuous_of_finiteDimensional
  have hrtm : ∀ z, Measurable fun y : Fr N n' → Lg.𝔤 => Ext.rtz Lg N jf m ω g U (xfl Lg R m g U N r + extZ Lg N y) z :=
    fun z => (Ext.measurable_rtz Lg E2 N jf hjm m ω hωm g U z).comp (continuous_const.add hextc).measurable
  have hFm : Measurable (fun y : Fr N n' → Lg.𝔤 =>
      Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xfl Lg R m g U N r + extZ Lg N y) z))) :=
    Real.measurable_exp.comp (Measurable.neg (Finset.measurable_sum _ fun z _ => hrtm z))
  have hsumb : ∀ y, |∑ z, Ext.rtz Lg N jf m ω g U (xfl Lg R m g U N r + extZ Lg N y) z| ≤ Λ := fun y =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ => hrtb' y z).trans (by simp [hΛd]))
  have hFb : ∀ y, Real.exp (-Λ) ≤ Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xfl Lg R m g U N r + extZ Lg N y) z)) ∧
      Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xfl Lg R m g U N r + extZ Lg N y) z)) ≤ Real.exp Λ := fun y => by
    have := abs_le.1 (hsumb y)
    exact ⟨Real.exp_le_exp.2 (by linarith [this.2]), Real.exp_le_exp.2 (by linarith [this.1])⟩
  have hint := (C5_int Lg R m U N lab r hcoer hN hd hlab hCz hPnn hcz hδ00 hC3' (Jlin Lg R m U N g (xfl Lg R m g U N r)) hj2 hJ'
    (F := fun y : Fr N n' → Lg.𝔤 => Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xfl Lg R m g U N r + extZ Lg N y) z)))
    (bad := fun _ => (1 : ℝ)) hFm measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
    (Φ0 := (1 / 2) * Ext.Qf Lg R m g U (xfl Lg R m g U N r)) hΛ0 hT hFb hδ hη (ebar := ebar) (θ0 := 1) hebar zero_le_one
    (by simp)).1
  have hFi : Integrable (fun y : Fr N n' → Lg.𝔤 =>
      Real.exp (-((1 / 2) * Ext.Qf Lg R m g U (xfl Lg R m g U N r + extZ Lg N y))) *
        Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g U (xfl Lg R m g U N r + extZ Lg N y) z))) := by
    refine hint.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [one_mul]
    rw [half_Qf_split]
  have hθ0 : 0 ≤ (Real.exp (2 * ebar) - 1 +
        ((Fintype.card (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)) : ℝ) *
          Real.exp (2 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) * ((N : ℝ) ^ 3 * b1))) *
          (2 * Real.exp (-(sC ^ 2) / (4 * Ns.κ)))) * Real.exp (2 * ebar)) := by
    have he : 0 ≤ ebar := le_trans (by positivity) hebar
    have : 1 ≤ Real.exp (2 * ebar) := Real.one_le_exp (by linarith)
    have : 0 ≤ ((Fintype.card (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)) : ℝ) *
          Real.exp (2 * ((((4 * r + 9) ^ 3 : ℕ) : ℝ) * ((N : ℝ) ^ 3 * b1))) *
          (2 * Real.exp (-(sC ^ 2) / (4 * Ns.κ)))) * Real.exp (2 * ebar) := by positivity
    linarith
  exact ⟨good_pos_parts Lg R m U N g jf ω (xfl Lg R m g U N r)
    (fun x => x ∈ GsetL (n' := n') Lg N Vc p g) (measurable_Pgood Lg N Vc p g _) hθ0 hθ hFi hC5,
    good_from_parts Lg R m U N g jf ω (xfl Lg R m g U N r)
    (fun x => x ∈ GsetL (n' := n') Lg N Vc p g) (measurable_Pgood Lg N Vc p g _) hθ0 hθ hFi hC5 hF⟩



end Blk
end Lat3
end UVLean
