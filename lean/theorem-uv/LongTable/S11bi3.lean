/- Reply 29, B3 (hypotheses of `B3_final`), part 3: the `ℓ²` bound `Σ‖x‖² ≤ Cz · Mk · 3|Bx| · (3 |Zl| g⁻¹ Fm)²`
for a Dirichlet minimiser on `B_r(c0)` of `Q(·; Ucfg N 1 V)`. No `sorry`. -/
import LongTable.S11bi2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

theorem x_l2 (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h2 : ∀ i, 2 ≤ n' i / N)
    (R : ℕ) (hRN : R ≤ N) (m : Fin 3 → Fin 3 → ZP → ℝ) (Mk : ℝ) (hm : ∀ I J d, |m I J d| ≤ Mk)
    (r : ℕ) (c0 : CS n' N) (V : Conf (cn n' N) G) (g : ℝ) (hg : 0 < g)
    (hpsd : ∀ a, 0 ≤ Ext.qb Lg R m (Ext.T0 Lg (Ucfg N (1 : Link n' → G) V)) a a)
    (Cz : ℝ) (hCz : 0 < Cz)
    (hCoer : ∀ w : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → w l = 0) →
      ∑ l, ‖w l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) V) w w)
    (Fm : ℝ) (hFm : 0 ≤ Fm) (hF : ∀ p ∈ cpS N c0 (r + 2), ‖Fhol Lg (hol V p.1 p.2)‖ ≤ Fm)
    (x : Link n' → Lg.𝔤) (hx : DirStat Lg R m g (Ucfg N (1 : Link n' → G) V) N (Ball N r c0) x) :
    ∑ l, ‖x l‖ ^ 2 ≤ Cz * (Mk * (3 * (Cube7.Bx R).card *
      (((fsS N c0 (r + 2)).card : ℝ) * 3 * (g⁻¹ * Fm)) * (((fsS N c0 (r + 2)).card : ℝ) * 3 * (g⁻¹ * Fm)))) := by
  set U : Conf n' G := Ucfg N (1 : Link n' → G) V with hU
  set Zl := fsS N c0 (r + 2) with hZl
  set b : Site n' → Fin 3 → Lg.𝔤 := fun z I => if z ∈ Zl then Ext.phiC Lg g U z I else 0 with hb
  have hMk : 0 ≤ Mk := (abs_nonneg _).trans (hm 0 0 0)
  have hdd : ∀ i, n' i = N * (cn n' N i) := fun i => by
    obtain ⟨k, hk⟩ := hd i
    show n' i = N * (n' i / N)
    rw [hk]; simp [Nat.mul_div_cancel_left _ hN]
  have hpos : ∀ i, 0 < cn n' N i := fun i => by show 0 < n' i / N; have := h2 i; omega
  have hL := L0_cell Lg N hN hd h2 r c0 U x hx.1
  have hbd : ∀ d ∈ Cube7.Bx R, ∀ i, |d i| ≤ N := fun d hd' i => by
    have := (mem_Bx R d).1 hd' i
    rw [abs_le]; constructor <;> omega
  have hh1 : ∀ z I, Ext.L0 Lg U x z I ≠ 0 → ∀ d ∈ Cube7.Bx R, ∀ J,
      Ext.phiC Lg g U (z + dsp n' d) J = b (z + dsp n' d) J := by
    intro z I hz d hd' J
    have h1 := hL z I hz
    have h3 := cdc_csS_dsp N hN hd h2 z d (hbd d hd')
    have h4 := Cube.cdc_tri (csS (n := cn n' N) N (z + dsp n' d)) (csS (n := cn n' N) N z) c0
    have hm' : z + dsp n' d ∈ Zl := Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    simp only [hb, if_pos hm']
  have hh2 : ∀ z I, ∀ d ∈ Cube7.Bx R, ∀ J, Ext.L0 Lg U x (z + dsp n' d) J ≠ 0 → Ext.phiC Lg g U z I = b z I := by
    intro z I d hd' J hz
    have h1 := hL _ J hz
    have e : z = (z + dsp n' d) + dsp n' (-d) := by
      funext i; simp [dsp]
    have h3 := cdc_csS_dsp N hN hd h2 (z + dsp n' d) (-d) (fun i => by simpa using hbd d hd' i)
    rw [← e] at h3
    have h4 := Cube.cdc_tri (csS (n := cn n' N) N z) (csS (n := cn n' N) N (z + dsp n' d)) c0
    have hm' : z ∈ Zl := Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    simp only [hb, if_pos hm']
  have hH := Hb_le_qbb Lg R m g U N (Ball N r c0) x hx hpsd b hh1 hh2
  -- size of `b`
  have hS1 : Ext.S1 Lg b ≤ (Zl.card : ℝ) * 3 * (g⁻¹ * Fm) := by
    have hg' : 0 ≤ g⁻¹ * Fm := mul_nonneg (inv_pos.2 hg).le hFm
    have := S1_le_card Lg (Zl ×ˢ (Finset.univ : Finset (Fin 3))) (g⁻¹ * Fm) hg' b (fun z I => by
      by_cases hz : z ∈ Zl
      · simp only [hb, if_pos hz, Finset.mem_product, hz, Finset.mem_univ, and_self, if_true]
        unfold Ext.phiC
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hg).le
        rw [hol_Ucfg_one N hN hdd hpos]
        split_ifs
        · exact hF (csS (n := cn n' N) N z, I) (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hz).2⟩)
        · rw [Fhol_one', norm_zero]; exact hFm
      · simp [hb, hz])
    simpa [Finset.card_product, mul_comm] using this
  have hS1n : 0 ≤ Ext.S1 Lg b := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hq := qb_abs_le Lg R m Mk hm (Ext.T0 Lg U) b b
  have hbb : Ext.qb Lg R m (Ext.T0 Lg U) b b ≤
      Mk * (3 * (Cube7.Bx R).card * ((Zl.card : ℝ) * 3 * (g⁻¹ * Fm)) * ((Zl.card : ℝ) * 3 * (g⁻¹ * Fm))) := by
    refine (le_abs_self _).trans (hq.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ hMk
    have e : (∑ z : Site n', ∑ I : Fin 3, ‖b z I‖) = Ext.S1 Lg b := rfl
    rw [e]
    have hB0 : (0 : ℝ) ≤ 3 * ((Cube7.Bx R).card : ℝ) := by positivity
    gcongr
  have hxfree : ∀ l, ¬ isFree N l → x l = 0 := hx.1.1
  calc ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x := hCoer x hxfree
    _ ≤ Cz * _ := mul_le_mul_of_nonneg_left (hH.trans hbb) hCz.le

end Blk
end Lat3
end UVLean
