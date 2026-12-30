/- Reply 25, job C3 (final): `|Hb(𝔅ζ,𝔅ζ) − Σ_c a_c(ζ)| ≤ δ₀ Σ_c a_c(ζ)`, with `a_c(ζ) = Hb(E_cζ,E_cζ)`.
Visible hypotheses: coercivity `hlow`, L² bound `hK` and decay `hdec` of `E_c`, the upper bound `hUp` of `Hb`. No `sorry`. -/
import LongTable.S11r9

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
include hcoer

theorem C3_main (hlab : Function.Injective lab) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hRN : R + 2 ≤ N)
    (hn2 : ∀ i, R + 2 ≤ n' i / 2) (hbig : ∀ i, 2 * ((r + 1) * N) ≤ n' i) (hr : 4 ≤ r)
    (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y) (Cup : ℝ) (hC : 0 ≤ Cup)
    (hUp : ∀ y, Ext.Hb Lg R m U y y ≤ Cup * ∑ l, ‖y l‖ ^ 2)
    (Cz : ℝ) (hlow : ∀ y : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → y l = 0) →
      ∑ l, ‖y l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U y y)
    (K ε₀ : ℝ) (hK0 : 0 ≤ K) (hε₀ : 0 ≤ ε₀)
    (hK : ∀ c ζ, ownVec Lg N lab c ζ = ζ → ∑ l, ‖Ec Lg R m U N lab r c ζ l‖ ^ 2 ≤ K * ∑ l, ‖ζ l‖ ^ 2)
    (hdec : ∀ c ζ, ownVec Lg N lab c ζ = ζ → ∀ l : Link n', N * (r - 1) ≤ Cube.dst l.1 (cellRoot N c) →
      ‖(Ec Lg R m U N lab r c ζ - ζ) l‖ ≤ ε₀ * Real.sqrt (∑ l, ‖ζ l‖ ^ 2))
    (ζ : Fr N n' → Lg.𝔤) :
    |Ext.Hb Lg R m U (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) (extZ Lg N (Bmap Lg R m U N lab r hcoer ζ)) -
        ∑ c, Ext.Hb Lg R m U (Ec Lg R m U N lab r c (extZ Lg N ζ)) (Ec Lg R m U N lab r c (extZ Lg N ζ))| ≤
      (ε₀ * Real.sqrt (3 * (2 * ((r + 2) * N) + 1) ^ 3) * Cup * Real.sqrt K) *
        (2 * (2 * (r : ℝ) + 4) + 1) ^ 3 * Cz *
        ∑ c, Ext.Hb Lg R m U (Ec Lg R m U N lab r c (extZ Lg N ζ)) (Ec Lg R m U N lab r c (extZ Lg N ζ)) := by
  rw [extZ_Bmap Lg R m U N lab r hcoer, Hb_sum_both Lg R m U]
  set ζt := extZ Lg N ζ
  set ε := ε₀ * Real.sqrt (3 * (2 * ((r + 2) * N) + 1) ^ 3) * Cup * Real.sqrt K with hε
  have hε0 : 0 ≤ ε := by positivity
  have hmixlt : ∀ c c', lab c < lab c' →
      |Ext.Hb Lg R m U (Ec Lg R m U N lab r c ζt) (Ec Lg R m U N lab r c' ζt)| ≤
        ε * Real.sqrt (∑ l, ‖ownVec Lg N lab c ζt l‖ ^ 2) * Real.sqrt (∑ l, ‖ownVec Lg N lab c' ζt l‖ ^ 2) :=
    fun c c' h => mix_bound Lg R m U N lab r hcoer hN hd hRN hn2 hbig hr hP Cup hC hUp K ε₀ hK0 hε₀ hK hdec c c' h ζt
  refine assemble (fun c c' => Cube.cdc c c' < 2 * r + 5)
    (fun c c' => Ext.Hb Lg R m U (Ec Lg R m U N lab r c ζt) (Ec Lg R m U N lab r c' ζt))
    (fun c => Real.sqrt (∑ l, ‖ownVec Lg N lab c ζt l‖ ^ 2))
    (fun c => Ext.Hb Lg R m U (Ec Lg R m U N lab r c ζt) (Ec Lg R m U N lab r c ζt))
    ((2 * (2 * (r : ℝ) + 4) + 1) ^ 3) ε Cz (by positivity) hε0 (fun c => Real.sqrt_nonneg _) ?_
    (fun c => hP _) (fun c => rfl) ?_ ?_ ?_ ?_
  · intro c
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
    refine le_trans (Finset.sum_le_sum fun l _ => ?_)
      (hlow _ (fun l hl => Ec_nonfree Lg R m U N lab r hcoer c ζt l hl))
    by_cases ho : Own N lab c l
    · simp only [ownVec, if_pos ho]
      rw [Ec_own Lg R m U N lab r c (hcoer c) ζt l ho]
    · simp [ownVec, ho]
  · intro c c' hne hnb
    push Not at hnb
    have h4 : ∀ i, 4 ≤ n' i / N := fun i => by
      have := hbig i
      exact (Nat.le_div_iff_mul_le hN).2 (by nlinarith)
    exact Ec_far Lg R m U N lab r hcoer hN hd h4 hRN hn2 c c' (by omega) ζt ζt
  · intro c c' hne
    rcases lt_trichotomy (lab c) (lab c') with h | h | h
    · simpa [mul_assoc] using hmixlt c c' h
    · exact absurd (hlab h) hne
    · rw [Ext.Hb_symm Lg R m U]
      have := hmixlt c' c h
      calc _ ≤ _ := this
        _ = _ := by ring
  · intro c
    have h2 := cdc_ball_card N c (2 * r + 4)
    have h3 : ((2 * ((2 * r + 4 : ℕ) : ℝ) + 1) ^ 3) = (2 * (2 * (r : ℝ) + 4) + 1) ^ 3 := by push_cast; ring
    rw [h3] at h2
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) h2
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega
  · intro c c' h; rw [Cube.cdc_symm]; exact h

end Blk
end Lat3
end UVLean
