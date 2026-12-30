/- Reply 29, B3 (hypotheses of `B3_final`), part 4: `nx1` of `a^♯` and of the minimiser. No `sorry`. -/
import LongTable.S11bi3
import LongTable.S11bd6

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

theorem nx1_asharp_le (N : ℕ) [∀ i, NeZero (n' i / N)] (g : ℝ) (hg : 0 < g) (Vb : Conf (cn n' N) G)
    (Bs : Finset (Link (cn n' N))) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 400)
    (hVb : ∀ b ∈ Bs, Lg.dist1 (Vb b) ≤ s) (Sup : Finset (Link n'))
    (hSup : ∀ l : Link n', rm N l.1 l.2 + 1 = N → cl N l ∈ Bs → l ∈ Sup) :
    Ext.nx1 Lg (asharpL Lg N (aBox Lg g Vb Bs) : Link n' → Lg.𝔤) ≤
      Sup.card * (g⁻¹ * (Real.pi * Lg.ρ / 2 * s)) := by
  have hβ : 0 ≤ g⁻¹ * (Real.pi * Lg.ρ / 2 * s) := by
    have := Lg.ρ_pos
    exact mul_nonneg (inv_pos.2 hg).le (by positivity)
  have hpt : ∀ l : Link n', ‖(asharpL Lg N (aBox Lg g Vb Bs) : Link n' → Lg.𝔤) l‖ ≤
      if l ∈ Sup then g⁻¹ * (Real.pi * Lg.ρ / 2 * s) else 0 := by
    intro l
    unfold asharpL aBox
    by_cases h1 : rm N l.1 l.2 + 1 = N
    · by_cases h2 : cl N l ∈ Bs
      · rw [if_pos h1, if_pos h2, if_pos (hSup l h1 h2), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hg).le
        have hd := hVb _ h2
        refine (Log_le_dist Lg _ (by linarith)).trans ?_
        have := Lg.ρ_pos
        exact mul_le_mul_of_nonneg_left hd (by positivity)
      · rw [if_pos h1, if_neg h2]; split_ifs <;> simp [hβ]
    · rw [if_neg h1]; split_ifs <;> simp [hβ]
  unfold Ext.nx1
  calc ∑ l : Link n', ‖(asharpL Lg N (aBox Lg g Vb Bs) : Link n' → Lg.𝔤) l‖
      ≤ ∑ l : Link n', (if l ∈ Sup then g⁻¹ * (Real.pi * Lg.ρ / 2 * s) else 0) := Finset.sum_le_sum fun l _ => hpt l
    _ = Sup.card * (g⁻¹ * (Real.pi * Lg.ρ / 2 * s)) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp

theorem nx1_le_of_l2 (Sup : Finset (Link n')) (x : Link n' → Lg.𝔤) (hx : ∀ l, l ∉ Sup → x l = 0)
    (X2 K : ℝ) (hK : 0 ≤ K) (h2 : ∑ l, ‖x l‖ ^ 2 ≤ X2) (hSK : (Sup.card : ℝ) * X2 ≤ K ^ 2) :
    Ext.nx1 Lg x ≤ K := by
  have h1 := nx1_sq_le Lg Sup x hx
  have h3 : (Ext.nx1 Lg x) ^ 2 ≤ K ^ 2 :=
    h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans hSK)
  exact le_of_sq_le_sq h3 hK |>.trans le_rfl

end Blk
end Lat3
end UVLean
