/- Reply 30, item 2 (part 2): card bounds, `hs`, `hFv` and `CellGauge` from the good set.  No `sorry`. -/
import LongTable.S12t26

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)

theorem card_Site_eq (n' : Tor) [∀ i, NeZero (n' i)] : Fintype.card (Site n') = n' 0 * n' 1 * n' 2 := by
  rw [Fintype.card_pi, Fin.prod_univ_three]
  simp [ZMod.card]

theorem card_CS_le (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] :
    Fintype.card (Cube.CS n' N) ≤ n' 0 * n' 1 * n' 2 := by
  have : Fintype.card (Cube.CS n' N) = (n' 0 / N) * (n' 1 / N) * (n' 2 / N) := by
    show Fintype.card (∀ i : Fin 3, ZMod (n' i / N)) = _
    rw [Fintype.card_pi, Fin.prod_univ_three]
    simp [ZMod.card]
  rw [this]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _)) (Nat.div_le_self _ _)

/-- all five cards of Theorem F are at most `(3 dim + 3) · cells` -/
theorem cards_le (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] :
    Fintype.card (Site n') ≤ (3 * finrank ℝ Lg.𝔤 + 3) * (n' 0 * n' 1 * n' 2) ∧
    Fintype.card (Link n') ≤ (3 * finrank ℝ Lg.𝔤 + 3) * (n' 0 * n' 1 * n' 2) ∧
    finrank ℝ (Fr N n' → Lg.𝔤) ≤ (3 * finrank ℝ Lg.𝔤 + 3) * (n' 0 * n' 1 * n' 2) ∧
    Fintype.card (Cube.CS n' N) ≤ (3 * finrank ℝ Lg.𝔤 + 3) * (n' 0 * n' 1 * n' 2) ∧
    Fintype.card (Site n' × Fin 3 × Fin (finrank ℝ Lg.𝔤)) ≤ (3 * finrank ℝ Lg.𝔤 + 3) * (n' 0 * n' 1 * n' 2) := by
  set c := n' 0 * n' 1 * n' 2 with hc
  set d := finrank ℝ Lg.𝔤
  have hS : Fintype.card (Site n') = c := card_Site_eq n'
  have hL : Fintype.card (Link n') = c * 3 := by
    show Fintype.card (Site n' × Fin 3) = _
    rw [Fintype.card_prod, hS]; simp
  have hF : Fintype.card (Fr N n') ≤ c * 3 := by
    rw [← hL]; exact Fintype.card_subtype_le _
  have hfr : finrank ℝ (Fr N n' → Lg.𝔤) = Fintype.card (Fr N n') * d := by
    rw [Module.finrank_pi_fintype]; simp [d]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hS]; nlinarith [Nat.zero_le (c * d)]
  · rw [hL]; nlinarith [Nat.zero_le (c * d)]
  · rw [hfr]; calc Fintype.card (Fr N n') * d ≤ (c * 3) * d := Nat.mul_le_mul_right _ hF
      _ ≤ _ := by nlinarith [Nat.zero_le c]
  · exact (card_CS_le n' N).trans (by nlinarith [Nat.zero_le (c * d)])
  · rw [Fintype.card_prod, Fintype.card_prod, hS]; simp; nlinarith [Nat.zero_le (c * d)]


theorem dgood_hs (hρ : 1 ≤ Lg.ρ) {n : Tor} {q g' : ℝ} {V : Conf n G} (hV : V ∈ Dgood Lg n q g') :
    (∀ z I, Lg.dist1 (hol V z I) ≤ q * g') ∧ (∀ z I, ‖Fhol Lg (hol V z I)‖ ≤ q * g') := by
  have h1 : ∀ z I, ‖Fhol Lg (hol V z I)‖ ≤ q * g' := fun z I => (hV z I).2
  refine ⟨fun z I => ?_, h1⟩
  have hlt := (hV z I).1
  have := dist1_le_Log Lg hρ _ hlt
  have e : Fhol Lg (hol V z I) = Lg.Log (hol V z I) := by unfold Fhol; rw [if_pos hlt]
  have := h1 z I
  rw [e] at this
  exact (dist1_le_Log Lg hρ _ hlt).trans this

theorem cellGauge_of (E : LieEst Lg) {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (r : ℕ)
    (Vc : Conf (cn n' N) G) (s : ℝ) (hs0 : 0 ≤ s) (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s)
    (hbox : ∀ i, 2 * (r + 8) < n' i / N) :
    CellGauge Lg N r (4 * ((r : ℝ) + 8) * s) Vc := by
  intro c
  refine ⟨kbox Vc (boxO N c (r + 8)) (2 * (r + 8)), fun b hb => ?_⟩
  unfold boxLinks at hb
  obtain ⟨hb1, u, hu, hcs⟩ := Finset.mem_filter.1 hb
  have hbd := box_gauge Lg E Vc (boxO N c (r + 8)) (2 * (r + 8)) (fun i => hbox i) s hs0
    (fun a b c _ _ _ => hs _ _) (fun a b c _ _ _ => hs _ _) (fun a b c _ _ _ => hs _ _) u b.2 hu
  rw [hcs] at hbd
  have e : (2 : ℝ) * ((2 * (r + 8) : ℕ) : ℝ) * s = 4 * ((r : ℝ) + 8) * s := by push_cast; ring
  rw [e] at hbd
  exact hbd

end Blk
end Lat3
end UVLean
