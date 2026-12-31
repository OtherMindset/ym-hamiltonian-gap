/- Reply 33, `inst`, small layer (part 4): cardinality bounds for the neighbourhoods `fsS`, `flS`. No `sorry`. -/
import LongTable.S12s3
import LongTable.S10f3
import LongTable.S11r7
import LongTable.S11be5

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]

theorem card_fsS_le (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (c0 : Cube.CS n' N) (ρ : ℕ) :
    ((fsS N c0 ρ).card : ℝ) ≤ (N : ℝ) ^ 3 * (2 * (ρ : ℝ) + 1) ^ 3 := by
  have hh : ∀ i, n' i = N * cn n' N i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hn : ∀ i, 0 < cn n' N i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  have key := sum_fiber_le (n := cn n' N) (n' := n') N hN hh hn
    (fun q => if Cube.cdc q c0 ≤ ρ then (1 : ℝ) else 0) (fun q => by split_ifs <;> norm_num)
  have e1 : ((fsS N c0 ρ).card : ℝ) = ∑ z : Site n', (fun q : Site (cn n' N) => if Cube.cdc q c0 ≤ ρ then (1 : ℝ) else 0)
      (csS (n := cn n' N) N z) := by
    unfold fsS
    rw [Finset.card_filter]; push_cast; rfl
  have e2 : ∑ q : Site (cn n' N), (if Cube.cdc q c0 ≤ ρ then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun c' : Cube.CS n' N => Cube.cdc c0 c' ≤ ρ).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Cube.cdc_symm]
  have hb := cdc_ball_card (N := N) c0 ρ
  rw [e1]
  refine key.trans ?_
  rw [e2]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem card_flS_le (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (c0 : Cube.CS n' N) (ρ : ℕ) :
    ((flS N c0 ρ).card : ℝ) ≤ 3 * ((N : ℝ) ^ 3 * (2 * (ρ : ℝ) + 1) ^ 3) := by
  have := card_fsS_le N hN hd c0 ρ
  have e : flS N c0 ρ = fsS N c0 ρ ×ˢ (Finset.univ : Finset (Fin 3)) := by
    ext l
    simp [flS, fsS]
  rw [e, Finset.card_product]
  push_cast
  simp
  nlinarith


theorem dst_exists_dsp (z z' : Site n') (D : ℕ) (h : Cube.dst z z' ≤ D) :
    ∃ e : Fin 3 → ℤ, (∀ i, |e i| ≤ D) ∧ z' = z + dsp n' e := by
  refine ⟨fun i => (z' i - z i).valMinAbs, fun i => ?_, ?_⟩
  · have h1 := Cube.le_dst z z' i
    have h2 : Cube.cd (n' i) (z i - z' i) = ((z' i - z i).valMinAbs).natAbs := by
      rw [← neg_sub, Cube.cd_neg]; rfl
    have : ((z' i - z i).valMinAbs).natAbs ≤ D := by rw [← h2]; exact h1.trans h
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  · funext i
    simp [dsp]

/-- cells of links within distance `R+2 ≤ N` are at cell distance `≤ 1` -/
theorem cc_dist (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h2 : ∀ i, 2 ≤ n' i / N) (R : ℕ) (hRN : R + 2 ≤ N)
    (e e' : Link n') (hde : Cube.dst e.1 e'.1 ≤ R + 2) :
    Cube.cdc (csS (n := cn n' N) N e'.1) (csS (n := cn n' N) N e.1) ≤ 1 := by
  obtain ⟨d, hd1, hd2⟩ := dst_exists_dsp e.1 e'.1 (R + 2) hde
  rw [hd2]
  exact cdc_csS_dsp N hN hd h2 e.1 d (fun i => (hd1 i).trans (by exact_mod_cast hRN))

end Blk
end Lat3
end UVLean
