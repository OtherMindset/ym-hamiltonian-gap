/- Reply 22, A5, part 6: on good fields the free coordinates are small. No `sorry`. -/
import LongTable.S10i5
import LongTable.S10f1
import LongTable.S10f2

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk
open Cube7

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

theorem Log_le_dist (h : G) (hh : Lg.dist1 h < 1 / 4) :
    ‖Lg.Log h‖ ≤ Real.pi * Lg.ρ / 2 * Lg.dist1 h := by
  have hρ := Lg.ρ_pos
  have hn := Lg.norm_Log h hh
  have hl := Lg.Log_le h hh
  have hx : ‖Lg.Log h‖ / (2 * Lg.ρ) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have := Real.mul_le_sin (by positivity) hx
  rw [hn]
  have h2 : 0 ≤ Real.pi * Lg.ρ / 2 * 2 := by positivity
  calc ‖Lg.Log h‖ = (Real.pi * Lg.ρ / 2 * 2) * (2 / Real.pi * (‖Lg.Log h‖ / (2 * Lg.ρ))) := by
        field_simp
    _ ≤ (Real.pi * Lg.ρ / 2 * 2) * Real.sin (‖Lg.Log h‖ / (2 * Lg.ρ)) :=
        mul_le_mul_of_nonneg_left this h2
    _ = _ := by ring

open Classical in
theorem hfree_Ucfg_gen [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]
    (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (hh : Link n' → G) (V : Conf n G) (l : Link n') (hl : isFree N l) :
    hfree (n := n) N (Ucfg N hh V) (dec N h (Ucfg N hh V)) l = hh l := by
  have hp : ∀ z, pathU (n := n) N (Ucfg N hh V) z = 1 := by
    intro z
    rw [pathU_congr_tree N hN h hn (Ucfg N hh V) 1 (fun l' hl' => ?_) z, pathU_one]
    unfold Ucfg; rw [if_pos hl']; rfl
  unfold hfree
  rw [hp, hp, dec_Ucfg N hN h hn]
  unfold Ucfg
  by_cases hc : isCross N l
  · have he : ¬ isEdge N l := hl.2
    rw [if_neg hl.1, if_pos hc, if_neg he, if_pos hc]; simp [cl]
  · rw [if_neg hl.1, if_neg hc, if_neg hc]; simp

/-- **B3 on the fibre.** If `U(h,V)` is good, every free coordinate has `dist1 h_e ≤ 16 N² p g`. -/
theorem free_dist_of_good [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G]
    [SecondCountableTopology G] (E : LieEst Lg) (hρ : 1 ≤ Lg.ρ) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (hh : Link n' → G) (V : Conf n G) (p g : ℝ)
    (hp : 0 ≤ p) (hg : 0 < g) (hgood : Ucfg N hh V ∈ Dgood Lg n' p g) (l : Link n') (hl : isFree N l) :
    Lg.dist1 (hh l) ≤ 16 * (N : ℝ) ^ 2 * (p * g) := by
  have hfb := hfree_bound Lg E N hN h hn (Ucfg N hh V) (csS (n := n) N l.1) (p * g) (by positivity)
    (fun z I hzI => by
      rw [show holZ (pull n' (embSite N n' (csS (n := n) N l.1)) (Ucfg N hh V)) z I =
        hol (Ucfg N hh V) (embSite N n' (csS (n := n) N l.1) + dsp n' z) I from (pull_hol n' _ _ z I).symm]
      obtain ⟨h1, h2⟩ := hgood (embSite N n' (csS (n := n) N l.1) + dsp n' z) I
      have := dist1_le_Log Lg hρ _ h1
      have e : Lg.Log (hol (Ucfg N hh V) (embSite N n' (csS (n := n) N l.1) + dsp n' z) I) =
          Fch Lg (Ucfg N hh V) (embSite N n' (csS (n := n) N l.1) + dsp n' z) I := by
        unfold Fch Fhol; rw [if_pos h1]
      rw [e] at this
      exact this.trans h2) l rfl
  rwa [hfree_Ucfg_gen N hN h hn hh V l hl] at hfb

end Blk
end Lat3
end UVLean
