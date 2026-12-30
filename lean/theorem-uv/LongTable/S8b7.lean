/- Reply 21, job B (part 7): the interior case of B3. No `sorry`. -/
import LongTable.S8b6

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open Cube7

theorem rm_lt (N : ℕ) (hN : 0 < N) (z : Site n') (i : Fin 3) : rm N z i < N := Nat.mod_lt _ hN

theorem rmv_shift_lt (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (μ : Fin 3)
    (z : Site n') (hc : rm N z μ + 1 < N) : rmv N (shift μ z) = rmv N z + eZ μ := by
  funext i
  simp only [rmv, Pi.add_apply, eZ_apply]
  rw [shift_rm N hN h hn]
  by_cases hi : i = μ
  · subst hi; simp [hc]
  · simp [hi]

theorem site_of_cell (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (z : Site n')
    (q : Site n) (hq : csS N z = q) : z = embSite N n' q + dsp n' (rmv N z) := by
  have := site_decomp (n := n) N hN h hn z
  rwa [hq] at this

theorem pathU_cell (N : ℕ) (U : Conf n' G) (z : Site n') (q : Site n) (hq : csS N z = q) :
    pathU (n := n) N U z = Hc (pull n' (embSite N n' q) U) (rmv N z) := by
  unfold pathU; rw [hq]

/-- interior case: `h_e` is the comb-gauge transform of the link -/
theorem hfree_interior (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (U : Conf n' G) (V : Conf n G) (q : Site n) (l : Link n') (hl : csS N l.1 = q)
    (hc : ¬ isCross N l) :
    hfree N U V l = gactZ (Hc (pull n' (embSite N n' q) U)) (pull n' (embSite N n' q) U) (rmv N l.1) l.2 := by
  have hlt : rm N l.1 l.2 + 1 < N := by
    have := rm_lt N hN l.1 l.2
    have h2 : ¬ (rm N l.1 l.2 + 1 = N) := hc
    omega
  have hcs : csS N (shift l.2 l.1) = q := by
    rw [csS_shift N hN h hn, if_pos hlt, hl]
  unfold hfree gactZ
  rw [if_neg hc, mul_one, pathU_cell N U _ q hl, pathU_cell N U _ q hcs, rmv_shift_lt N hN h hn _ _ hlt]
  congr 2
  unfold pull
  rw [← site_of_cell N hN h hn l.1 q hl]

end Blk
end Lat3
end UVLean
