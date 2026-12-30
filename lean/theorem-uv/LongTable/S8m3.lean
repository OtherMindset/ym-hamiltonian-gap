/- Reply 23, B2 (part 3): the gauge identity `U^p = U(h(U), dec U)`. No `sorry`. -/
import LongTable.S8m2

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open Cube7

theorem tree_id (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (U : Conf n' G)
    (l : Link n') (ht : isTree N l) :
    pathU (n := n) N U l.1 * U l * (pathU (n := n) N U (shift l.2 l.1))⁻¹ = 1 := by
  have hnc : ¬ isCross N l := by
    intro hc; have := ht.2; have hc' : rm N l.1 l.2 + 1 = N := hc; omega
  have e := hfree_interior N hN h hn U (1 : Conf n G) (csS N l.1) l rfl hnc
  unfold hfree at e
  rw [if_neg hnc, mul_one] at e
  rw [e, comb_link _ _ (fun i => by simp [rmv]) l.2]
  obtain ⟨z, μ⟩ := l
  have h2 := ht.2
  simp only [rmv, Int.toNat_natCast]
  fin_cases μ
  · have e1 := ht.1 1 (show (0 : Fin 3) < 1 by decide)
    have e2 := ht.1 2 (show (0 : Fin 3) < 2 by decide)
    simp only at e1 e2
    show Lh _ _ _ _ 0 = 1
    rw [e1, e2]; exact Lh_0_zero _ _
  · have e2 := ht.1 2 (show (1 : Fin 3) < 2 by decide)
    simp only at e2
    show Lh _ _ _ _ 1 = 1
    rw [e2]; exact Lh_1_zero _ _ _
  · exact Lh_2 _ _ _ _

theorem edge_shift_one (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (U : Conf n' G) (l : Link n') (he : isEdge N l) :
    pathU (n := n) N U (shift l.2 l.1) = 1 := by
  have hr : ∀ i, rm N (shift l.2 l.1) i = 0 := by
    intro i
    rw [shift_rm N hN h hn]
    by_cases hi : i = l.2
    · have := he.2; simp [hi]; omega
    · simp [hi, he.1 i hi]
  rw [pathU_eq_hh N U _ (csS (n := n) N (shift l.2 l.1)) rfl, hr 0, hr 1, hr 2]
  simp [hh]

theorem edge_line (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (U : Conf n' G) (l : Link n') (he : isEdge N l) :
    pathU (n := n) N U l.1 * U l = dec N h U (cl N l) := by
  obtain ⟨z, μ⟩ := l
  have hl := link_eq N hN h hn U (csS (n := n) N z) (z, μ) rfl
  rw [pathU_eq_hh N U z (csS (n := n) N z) rfl]
  obtain ⟨he1, he2⟩ := he
  simp only at he1 he2
  simp only [cl]
  unfold dec
  simp only
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hl' := hl
  simp only at hl'
  rw [hl']
  simp only [line_eq, List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  have hz : ∀ j, j ≠ μ → rm (M + 1) z j = 0 := he1
  have hμ : rm (M + 1) z μ = M := by omega
  fin_cases μ
  · have a1 := hz 1 (by decide)
    have a2 := hz 2 (by decide)
    have a0 : rm (M + 1) z 0 = M := hμ
    rw [a0, a1, a2]
    simp [hh, lk, stp_iter0]
  · have a0 := hz 0 (by decide)
    have a2 := hz 2 (by decide)
    have a1 : rm (M + 1) z 1 = M := hμ
    rw [a0, a1, a2]
    simp [hh, lk, stp_iter1]
  · have a0 := hz 0 (by decide)
    have a1 := hz 1 (by decide)
    have a2 : rm (M + 1) z 2 = M := hμ
    rw [a0, a1, a2]
    simp [hh, lk, stp_iter2]

/-- **Step 1 of reply 23.** `U^p = U(h(U), dec U)` with `p = pathU`. -/
theorem gauge_id (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (U : Conf n' G)
    (l : Link n') :
    pathU (n := n) N U l.1 * U l * (pathU (n := n) N U (shift l.2 l.1))⁻¹ =
      Ucfg N (hfree (n := n) N U (dec N h U)) (dec N h U) l := by
  classical
  by_cases ht : isTree N l
  · simp only [Ucfg, if_pos ht]; exact tree_id N hN h hn U l ht
  · by_cases hc : isCross N l
    · by_cases he : isEdge N l
      · have e1 := edge_shift_one N hN h hn U l he
        have e2 := edge_line N hN h hn U l he
        simp only [Ucfg, if_neg ht, if_pos hc, if_pos he, one_mul]
        rw [e1]; simpa using e2
      · simp only [Ucfg, if_neg ht, if_pos hc, if_neg he, hfree]
        simp
    · simp only [Ucfg, if_neg ht, if_neg hc, hfree]
      simp

end Blk
end Lat3
end UVLean
