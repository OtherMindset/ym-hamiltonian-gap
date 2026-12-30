/- Reply 21, job B (part 10): B3, the bound on the free links. No `sorry`. -/
import LongTable.S8b9

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open Cube7

theorem ok_line (W : ℕ) (μ : Fin 3) (i : ℕ) (hi : i + 1 ≤ W) :
    okLink W ((stp μ)^[i] ((0 : ℕ), (0 : ℕ), (0 : ℕ))) μ := by
  unfold okLink
  rw [← Function.iterate_succ_apply' (stp μ) i]
  fin_cases μ <;> simp [stp_iter0, stp_iter1, stp_iter2] <;> omega

/-- B3, crossing links -/
theorem hfree_cross_bound (Lg : LieData G) (E : LieEst Lg) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (U : Conf n' G) (q : Site n) (s : ℝ) (hs0 : 0 ≤ s)
    (hpl : ∀ z I, PlaqIn (N : ℤ) z I → Lg.dist1 (holZ (pull n' (embSite N n' q) U) z I) ≤ s)
    (l : Link n') (hl : csS N l.1 = q) (hc : isCross N l) :
    Lg.dist1 (hfree N U (dec N h U) l) ≤ 16 * (N : ℝ) ^ 2 * s := by
  obtain ⟨z, μ⟩ := l
  simp only at hl hc
  have hμ : rm N z μ + 1 = N := hc
  set L' := toLF (pull n' (embSite N n' q) U) with hL'
  have hlink := hlink_cell Lg E N s hs0 (pull n' (embSite N n' q) U) hpl
  have hlt : ∀ i, rm N z i < N := fun i => rm_lt N hN z i
  have hcs' : csS N (shift μ z) = shift μ q := by
    rw [csS_shift N hN h hn, if_neg (by omega : ¬ (rm N z μ + 1 < N)), hl]
  have hrm' : ∀ i, rm N (shift μ z) i = if i = μ then 0 else rm N z i := by
    intro i; rw [shift_rm N hN h hn, if_neg (by omega : ¬ (rm N z μ + 1 < N))]
  have key : (((stp μ)^[N] ((0 : ℕ), (0 : ℕ), (0 : ℕ))).1 + rm N (shift μ z) 0 ≤ N ∧
      ((stp μ)^[N] ((0 : ℕ), (0 : ℕ), (0 : ℕ))).2.1 + rm N (shift μ z) 1 ≤ N ∧
      ((stp μ)^[N] ((0 : ℕ), (0 : ℕ), (0 : ℕ))).2.2 + rm N (shift μ z) 2 ≤ N) ∧
      (((stp μ)^[N] ((0 : ℕ), (0 : ℕ), (0 : ℕ))).1 + rm N (shift μ z) 0,
        ((stp μ)^[N] ((0 : ℕ), (0 : ℕ), (0 : ℕ))).2.1 + rm N (shift μ z) 1,
        ((stp μ)^[N] ((0 : ℕ), (0 : ℕ), (0 : ℕ))).2.2 + rm N (shift μ z) 2) =
        stp μ (rm N z 0, rm N z 1, rm N z 2) ∧
      okLink N (rm N z 0, rm N z 1, rm N z 2) μ := by
    have h0 := hrm' 0
    have h1 := hrm' 1
    have h2 := hrm' 2
    have l0 := hlt 0
    have l1 := hlt 1
    have l2 := hlt 2
    have hμ3 : μ = 0 ∨ μ = 1 ∨ μ = 2 := by fin_cases μ <;> simp
    rcases hμ3 with rfl | rfl | rfl <;>
      simp [stp_iter0, stp_iter1, stp_iter2, stp, okLink] at h0 h1 h2 hμ ⊢ <;> omega
  obtain ⟨⟨k0, k1, k2⟩, hend', hokA⟩ := key
  set a := rm N (shift μ z) 0 with ha
  set b := rm N (shift μ z) 1 with hb
  set c := rm N (shift μ z) 2 with hc'
  set t : Pos := (stp μ)^[N] ((0 : ℕ), (0 : ℕ), (0 : ℕ)) with ht
  -- the pieces
  have hP1 : pathU (n := n) N U z = hh L' (rm N z 0) (rm N z 1) (rm N z 2) := pathU_eq_hh N U z q hl
  have hP2 : pathU (n := n) N U (shift μ z) =
      hh (fun a' b' c' κ => L' (t.1 + a') (t.2.1 + b') (t.2.2 + c') κ) a b c := by
    rw [pathU_eq_hh N U _ (shift μ q) hcs', shifted_field N hN h hn U q μ]
  have hU : U (z, μ) = lk L' (rm N z 0, rm N z 1, rm N z 2) μ := link_eq N hN h hn U q (z, μ) hl
  have hV : dec N h U (cl N (z, μ)) =
      ((List.range N).map fun i => lk L' ((stp μ)^[i] ((0 : ℕ), (0 : ℕ), (0 : ℕ))) μ).prod := by
    have : cl (n := n) N (z, μ) = (q, μ) := by simp [cl, hl]
    rw [this]
    unfold dec
    congr 1
    apply List.map_congr_left
    intro i _
    exact line_eq N U q μ i
  have hfr : hfree N U (dec N h U) (z, μ) =
      (hh L' (rm N z 0) (rm N z 1) (rm N z 2) * (lk L' (rm N z 0, rm N z 1, rm N z 2) μ * 1)) *
      (((List.range N).map fun i => lk L' ((stp μ)^[i] ((0 : ℕ), (0 : ℕ), (0 : ℕ))) μ).prod *
        hh (fun a' b' c' κ => L' (t.1 + a') (t.2.1 + b') (t.2.2 + c') κ) a b c)⁻¹ := by
    unfold hfree
    simp only
    rw [if_pos hc, hP1, hP2, hU, hV]
    group
  -- walk A
  have wA0 := walk_comb L' N ((0 : ℕ), (0 : ℕ), (0 : ℕ)) (rm N z 0) (rm N z 1) (rm N z 2)
    (by simp; have := hlt 0; omega) (by simp; have := hlt 1; omega) (by simp; have := hlt 2; omega)
  simp only [zero_add] at wA0
  have wA1 := Walk.fwd (L := L') (W := N) (rm N z 0, rm N z 1, rm N z 2) μ _ (1 : G) 0 hokA
    (Walk.nil _)
  have wA := Walk.append wA0 wA1
  -- walk B
  have wB0 := walk_leg L' N μ N ((0 : ℕ), (0 : ℕ), (0 : ℕ)) (fun i hi => ok_line N μ i (by omega))
  have wB1 := walk_comb L' N t a b c k0 k1 k2
  have wB := Walk.append wB0 wB1
  rw [hend'] at wB
  have hw := walk_walk Lg E L' N s hs0 hlink wA wB
  rw [hfr]
  refine hw.trans ?_
  have hlN : (rm N z 0 + rm N z 1 + rm N z 2 + (0 + 1) + (N + (a + b + c)) : ℕ) ≤ 8 * N := by
    have := hlt 0; have := hlt 1; have := hlt 2
    have ha' : a < N := rm_lt N hN (shift μ z) 0
    have hb' : b < N := rm_lt N hN (shift μ z) 1
    have hc2 : c < N := rm_lt N hN (shift μ z) 2
    omega
  have hl1 : ((rm N z 0 + rm N z 1 + rm N z 2 + (0 + 1) + (N + (a + b + c)) : ℕ) : ℝ) ≤ 8 * N := by
    exact_mod_cast hlN
  have hs2 : (0 : ℝ) ≤ 2 * N * s := by positivity
  calc _ ≤ _ := mul_le_mul_of_nonneg_right hl1 hs2
    _ = 16 * (N : ℝ) ^ 2 * s := by ring

end Blk
end Lat3
end UVLean
