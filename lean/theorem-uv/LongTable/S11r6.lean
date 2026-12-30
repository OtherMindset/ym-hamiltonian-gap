/- Reply 25, job C3 (part 6): the decaying mixed term bound, decay of `E_cζ - ζ` visible. -/
import LongTable.S11r5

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

theorem cross_bound (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hRN : R + 2 ≤ N)
    (hn2 : ∀ i, R + 2 ≤ n' i / 2) (hbig : ∀ i, 2 * ((r + 1) * N) ≤ n' i) (hr : 4 ≤ r)
    (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y) (Cup : ℝ) (hC : 0 ≤ Cup)
    (hUp : ∀ y, Ext.Hb Lg R m U y y ≤ Cup * ∑ l, ‖y l‖ ^ 2)
    (c c' : Cube.CS n' N) (hlt : lab c < lab c') (ζ ζ' : Link n' → Lg.𝔤) (K B : ℝ) (hB0 : 0 ≤ B)
    (hK : ∑ l, ‖Ec Lg R m U N lab r c' ζ' l‖ ^ 2 ≤ K * ∑ l, ‖ζ' l‖ ^ 2)
    (hB : ∀ l : Link n', N * (r - 1) ≤ Cube.dst l.1 (cellRoot N c) →
      ‖(Ec Lg R m U N lab r c ζ - ownVec Lg N lab c ζ) l‖ ≤ B) :
    |Ext.Hb Lg R m U (Ec Lg R m U N lab r c ζ) (Ec Lg R m U N lab r c' ζ')| ≤
      B * Real.sqrt (3 * (2 * ((r + 2) * N) + 1) ^ 3) * (Cup * Real.sqrt (K * ∑ l, ‖ζ' l‖ ^ 2)) := by
  rw [cross_reduce Lg R m U N lab r hcoer hN hd hRN hn2 hbig hr c c' hlt ζ ζ']
  set y := Ec Lg R m U N lab r c' ζ' with hy
  set y2 := y - cutIn Lg N lab r c y with hy2
  set y0 := Ec Lg R m U N lab r c ζ - ownVec Lg N lab c ζ with hy0
  rw [Ext.Hb_symm Lg R m U y0 y2, Hb_eq_rv Lg R m U y2 y0]
  set Om : Finset (Link n') := Finset.univ.filter fun l => Cube.dst (cellRoot N c') l.1 ≤ (r + 2) * N with hOm
  have key : ∀ l, rv Lg R m U y2 l ≠ 0 → l ∈ Om ∧ ‖y0 l‖ ≤ B := by
    intro l hl
    obtain ⟨l', hl'0, hll'⟩ := rv_local Lg R m U y2 hn2 l hl
    obtain ⟨hyl', hfar⟩ := cutOut_support Lg R m U N lab r hcoer hN hd c c' hlt ζ' l' hl'0
    obtain ⟨v, hv, -, hvl⟩ := Ec_support Lg R m U N lab r hcoer hN hd c' ζ' l' hyl'
    rw [mem_Ball] at hv
    have hnear := cell_near' N hN hd r hbig v c' hv l' hvl
    have tri1 := dst_tri l.1 l'.1 (cellRoot N c')
    have tri2 := dst_tri l'.1 l.1 (cellRoot N c)
    have hs1 : Cube.dst l'.1 l.1 = Cube.dst l.1 l'.1 := Cube.dst_symm _ _
    have hs2 : Cube.dst (cellRoot N c') l.1 = Cube.dst l.1 (cellRoot N c') := Cube.dst_symm _ _
    have h4 : N * 4 ≤ N * r := Nat.mul_le_mul_left N hr
    have e3 : N * (r - 1) + N = N * r := by
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      simp; ring
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hB l ?_⟩
    · have : (r + 2) * N = (r + 1) * N + N := by ring
      omega
    · omega
  have hsum : |∑ l, inner ℝ (y0 l) (rv Lg R m U y2 l)| ≤
      ∑ l ∈ Om, B * ‖rv Lg R m U y2 l‖ := by
    calc |∑ l, inner ℝ (y0 l) (rv Lg R m U y2 l)|
        ≤ ∑ l, |inner ℝ (y0 l) (rv Lg R m U y2 l)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l ∈ Om, |inner ℝ (y0 l) (rv Lg R m U y2 l)| := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
          by_contra h
          have : rv Lg R m U y2 l ≠ 0 := by
            intro h0; apply h; simp [h0]
          exact hl (key l this).1
      _ ≤ ∑ l ∈ Om, B * ‖rv Lg R m U y2 l‖ := by
          refine Finset.sum_le_sum fun l _ => ?_
          by_cases h0 : rv Lg R m U y2 l = 0
          · simp [h0]
          · exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (key l h0).2 (norm_nonneg _))
  have hcard : (Om.card : ℝ) ≤ 3 * (2 * ((r + 2) * N) + 1) ^ 3 := by
    have := Cube.card_near (Finset.univ : Finset (Site n' × Fin 3)) (cellRoot N c') ((r + 2) * N)
    exact_mod_cast this
  have hcs : (∑ l ∈ Om, ‖rv Lg R m U y2 l‖) ≤ Real.sqrt (Om.card) *
      Real.sqrt (∑ l, ‖rv Lg R m U y2 l‖ ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    have := Finset.sum_mul_sq_le_sq_mul_sq Om (fun _ => (1 : ℝ)) fun l => ‖rv Lg R m U y2 l‖
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  have hrv := rv_l2 Lg R m U y2 hP Cup hC hUp
  have hy2le : ∑ l, ‖y2 l‖ ^ 2 ≤ K * ∑ l, ‖ζ' l‖ ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun l _ => ?_) hK
    simp only [hy2, Pi.sub_apply, cutIn]
    split_ifs <;> simp
  have hsq : Real.sqrt (∑ l, ‖rv Lg R m U y2 l‖ ^ 2) ≤ Cup * Real.sqrt (K * ∑ l, ‖ζ' l‖ ^ 2) := by
    rw [← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hrv.trans (by rw [← mul_assoc]; nlinarith [hy2le, sq_nonneg Cup]))
  calc |∑ l, inner ℝ (y0 l) (rv Lg R m U y2 l)| ≤ ∑ l ∈ Om, B * ‖rv Lg R m U y2 l‖ := hsum
    _ = B * ∑ l ∈ Om, ‖rv Lg R m U y2 l‖ := by rw [Finset.mul_sum]
    _ ≤ B * (Real.sqrt (Om.card) * Real.sqrt (∑ l, ‖rv Lg R m U y2 l‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hB0
    _ ≤ B * (Real.sqrt (3 * (2 * ((r + 2) * N) + 1) ^ 3) * (Cup * Real.sqrt (K * ∑ l, ‖ζ' l‖ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hcard) hsq
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hB0
    _ = _ := by ring

end Blk
end Lat3
end UVLean
