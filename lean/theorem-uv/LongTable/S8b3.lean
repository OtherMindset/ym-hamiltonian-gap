/- Reply 21, job B (part 3): B1, `dec U(h,V) = V`. No `sorry`. -/
import LongTable.S8b2

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem emb_digits (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (q : Site n) (μ : Fin 3) {i : ℕ}
    (hi : i < N) (j : Fin 3) :
    rm N (embSite N n' q + i • ee n' μ) j = (if j = μ then i else 0) ∧
    cs N (embSite N n' q + i • ee n' μ) j = (q j).val := by
  haveI : NeZero (n j) := ⟨(hn j).ne'⟩
  have hc := site_coord (n' := n') N i μ q j
  have hlt : N * (q j).val + (if j = μ then i else 0) < n' j := by
    rw [h j]
    have h1 := ZMod.val_lt (q j)
    have h2 : (if j = μ then i else 0) < N := by split_ifs <;> omega
    have : N * ((q j).val + 1) ≤ N * n j := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add] at this
    omega
  have hv : ((embSite N n' q + i • ee n' μ) j).val = N * (q j).val + (if j = μ then i else 0) := by
    rw [hc, ZMod.val_natCast_of_lt hlt]
  have h2 : (if j = μ then i else 0) < N := by split_ifs <;> omega
  have hd := dm N hN (q j).val _ h2
  refine ⟨?_, ?_⟩
  · simp only [rm, hv]; exact hd.2
  · simp only [cs, hv]; exact hd.1

/-- the straight line of a coarse link in the fine torus -/
theorem line_link (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (q : Site n)
    (μ : Fin 3) {i : ℕ} (hi : i < N) (hh : Link n' → G) (V : Conf n G) :
    Ucfg N hh V (embSite N n' q + i • ee n' μ, μ) = if i + 1 = N then V (q, μ) else 1 := by
  have hd := emb_digits N hN h hn q μ hi
  have rmj : ∀ j, rm N (embSite N n' q + i • ee n' μ) j = (if j = μ then i else 0) := fun j => (hd j).1
  have csq : csS N (embSite N n' q + i • ee n' μ) = q := by
    funext j
    haveI : NeZero (n j) := ⟨(hn j).ne'⟩
    simp only [csS, (hd j).2, ZMod.natCast_zmod_val]
  classical
  unfold Ucfg
  by_cases hl : i + 1 < N
  · have ht : isTree N (embSite N n' q + i • ee n' μ, μ) := by
      refine ⟨fun j hj => ?_, ?_⟩
      · simp only [rmj]; rw [if_neg (ne_of_gt hj)]
      · simp only [rmj]; simpa using hl
    rw [if_pos ht, if_neg (by omega)]
  · have hl' : i + 1 = N := by omega
    have ht : ¬ isTree N (embSite N n' q + i • ee n' μ, μ) := by
      intro ⟨_, h2⟩; simp only [rmj] at h2; simp at h2; omega
    have hc : isCross N (embSite N n' q + i • ee n' μ, μ) := by
      show rm N _ μ + 1 = N
      rw [rmj]; simpa using hl'
    have he : isEdge N (embSite N n' q + i • ee n' μ, μ) := by
      refine ⟨fun j hj => ?_, ?_⟩
      · simp only [rmj]; rw [if_neg hj]
      · simp only [rmj]; simpa using hl'
    rw [if_neg ht, if_pos hc, if_pos he, if_pos hl', one_mul]
    simp only [cl, csq]

/-- **B1.** `dec U(h,V) = V`. -/
theorem dec_Ucfg (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (hh : Link n' → G) (V : Conf n G) : dec N h (Ucfg N hh V) = V := by
  funext l
  obtain ⟨q, μ⟩ := l
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  unfold dec
  simp only
  rw [List.range_succ, List.map_append, List.prod_append]
  have h1 : ((List.range M).map fun i : ℕ => Ucfg (M + 1) hh V (embSite (M + 1) n' q + i • ee n' μ, μ)).prod = 1 := by
    apply List.prod_eq_one
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [line_link (M + 1) hN h hn q μ (by omega) hh V, if_neg (by omega)]
  rw [h1, one_mul]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [line_link (M + 1) hN h hn q μ (by omega) hh V, if_pos rfl]

end Blk
end Lat3
end UVLean
