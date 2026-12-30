/- Reply 21, job B (part 9): the crossing case of B3, identification of the pieces. No `sorry`. -/
import LongTable.S8b8

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open Cube7

theorem pathU_eq_hh (N : ℕ) (U : Conf n' G) (z : Site n') (q : Site n) (hq : csS N z = q) :
    pathU (n := n) N U z = hh (toLF (pull n' (embSite N n' q) U)) (rm N z 0) (rm N z 1) (rm N z 2) := by
  rw [pathU_cell N U z q hq]
  unfold Hc rmv
  simp

theorem link_eq (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (U : Conf n' G)
    (q : Site n) (l : Link n') (hl : csS N l.1 = q) :
    U l = toLF (pull n' (embSite N n' q) U) (rm N l.1 0) (rm N l.1 1) (rm N l.1 2) l.2 := by
  have e := site_of_cell N hN h hn l.1 q hl
  rw [toLF_eq _ _ _ _ (rmv N l.1) rfl rfl rfl]
  unfold pull
  rw [← e]

theorem line_eq (N : ℕ) (U : Conf n' G) (q : Site n) (μ : Fin 3) (i : ℕ) :
    U (embSite N n' q + i • ee n' μ, μ) =
      lk (toLF (pull n' (embSite N n' q) U)) ((stp μ)^[i] ((0 : ℕ), (0 : ℕ), (0 : ℕ))) μ := by
  unfold lk
  rw [toLF_eq _ _ _ _ (i • eZ μ)]
  · unfold pull; rw [dsp_nsmul, dsp_eZ]
  · have := congrFun (iter_vec μ i) 0
    simpa using this.symm
  · have := congrFun (iter_vec μ i) 1
    simpa using this.symm
  · have := congrFun (iter_vec μ i) 2
    simpa using this.symm

theorem shifted_field (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (U : Conf n' G) (q : Site n) (μ : Fin 3) :
    toLF (pull n' (embSite N n' (shift μ q)) U) =
      fun a b c κ => toLF (pull n' (embSite N n' q) U)
        (((stp μ)^[N] ((0 : ℕ), (0 : ℕ), (0 : ℕ))).1 + a) (((stp μ)^[N] ((0 : ℕ), (0 : ℕ), (0 : ℕ))).2.1 + b)
        (((stp μ)^[N] ((0 : ℕ), (0 : ℕ), (0 : ℕ))).2.2 + c) κ := by
  haveI : ∀ i, NeZero (n i) := fun i => ⟨(hn i).ne'⟩
  haveI : ∀ i, NeZero (n' i) := fun i => ⟨by rw [h i]; exact (Nat.mul_pos hN (hn i)).ne'⟩
  funext a b c κ
  set t := (stp μ)^[N] ((0 : ℕ), (0 : ℕ), (0 : ℕ)) with ht
  have hv : (fun i => ![((t.1 + a : ℕ) : ℤ), ((t.2.1 + b : ℕ) : ℤ), ((t.2.2 + c : ℕ) : ℤ)] i) =
      N • eZ μ + (fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i) := by
    have := iter_vec μ N
    funext i
    have hi := congrFun this i
    rw [← ht] at hi
    fin_cases i <;> simp at hi ⊢ <;> omega
  rw [toLF_eq _ _ _ _ (N • eZ μ + (fun i => ![(a : ℤ), (b : ℤ), (c : ℤ)] i)) (congrFun hv 0).symm
    (congrFun hv 1).symm (congrFun hv 2).symm]
  unfold toLF pull
  simp only [dsp_add', dsp_nsmul, dsp_eZ, embSite_shift N h, add_assoc]

end Blk
end Lat3
end UVLean
