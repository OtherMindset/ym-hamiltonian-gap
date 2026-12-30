/- Reply 27, B3: pointwise values of the source `J`.  No `sorry`. -/
import LongTable.S11aa7

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

variable {n' : Tor} [∀ i, NeZero (n' i)]

theorem dT_congr_near (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hge : ∀ i, 4 ≤ n' i / N)
    (f g : Link n' → ℝ) (u : Site n' × Fin 3) (h : ∀ l : Link n', Cube.dst l.1 u.1 ≤ 1 → f l = g l) :
    dT f u = dT g u := by
  have h4 := n4_of N hN hd hge
  unfold dT
  rw [h (u.1, (planeDirs u.2).1) (by rw [Cube.dst_self]; omega),
    h (shift (planeDirs u.2).1 u.1, (planeDirs u.2).2) (Cube.dst_shift h4 _ _),
    h (shift (planeDirs u.2).2 u.1, (planeDirs u.2).1) (Cube.dst_shift h4 _ _),
    h (u.1, (planeDirs u.2).2) (by rw [Cube.dst_self]; omega)]

theorem dT_abs_le (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hge : ∀ i, 4 ≤ n' i / N)
    (f : Link n' → ℝ) (b : ℝ) (u : Site n' × Fin 3)
    (h : ∀ l : Link n', Cube.dst l.1 u.1 ≤ 1 → |f l| ≤ b) : |dT f u| ≤ 4 * b := by
  have h4 := n4_of N hN hd hge
  unfold dT
  have e1 := h (u.1, (planeDirs u.2).1) (by rw [Cube.dst_self]; omega)
  have e2 := h (shift (planeDirs u.2).1 u.1, (planeDirs u.2).2) (Cube.dst_shift h4 _ _)
  have e3 := h (shift (planeDirs u.2).2 u.1, (planeDirs u.2).1) (Cube.dst_shift h4 _ _)
  have e4 := h (u.1, (planeDirs u.2).2) (by rw [Cube.dst_self]; omega)
  rw [abs_le] at e1 e2 e3 e4 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]

/-- inner plaquettes: the cut changes nothing -/
theorem J_inner (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hge : ∀ i, 4 ≤ n' i / N)
    [∀ i, NeZero (n' i / N)] (r : ℕ) (hbig : ∀ i, 2 * ((r + 1) * N) ≤ n' i) (c0 : Cube.CS n' N)
    (xt : Link n' → ℝ) (u : Site n' × Fin 3)
    (hu : Cube.dst u.1 (cellRoot N c0) + 1 < r * N) :
    dT (cutF N (Ball N r c0) xt) u = dT xt u := by
  refine dT_congr_near N hN hd hge _ _ u (fun l hl => ?_)
  refine cutF_eq_near N hN hd r hbig c0 xt l ?_
  have := Cube.dst_tri l.1 u.1 (cellRoot N c0)
  omega

end Blk
end Lat3
end UVLean
