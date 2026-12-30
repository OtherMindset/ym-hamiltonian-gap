/- Reply 27, B3: the cut field and the region `D`.  No `sorry`. -/
import LongTable.S11aa5
import LongTable.Dist

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

variable {n' : Tor} [∀ i, NeZero (n' i)]

theorem n4_of (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hge : ∀ i, 4 ≤ n' i / N) (i : Fin 3) :
    4 ≤ n' i := by
  have h1 := hge i
  have h2 := Nat.div_mul_cancel (hd i)
  nlinarith

/-- the three base points of the four links of a plaquette are within 1 of `u.1` -/
theorem dT_near (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hge : ∀ i, 4 ≤ n' i / N)
    (y : Link n' → ℝ) (u : Site n' × Fin 3) (h : dT y u ≠ 0) :
    ∃ l : Link n', Cube.dst l.1 u.1 ≤ 1 ∧ y l ≠ 0 := by
  have h4 := n4_of N hN hd hge
  by_contra hcon
  push Not at hcon
  apply h
  unfold dT
  have e1 := hcon (u.1, (planeDirs u.2).1) (by rw [Cube.dst_self]; omega)
  have e2 := hcon (shift (planeDirs u.2).1 u.1, (planeDirs u.2).2) (Cube.dst_shift h4 _ _)
  have e3 := hcon (shift (planeDirs u.2).2 u.1, (planeDirs u.2).1) (Cube.dst_shift h4 _ _)
  have e4 := hcon (u.1, (planeDirs u.2).2) (by rw [Cube.dst_self]; omega)
  rw [e1, e2, e3, e4]; ring

theorem y_near (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) [∀ i, NeZero (n' i / N)]
    (r : ℕ) (hbig : ∀ i, 2 * ((r + 1) * N) ≤ n' i) (c0 : Cube.CS n' N)
    (y : Link n' → ℝ) (hy : XS N (Ball N r c0) y) (l : Link n') (hl : y l ≠ 0) :
    Cube.dst l.1 (cellRoot N c0) ≤ (r + 1) * N := by
  have hq : csS (n := cn n' N) N l.1 ∈ Ball N r c0 := by
    by_contra hq
    exact hl (hy.2 _ hq l (own_link N hN hd l))
  exact cell_near' N hN hd r hbig _ c0 ((mem_Ball N r c0 _).1 hq) l (own_link N hN hd l)

/-- `D` contains every plaquette related by `m` to one seen by a field of `𝓧_S` -/
theorem hD_geom (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hge : ∀ i, 4 ≤ n' i / N)
    [∀ i, NeZero (n' i / N)] (R : ℕ)
    (r : ℕ) (hbig : ∀ i, 2 * ((r + 1) * N) ≤ n' i) (c0 : Cube.CS n' N)
    (m : (Site n' × Fin 3) → (Site n' × Fin 3) → ℝ) (hrange : ∀ u v, R < Cube.dst u.1 v.1 → m u v = 0)
    (y : Link n' → ℝ) (hy : XS N (Ball N r c0) y) (u v : Site n' × Fin 3)
    (hu : dT y u ≠ 0) (hm : m u v ≠ 0) :
    Cube.dst v.1 (cellRoot N c0) ≤ (r + 1) * N + 1 + R := by
  obtain ⟨l, hl1, hl2⟩ := dT_near N hN hd hge y u hu
  have h1 := y_near N hN hd r hbig c0 y hy l hl2
  have h2 : Cube.dst u.1 v.1 ≤ R := by
    by_contra hcon; push Not at hcon; exact hm (hrange u v hcon)
  have t1 := Cube.dst_tri v.1 u.1 (cellRoot N c0)
  have t2 := Cube.dst_tri u.1 l.1 (cellRoot N c0)
  have s1 := Cube.dst_symm u.1 l.1
  have s2 := Cube.dst_symm v.1 u.1
  omega

/-- the cut field -/
noncomputable def cutF (N : ℕ) [∀ i, NeZero (n' i / N)] (S : Finset (Cube.CS n' N)) (xt : Link n' → ℝ) : Link n' → ℝ :=
  fun l => if ∃ c' : Cube.CS n' N, c' ∉ S ∧ linkInClosedCell N c' l then 0 else xt l

theorem cutF_XS (N : ℕ) [∀ i, NeZero (n' i / N)] (S : Finset (Cube.CS n' N)) (xt : Link n' → ℝ) (hxt : XS N Finset.univ xt) :
    XS N S (cutF N S xt) := by
  refine ⟨fun l hl => ?_, fun c hc l hl => ?_⟩
  · unfold cutF; rw [hxt.1 l hl]; simp
  · unfold cutF; rw [if_pos ⟨c, hc, hl⟩]

theorem cutF_eq_near (N : ℕ) (hN : 0 < N) (hd : ∀ i, N ∣ n' i) [∀ i, NeZero (n' i / N)]
    (r : ℕ) (hbig : ∀ i, 2 * ((r + 1) * N) ≤ n' i) (c0 : Cube.CS n' N) (xt : Link n' → ℝ)
    (l : Link n') (hl : Cube.dst l.1 (cellRoot N c0) < r * N) :
    cutF N (Ball N r c0) xt l = xt l := by
  unfold cutF
  rw [if_neg]
  rintro ⟨c', hc', hlc⟩
  have h1 : r + 1 ≤ Cube.cdc c' c0 := by
    by_contra hh; push Not at hh
    exact hc' ((mem_Ball N r c0 c').2 (by omega))
  have h2 := cell_far N hN hd c' c0 l hlc
  have : N * (r + 1) ≤ N * Cube.cdc c' c0 := Nat.mul_le_mul_left N h1
  nlinarith

end Blk
end Lat3
end UVLean
