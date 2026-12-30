/- Reply 21, job B (part 5): comb paths as walks in the flat cube. No `sorry`. -/
import LongTable.S8b4
import LongTable.S7c7

namespace UVLean
namespace Lat3
namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

theorem stp_iter0 (i : ℕ) (u : Pos) : (stp 0)^[i] u = (u.1 + i, u.2.1, u.2.2) := by
  induction i generalizing u with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply, ih]; simp [stp]; omega

theorem stp_iter1 (i : ℕ) (u : Pos) : (stp 1)^[i] u = (u.1, u.2.1 + i, u.2.2) := by
  induction i generalizing u with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply, ih]; simp [stp]; omega

theorem stp_iter2 (i : ℕ) (u : Pos) : (stp 2)^[i] u = (u.1, u.2.1, u.2.2 + i) := by
  induction i generalizing u with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply, ih]; simp [stp]; omega

/-- a straight leg as a walk -/
theorem walk_leg (L : LF G) (W : ℕ) (μ : Fin 3) (k : ℕ) :
    ∀ u : Pos, (∀ i < k, okLink W ((stp μ)^[i] u) μ) →
      Walk L W u ((stp μ)^[k] u) (((List.range k).map fun i => lk L ((stp μ)^[i] u) μ).prod) k := by
  induction k with
  | zero => intro u _; simpa using Walk.nil (L := L) (W := W) u
  | succ k ih =>
    intro u hok
    have h1 : okLink W u μ := by simpa using hok 0 (by omega)
    have h2 := ih (stp μ u) (fun i hi => by
      have := hok (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    have := Walk.fwd u μ _ _ _ h1 h2
    rw [Function.iterate_succ_apply]
    rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
    simp only [Function.iterate_zero, id_eq, Function.comp_def, Function.iterate_succ_apply]
    exact this

/-- the comb path from the base point `t` to `t + (a,b,c)` as a walk -/
theorem walk_comb (L : LF G) (W : ℕ) (t : Pos) (a b c : ℕ)
    (h1 : t.1 + a ≤ W) (h2 : t.2.1 + b ≤ W) (h3 : t.2.2 + c ≤ W) :
    Walk L W t (t.1 + a, t.2.1 + b, t.2.2 + c)
      (hh (fun a' b' c' κ => L (t.1 + a') (t.2.1 + b') (t.2.2 + c') κ) a b c) (a + b + c) := by
  have w1 := walk_leg L W 0 a t (fun i hi => by
    simp only [okLink, stp_iter0, stp]; refine ⟨?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega)
  have w2 := walk_leg L W 1 b ((stp 0)^[a] t) (fun i hi => by
    simp only [okLink, stp_iter0, stp_iter1, stp]; refine ⟨?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega)
  have w3 := walk_leg L W 2 c ((stp 1)^[b] ((stp 0)^[a] t)) (fun i hi => by
    simp only [okLink, stp_iter0, stp_iter1, stp_iter2, stp]; refine ⟨?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega)
  have w := Walk.append (Walk.append w1 w2) w3
  simp only [stp_iter0, stp_iter1, stp_iter2] at w
  unfold hh
  simp only [lk, stp_iter0, stp_iter1, stp_iter2] at w ⊢
  exact w

end Cube7
end Lat3
end UVLean
