/- Reply 28 (B3 lift), step 2: the field `A = a^♯` (Lie-valued), the flat solution `x¹` and its
colour components satisfy the flat stationarity equation of `flat_claim`. No `sorry`. -/
import LongTable.S11bb1
import LongTable.S11aa14
import LongTable.S11h2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n n' : Tor} [∀ i, NeZero (n' i)]

/-- the Lie-valued fine field `a^♯` -/
noncomputable def asharpL (N : ℕ) (a : Link n → Lg.𝔤) : Link n' → Lg.𝔤 := fun l =>
  if rm N l.1 l.2 + 1 = N then a (cl N l) else 0

theorem asharpL_inner (N : ℕ) (a : Link n → Lg.𝔤) (e : Lg.𝔤) :
    (fun l : Link n' => inner ℝ (asharpL Lg N a l) e) = asharp N (fun b => inner ℝ (a b) e) := by
  funext l
  unfold asharpL asharp
  split_ifs <;> simp

theorem XSL_comp {N : ℕ} {S : Finset (Cube.CS n' N)} (x : Link n' → Lg.𝔤) (hx : XSL Lg N S x) (e : Lg.𝔤) :
    XS N S (fun l => inner ℝ (x l) e) :=
  ⟨fun l hl => by simp [hx.1 l hl], fun c hc l hl => by simp [hx.2 c hc l hl]⟩

theorem XSL_smul_vec {N : ℕ} {S : Finset (Cube.CS n' N)} (y : Link n' → ℝ) (hy : XS N S y) (e : Lg.𝔤) :
    XSL Lg N S (fun l => y l • e) :=
  ⟨fun l hl => by simp [hy.1 l hl], fun c hc l hl => by simp [hy.2 c hc l hl]⟩

theorem x1_colour (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (hm : ∀ I J d, m I J d = m J I (-d))
    (N : ℕ) (S : Finset (Cube.CS n' N)) (A x1 : Link n' → Lg.𝔤)
    (hx1 : Estat Lg R m (1 : Conf n' G) N S A x1) (e : Lg.𝔤) (he : ‖e‖ = 1)
    (y : Link n' → ℝ) (hy : XS N S y) :
    Decay.dotP Finset.univ (Cube.dT y)
      (Decay.mulP Finset.univ (mP R m)
        (fun u => Cube.dT (fun l => inner ℝ (x1 l) e) u + Cube.dT (fun l => inner ℝ (A l) e) u)) = 0 := by
  have h := hx1.2 (fun l => y l • e) (XSL_smul_vec Lg y hy e)
  rw [Hb_scalar Lg R m hm e he (A + x1) y] at h
  have e1 : (fun l => inner ℝ ((A + x1) l) e) = fun l => inner ℝ (A l) e + inner ℝ (x1 l) e := by
    funext l; simp [inner_add_left]
  have e2 : Cube.dT (fun l => inner ℝ ((A + x1) l) e) =
      fun u => Cube.dT (fun l => inner ℝ (x1 l) e) u + Cube.dT (fun l => inner ℝ (A l) e) u := by
    rw [e1]; funext u; unfold Cube.dT; ring
  rw [e2] at h
  exact h

end Blk
end Lat3
end UVLean
