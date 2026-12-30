/- Reply 22, A6 (second half), part 7: `L⁰` is bounded below on free links, for `V` with small plaquettes.
No `sorry`. -/
import LongTable.S10g3

namespace UVLean
namespace Lat3
namespace Blk
open Cube7

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

section
variable [T2Space G] [SecondCountableTopology G] [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)]

/-- **A6, second half.**  If all plaquettes of the coarse configuration `V` have `dist1 ≤ s`, with
`144 (8πρ)² N⁷ (N+1)³ (2 C s)² ≤ 1`, then for every `x` supported on free links
`Σ_l |x_l|² ≤ 36 (8πρ)² N⁷ (N+1)³ ‖L⁰x‖²`, where `L⁰ = L⁰(·; U(1,V))`. -/
theorem A6_lower (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (hn2 : ∀ i, 2 ≤ n i) (V : Conf n G) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : ∀ z I, Lg.dist1 (hol V z I) ≤ s) (x : Link n' → Lg.𝔤)
    (hx : ∀ l, ¬ isFree N l → x l = 0)
    (hsmall : 144 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (E.C * (2 * s)) ^ 2 ≤ 1) :
    ∑ l : Link n', ‖x l‖ ^ 2 ≤
      36 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 *
        Cov.sq (Ext.L0 Lg (Ucfg N (1 : Link n' → G) V) x) := by
  refine sum_x_sq_gen Lg E E3 hρ N hN h hn V x hx (2 * s) (by positivity) (fun q => ?_) hsmall
  refine ⟨kbox V q 1, fun u μ hu hμ => ?_⟩
  have hbox := box_gauge Lg E V q 1 (fun i => by have := hn2 i; omega) s hs0
    (fun a b c _ _ _ => hs _ _) (fun a b c _ _ _ => hs _ _) (fun a b c _ _ _ => hs _ _)
    (u 0, u 1, u 2) μ (by
      have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
      fin_cases μ <;> simp [okLink, stp] at hμ ⊢ <;> omega)
  have e : Cube7.csite q (u 0, u 1, u 2) = fun i => q i + ((u i : ℕ) : ZMod (n i)) := by
    funext i; fin_cases i <;> simp [Cube7.csite]
  rw [e] at hbox
  simpa using hbox

end

end Blk
end Lat3
end UVLean
