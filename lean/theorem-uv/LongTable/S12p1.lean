/- Reply 33: `Ψ` as a function of coarse cubes, with the coarse comb gauge `V̂_c = Vhat Lc (2ϱ+1) 0` and the fine
configuration `Ucfg N 1 V̂_c`.  No `sorry`. -/
import LongTable.S12o1
import LongTable.S12m6

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)

/-- the small-layer package for fine configurations `Ucfg N 1 V_c` of small coarse configurations -/
def SmallFamK (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (N r : ℕ) (n' : Tor) [∀ i, NeZero (n' i)]
    [∀ i, NeZero (n' i / N)] (s0 : ℝ) : Prop :=
  ∀ Vc : Conf (cn n' N) G, Small Lg s0 Vc → Pkg Lg R m g N r (Ucfg N (1 : Link n' → G) Vc)

section psi
variable (N : ℕ) [NeZero N] (ϱ R r k0 : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
  (ω : (CubeLink R → G) → ℝ) (g s0 : ℝ) (hf : SmallFamK Lg R m g N r (tor0 N ϱ) s0)

include hf in
/-- the average over orderings of `A_{c₀}^σ` for `Ucfg N 1 V_c`, `V_c` small on the coarse reference torus -/
noncomputable def PsiSmallK (Vc : Conf (cn (tor0 N ϱ) N) G) (hVc : Small Lg s0 Vc) : ℝ :=
  (1 / (Fintype.card (Cube.CS (tor0 N ϱ) N ≃ Fin (Fintype.card (Cube.CS (tor0 N ϱ) N))) : ℝ)) *
    ∑ σ : Cube.CS (tor0 N ϱ) N ≃ Fin (Fintype.card (Cube.CS (tor0 N ϱ) N)),
      Acell Lg N R m (Ucfg N (1 : Link (tor0 N ϱ) → G) Vc) (labσ N σ) r ((hf Vc hVc).coer (labσ N σ) (labσ_inj N σ))
        (Nat.pos_of_ne_zero (NeZero.ne N)) (tor0_dvd N ϱ) (labσ_inj N σ) jf ω g
        (xfl Lg R m g (Ucfg N (1 : Link (tor0 N ϱ) → G) Vc) N r) σ k0 (cen N ϱ)

include hf in
/-- **`Ψ(L_c)`** for a coarse cube configuration: average for `Ucfg N 1 V̂_c` if `V̂_c = Vhat Lc (2ϱ+1) 0` is
small, else `Ψ(1)` -/
noncomputable def PsiK (hs0 : 0 ≤ s0) (Lc : LF G) : ℝ :=
  if h : Small Lg s0 (Vhat Lc (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N))) then
    PsiSmallK Lg N ϱ R r k0 m jf ω g s0 hf _ h
  else PsiSmallK Lg N ϱ R r k0 m jf ω g s0 hf _ (Small_one Lg s0 hs0 _)

end psi

variable {n : Tor} [∀ i, NeZero (n i)] (N : ℕ) [NeZero N] [∀ i, NeZero (n i / N)]

/-- the cell whose `ϱ`-th neighbour in each direction is `c` -/
noncomputable def cOneK (ϱ R r k0 : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
    (ω : (CubeLink R → G) → ℝ) (g s0 : ℝ) (hs0 : 0 ≤ s0) (hf : SmallFamK Lg R m g N r (tor0 N ϱ) s0) : ℝ :=
  PsiK Lg N ϱ R r k0 m jf ω g s0 hf hs0 (fun _ _ _ _ => (1 : G))

/-- `ψ_c(V_c) = Ψ(V_c∘ι_c) − c₁` -/
noncomputable def psiK (ϱ R r k0 : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
    (ω : (CubeLink R → G) → ℝ) (g s0 : ℝ) (hs0 : 0 ≤ s0) (hf : SmallFamK Lg R m g N r (tor0 N ϱ) s0)
    (Vc : Conf (cn n N) G) (o : Cube.CS n N) : ℝ :=
  PsiK Lg N ϱ R r k0 m jf ω g s0 hf hs0 (boxLF Vc o) - cOneK Lg N ϱ R r k0 m jf ω g s0 hs0 hf

end Blk
end Lat3
end UVLean
