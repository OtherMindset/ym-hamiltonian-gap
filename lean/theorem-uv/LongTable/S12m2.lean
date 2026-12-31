/- Reply 30: the local functional `Ψ` on a cube configuration.  `x^♭` is the cell-wise Dirichlet minimiser.
No `sorry`. -/
import LongTable.S12m1
import LongTable.S12k9
import LongTable.S11j1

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

/-- the reference torus `n₀` with all sides `N (2ϱ+6)` -/
def tor0 (N ϱ : ℕ) : Tor := fun _ => N * (2 * ϱ + 6)

instance (N ϱ : ℕ) [NeZero N] (i : Fin 3) : NeZero (tor0 N ϱ i) := ⟨by simp [tor0]; exact NeZero.ne N⟩

theorem tor0_div (N ϱ : ℕ) [NeZero N] (i : Fin 3) : tor0 N ϱ i / N = 2 * ϱ + 6 := by
  simp [tor0, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne N))]

instance (N ϱ : ℕ) [NeZero N] (i : Fin 3) : NeZero (tor0 N ϱ i / N) := ⟨by rw [tor0_div]; omega⟩

theorem tor0_dvd (N ϱ : ℕ) (i : Fin 3) : N ∣ tor0 N ϱ i := ⟨2 * ϱ + 6, rfl⟩

/-- the central cell of `n₀` -/
def cen (N ϱ : ℕ) [NeZero N] : Cube.CS (tor0 N ϱ) N := fun _ => ((ϱ : ℕ) : ZMod _)

/-- all links within `s₀` of `1` -/
def Small {n' : Tor} (s0 : ℝ) (U : Conf n' G) : Prop := ∀ l, Lg.dist1 (U l) ≤ s0

/-- the cell-wise Dirichlet minimiser `x^{(c)}` over `𝓧_{B_r(c)}` (zero if there is none) -/
noncomputable def xloc {n' : Tor} [∀ i, NeZero (n' i)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U : Conf n' G)
    (N : ℕ) [∀ i, NeZero (n' i / N)] (r : ℕ) (c : Cube.CS n' N) : Link n' → Lg.𝔤 :=
  if h : ∃ x, DirStat Lg R m g U N (Ball N r c) x then Classical.choose h else 0

/-- `x^♭_e = x^{(c(e))}_e` -/
noncomputable def xfl {n' : Tor} [∀ i, NeZero (n' i)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U : Conf n' G)
    (N : ℕ) [∀ i, NeZero (n' i / N)] (r : ℕ) : Link n' → Lg.𝔤 := fun l =>
  xloc Lg R m g U N r (csS (n := cn n' N) N l.1) l

/-- the small-layer package of a configuration (reply 30, `inst`, small layer): coercivity on every
`𝓧_{S_c}` for every ordering, positivity and coercivity of `H_V` on free links, existence of the cell-wise minimisers -/
structure Pkg {n' : Tor} [∀ i, NeZero (n' i)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (N r : ℕ)
    [∀ i, NeZero (n' i / N)] (U : Conf n' G) : Prop where
  coer : ∀ lab : Cube.CS n' N → ℝ, Function.Injective lab →
    ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y
  cz : ∃ Cz : ℝ, 0 < Cz ∧ (∀ y, 0 ≤ Ext.Hb Lg R m U y y) ∧
    ∀ x : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) → ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m U x x
  ex : ∀ c : Cube.CS n' N, ∃ x, DirStat Lg R m g U N (Ball N r c) x

/-- the small layer holds for every small configuration of `n₀` (this is what `inst` proves from `Num`) -/
def SmallFam (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (N r : ℕ) (n' : Tor) [∀ i, NeZero (n' i)]
    [∀ i, NeZero (n' i / N)] (s0 : ℝ) : Prop :=
  ∀ U : Conf n' G, Small Lg s0 U → Pkg Lg R m g N r U

section psi
variable (N : ℕ) [NeZero N] (ϱ R r k0 : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
  (ω : (CubeLink R → G) → ℝ) (g s0 : ℝ) (hf : SmallFam Lg R m g N r (tor0 N ϱ) s0)

/-- the label of an ordering -/
noncomputable def labσ {n' : Tor} [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)]
    (σ : Cube.CS n' N ≃ Fin (Fintype.card (Cube.CS n' N))) : Cube.CS n' N → ℝ := fun c => ((σ c : ℕ) : ℝ)

theorem labσ_inj {n' : Tor} [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)]
    (σ : Cube.CS n' N ≃ Fin (Fintype.card (Cube.CS n' N))) : Function.Injective (labσ N σ) := by
  intro a b h
  simp only [labσ, Nat.cast_inj] at h
  exact σ.injective (Fin.ext h)

include hf in
/-- the average over orderings of `A_{c₀}^σ`, for a small `n₀`-configuration -/
noncomputable def PsiSmall (U : Conf (tor0 N ϱ) G) (hU : Small Lg s0 U) : ℝ :=
  (1 / (Fintype.card (Cube.CS (tor0 N ϱ) N ≃ Fin (Fintype.card (Cube.CS (tor0 N ϱ) N))) : ℝ)) *
    ∑ σ : Cube.CS (tor0 N ϱ) N ≃ Fin (Fintype.card (Cube.CS (tor0 N ϱ) N)),
      Acell Lg N R m U (labσ N σ) r ((hf U hU).coer (labσ N σ) (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N))
        (tor0_dvd N ϱ) (labσ_inj N σ) jf ω g (xfl Lg R m g U N r) σ k0 (cen N ϱ)

/-- the box width in fine units -/
def boxW (N ϱ : ℕ) : ℕ := N * (2 * ϱ + 1)

theorem Small_one (hs : 0 ≤ s0) (n' : Tor) : Small Lg s0 (fun _ : Link n' => (1 : G)) := by
  intro l
  have : Lg.dist1 (1 : G) = 0 := Lg.dist1_one
  simp [this, hs]

include hf in
/-- **`Ψ`** of a cube configuration `L`: the average of `A_{c₀}^σ` for `V̂(L)` if `V̂(L)` is small, else `Ψ(1)` -/
noncomputable def Psi (hs : 0 ≤ s0) (L : LF G) : ℝ :=
  if h : Small Lg s0 (Vhat L (boxW N ϱ) 0) then PsiSmall Lg N ϱ R r k0 m jf ω g s0 hf _ h
  else PsiSmall Lg N ϱ R r k0 m jf ω g s0 hf _ (Small_one Lg s0 hs _)

end psi
end Blk
end Lat3
end UVLean
