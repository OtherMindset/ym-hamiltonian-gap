/- Section 7, job A3 (part 1): the comb gauge `h` on the cube `{0..W}³`, and the plaquettes.  No `sorry`. -/
import LongTable.S7a5

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G]

/-- the link `(a,b,c) → (a,b,c)+e_μ` of a field on `ℕ³` -/
abbrev LF (G : Type) := ℕ → ℕ → ℕ → Fin 3 → G

/-- the three plaquettes at `(a,b,c)` in the planes `12, 13, 23` -/
def P12 (L : LF G) (a b c : ℕ) : G := L a b c 0 * L (a + 1) b c 1 * (L a (b + 1) c 0)⁻¹ * (L a b c 1)⁻¹
def P13 (L : LF G) (a b c : ℕ) : G := L a b c 0 * L (a + 1) b c 2 * (L a b (c + 1) 0)⁻¹ * (L a b c 2)⁻¹
def P23 (L : LF G) (a b c : ℕ) : G := L a b c 1 * L a (b + 1) c 2 * (L a b (c + 1) 1)⁻¹ * (L a b c 2)⁻¹

/-- the holonomy of the comb path from the origin to `(a,b,c)`: direction 1 first, then 2, then 3 -/
def hh (L : LF G) (a b c : ℕ) : G :=
  ((List.range a).map fun i => L i 0 0 0).prod * ((List.range b).map fun j => L a j 0 1).prod *
    ((List.range c).map fun k => L a b k 2).prod

/-- the gauge transform of `L` by a function `h` of the sites -/
def gt (h : ℕ → ℕ → ℕ → G) (L : LF G) : LF G := fun a b c μ =>
  h a b c * L a b c μ * (match μ with
    | 0 => h (a + 1) b c
    | 1 => h a (b + 1) c
    | 2 => h a b (c + 1))⁻¹

/-- the comb-gauge-transformed field -/
def Lh (L : LF G) : LF G := gt (hh L) L

theorem Lh_2 (L : LF G) (a b c : ℕ) : Lh L a b c 2 = 1 := by
  unfold Lh gt hh
  simp only [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  group

theorem Lh_1_zero (L : LF G) (a b : ℕ) : Lh L a b 0 1 = 1 := by
  unfold Lh gt hh
  simp only [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, List.range_zero, List.prod_nil, List.map_nil]
  group

theorem Lh_0_zero (L : LF G) (a : ℕ) : Lh L a 0 0 0 = 1 := by
  unfold Lh gt hh
  simp only [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, List.range_zero]
  group

theorem gt_P12 (h : ℕ → ℕ → ℕ → G) (L : LF G) (a b c : ℕ) :
    P12 (gt h L) a b c = h a b c * P12 L a b c * (h a b c)⁻¹ := by
  unfold P12 gt; group

theorem gt_P13 (h : ℕ → ℕ → ℕ → G) (L : LF G) (a b c : ℕ) :
    P13 (gt h L) a b c = h a b c * P13 L a b c * (h a b c)⁻¹ := by
  unfold P13 gt; group

theorem gt_P23 (h : ℕ → ℕ → ℕ → G) (L : LF G) (a b c : ℕ) :
    P23 (gt h L) a b c = h a b c * P23 L a b c * (h a b c)⁻¹ := by
  unfold P23 gt; group

end Cube7

end Lat3
end UVLean
