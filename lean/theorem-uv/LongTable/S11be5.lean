/- Reply 29, B3 geometry 5: the sets `Sup`, `Sup₀`, `Zs`, `Bs`, `Pc`, `Bd` of the box-gauge lift, defined by
cell distance from `c0`, and the inclusions that stage 1 needs. No `sorry`. -/
import LongTable.S11be4
import LongTable.S11aa5
import LongTable.Loc3
import LongTable.S11bd6

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

variable {n' : Tor} [∀ i, NeZero (n' i)]

/-- fine links whose root cell is within `ρ` of `c0` -/
noncomputable def flS (N : ℕ) [∀ i, NeZero (n' i / N)] (c0 : CS n' N) (ρ : ℕ) : Finset (Link n') :=
  Finset.univ.filter fun l => Cube.cdc (csS (n := cn n' N) N l.1) c0 ≤ ρ

noncomputable def fsS (N : ℕ) [∀ i, NeZero (n' i / N)] (c0 : CS n' N) (ρ : ℕ) : Finset (Site n') :=
  Finset.univ.filter fun z => Cube.cdc (csS (n := cn n' N) N z) c0 ≤ ρ

noncomputable def cbS (N : ℕ) [∀ i, NeZero (n' i / N)] (c0 : CS n' N) (ρ : ℕ) : Finset (Link (cn n' N)) :=
  Finset.univ.filter fun b => Cube.cdc b.1 c0 ≤ ρ

noncomputable def cpS (N : ℕ) [∀ i, NeZero (n' i / N)] (c0 : CS n' N) (ρ : ℕ) : Finset (CS n' N × Fin 3) :=
  Finset.univ.filter fun p => Cube.cdc p.1 c0 ≤ ρ

theorem cdc_shift_coarse [∀ i, NeZero (n' i / N)] (h2 : ∀ i, 2 ≤ n' i / N) (c : CS n' N) (μ : Fin 3) :
    Cube.cdc (shift (n := cn n' N) μ c) c ≤ 1 := by
  unfold Cube.cdc
  refine Finset.sup_le fun i _ => ?_
  show cd (n' i / N) ((shift (n := cn n' N) μ c) i - c i) ≤ 1
  by_cases h : i = μ
  · subst h
    have : (shift (n := cn n' N) i c) i - c i = (1 : ZMod (n' i / N)) := by
      simp [shift, ee]
    rw [this]; exact cd_one _ (h2 i)
  · have : (shift (n := cn n' N) μ c) i - c i = 0 := by
      simp [shift, ee, Pi.single_eq_of_ne h]
    rw [this]; simp [cd]

theorem cdc_cshift [∀ i, NeZero (n' i / N)] (h2 : ∀ i, 2 ≤ n' i / N) (c : CS n' N) (μ : Fin 3) :
    Cube.cdc (Cube.cshift μ c) c ≤ 1 := by
  rw [cshift_eq]; exact cdc_shift_coarse h2 c μ

theorem cdc_gf [∀ i, NeZero (n' i / N)] (h2 : ∀ i, 2 ≤ n' i / N) (q : CS n' N) (y : Fin 3 × Bool) :
    Cube.cdc (gf (q, y)).1 q ≤ 1 := by
  unfold gf
  by_cases hb : y.2
  · simp only [if_pos hb]; exact cdc_cshift h2 q _
  · simp only [if_neg hb]; simp [Cube.cdc, cd]

end Blk
end Lat3
end UVLean
