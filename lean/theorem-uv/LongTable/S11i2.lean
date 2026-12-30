/- Reply 24, job B1, general `V` (part 2): `H_V` is local. No `sorry`. -/
import LongTable.S11i1
import LongTable.S10e4

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

theorem L0v_ne_zero (v : Conf n G) (x : Link n → Lg.𝔤) (z : Site n) (I : Fin 3) (h : L0 Lg v x z I ≠ 0) :
    ∃ l : Link n, x l ≠ 0 ∧ ∃ δ : Fin 3 → ℤ, (∀ i, -1 ≤ δ i ∧ δ i ≤ 1) ∧ z = l.1 + dsp n δ := by
  set μ := (planeDirs I).1
  set ν := (planeDirs I).2
  by_contra hcon
  push_neg at hcon
  have key : ∀ l : Link n, ∀ δ : Fin 3 → ℤ, (∀ i, -1 ≤ δ i ∧ δ i ≤ 1) → z = l.1 + dsp n δ → x l = 0 := by
    intro l δ hδ hz
    by_contra hx
    exact hcon l hx δ hδ hz
  have z0 : dsp n (0 : Fin 3 → ℤ) = 0 := by funext i; simp [dsp]
  have a1 : x (z, μ) = 0 := key (z, μ) 0 (fun i => by simp) (by rw [z0]; simp)
  have a2 : x (z, ν) = 0 := key (z, ν) 0 (fun i => by simp) (by rw [z0]; simp)
  have a3 : x (shift μ z, ν) = 0 := key (shift μ z, ν) _ (neg_single_range μ) (back_shift z μ)
  have a4 : x (shift ν z, μ) = 0 := key (shift ν z, μ) _ (neg_single_range ν) (back_shift z ν)
  apply h
  unfold L0
  rw [a1, a2, a3, a4]; simp

theorem qb_zero_of (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (v : Conf n G) (a b : Site n → Fin 3 → Lg.𝔤)
    (hz : ∀ z I J, ∀ d ∈ Bx R, a z I ≠ 0 → b (z + dsp n d) J ≠ 0 → False) :
    qb Lg R m (T0 Lg v) a b = 0 := by
  unfold qb
  refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun J _ =>
    Finset.sum_eq_zero fun d hd => ?_
  by_cases h1 : a z I = 0
  · simp [h1]
  by_cases h2 : b (z + dsp n d) J = 0
  · simp [h2]
  exact (hz z I J d hd h1 h2).elim

theorem Hb_far (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (v : Conf n G) (x y : Link n → Lg.𝔤)
    (hn : ∀ i, R + 2 ≤ n i / 2)
    (far : ∀ l l' : Link n, x l ≠ 0 → y l' ≠ 0 → R + 2 < Cube.dst l.1 l'.1) :
    Hb Lg R m v x y = 0 := by
  have core : ∀ (x y : Link n → Lg.𝔤), (∀ l l' : Link n, x l ≠ 0 → y l' ≠ 0 → R + 2 < Cube.dst l.1 l'.1) →
      qb Lg R m (T0 Lg v) (L0 Lg v x) (L0 Lg v y) = 0 := by
    intro x y far
    refine qb_zero_of Lg R m v _ _ fun z I J d hd h1 h2 => ?_
    obtain ⟨l, hl, δ, hδ, hz⟩ := L0v_ne_zero Lg v x z I h1
    obtain ⟨l', hl', δ', hδ', hz'⟩ := L0v_ne_zero Lg v y _ J h2
    have hd' := (mem_Bx R d).1 hd
    have := far l l' hl hl'
    have hle : Cube.dst l.1 l'.1 ≤ R + 2 := by
      apply Cube.dst_le
      intro i
      have e : l.1 i - l'.1 i = (((-(δ i) - d i + δ' i : ℤ)) : ZMod (n i)) := by
        have h1 := congrFun hz i
        have h2 := congrFun hz' i
        simp only [Pi.add_apply, dsp] at h1 h2
        push_cast
        linear_combination (-1 : ZMod (n i)) * h1 + h2
      rw [e]
      have hb : (-(δ i) - d i + δ' i).natAbs ≤ R + 2 := by
        have := hδ i; have := hδ' i; have := hd' i; omega
      rw [Cube.cd_of_int (n i) _ (hb.trans (hn i))]
      exact hb
    omega
  unfold Hb
  rw [core x y far, core y x (fun l l' h1 h2 => by rw [Cube.dst_symm]; exact far l' l h2 h1)]
  simp

end Ext
end Lat3
end UVLean
