/- Reply 21, job B (part 2): the configuration `U(h,V)`, B1 and B4. No `sorry`. -/
import LongTable.S8b1

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- coarse site as an element of `Site n` -/
def csS (N : ℕ) (z : Site n') : Site n := fun i => ((cs N z i : ℕ) : ZMod (n i))

/-- the coarse link carrying a fine link -/
def cl (N : ℕ) (l : Link n') : Link n := (csS N l.1, l.2)

/-- tree links -/
def isTree (N : ℕ) (l : Link n') : Prop :=
  (∀ j, l.2 < j → rm N l.1 j = 0) ∧ rm N l.1 l.2 + 1 < N

/-- crossing links -/
def isCross (N : ℕ) (l : Link n') : Prop := rm N l.1 l.2 + 1 = N

/-- edge links -/
def isEdge (N : ℕ) (l : Link n') : Prop := (∀ j, j ≠ l.2 → rm N l.1 j = 0) ∧ rm N l.1 l.2 + 1 = N

open Classical in
/-- `U(h,V)`: `1` on tree links, `V_b` on the edge link of `b`, `h_e` on interior free links,
`h_e V_b` on crossing free links. -/
noncomputable def Ucfg (N : ℕ) (hh : Link n' → G) (V : Conf n G) : Conf n' G := fun l =>
  if isTree N l then 1
  else if isCross N l then (if isEdge N l then 1 else hh l) * V (cl N l)
  else hh l

open Classical in
theorem Ucfg_one (N : ℕ) (V : Conf n G) (l : Link n') :
    Ucfg N (1 : Link n' → G) V l = if rm N l.1 l.2 + 1 = N then V (cl N l) else 1 := by
  unfold Ucfg
  by_cases ht : isTree N l
  · have : ¬ (rm N l.1 l.2 + 1 = N) := by have := ht.2; omega
    rw [if_pos ht, if_neg this]
  · by_cases hc : isCross N l
    · have hc' : rm N l.1 l.2 + 1 = N := hc
      rw [if_neg ht, if_pos hc, if_pos hc']
      by_cases he : isEdge N l <;> simp [he]
    · have : ¬ (rm N l.1 l.2 + 1 = N) := hc
      rw [if_neg ht, if_neg hc, if_neg this]; rfl

theorem csS_shift (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (μ : Fin 3) (z : Site n') :
    csS (n := n) N (shift μ z) =
      if rm N z μ + 1 < N then csS (n := n) N z else shift μ (csS (n := n) N z) := by
  funext i
  have := shift_cs N hN h hn μ z i
  unfold csS
  rw [this]
  by_cases hc : rm N z μ + 1 < N
  · simp [hc]
  · by_cases hi : i = μ
    · subst hi; simp [hc, shift, ee]
    · simp [hc, hi, shift, ee, Pi.single_apply]

open Classical in
/-- B4, holonomy of `U(1,V)` -/
theorem hol_Ucfg_one (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (V : Conf n G) (z : Site n') (I : Fin 3) :
    hol (Ucfg N (1 : Link n' → G) V) z I =
      if rm N z (planeDirs I).1 + 1 = N ∧ rm N z (planeDirs I).2 + 1 = N then hol V (csS N z) I else 1 := by
  have hne := planeDirs_ne I
  set μ := (planeDirs I).1 with hμ
  set ν := (planeDirs I).2 with hν
  have rmμ : rm N (shift ν z) μ = rm N z μ := by
    rw [shift_rm N hN h hn]; simp [hne]
  have rmν : rm N (shift μ z) ν = rm N z ν := by
    rw [shift_rm N hN h hn]; simp [hne.symm]
  have cμ := csS_shift N hN h hn μ z
  have cν := csS_shift N hN h hn ν z
  unfold hol
  simp only [← hμ, ← hν]
  simp only [Ucfg_one, cl, rmμ, rmν]
  have lt1 : ∀ x, rm N z x < N := fun x => Nat.mod_lt _ hN
  by_cases a : rm N z μ + 1 = N <;> by_cases b : rm N z ν + 1 = N
  · have a' : ¬ (rm N z μ + 1 < N) := by omega
    have b' : ¬ (rm N z ν + 1 < N) := by omega
    simp only [a, b, and_self, if_true, cμ, cν, a', b', if_false]
    simp only [lt_self_iff_false, ite_false]
  · have b' : (rm N z ν + 1 < N) := by have := lt1 ν; omega
    simp only [a, b, and_false, if_true, if_false, cν, b']
    simp
  · have a' : (rm N z μ + 1 < N) := by have := lt1 μ; omega
    simp only [a, b, false_and, if_true, if_false, cμ, a']
    simp
  · simp [a, b]

end Blk
end Lat3
end UVLean
