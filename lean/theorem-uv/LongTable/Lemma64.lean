/- Reply 15, job D: STATEMENT of Lemma 6.4 (paper: Lemma P) on the infinite lattice ℤ³.
   NOTHING IS PROVED HERE except sanity lemmas (X = 0, the empty Y).  `LemmaP` is a `def : Prop`;
   it is not asserted.  Constants: `∃ C` stands before `N`, `Y`, `X`.
   Torus version (sides ≥ 4 cells) is NOT covered: Y is a finite set of closed cells of ℤ³. -/
import Mathlib

open Finset

namespace UVLean
namespace LemP

abbrev Site := Fin 3 → ℤ

/-- unit vector in direction `m` -/
def e (m : Fin 3) : Site := Pi.single m 1

/-- closed cell with lower corner `N • q`: all sites `N q + r`, `0 ≤ r_i ≤ N`. -/
def CellSite (N : ℕ) (q s : Site) : Prop := ∀ i, (N : ℤ) * q i ≤ s i ∧ s i ≤ (N : ℤ) * q i + N

/-- a link `(s, m)` (from `s` to `s + e m`) lies in the closed cell `q` -/
def LinkIn (N : ℕ) (q : Site) (l : Site × Fin 3) : Prop :=
  CellSite N q l.1 ∧ CellSite N q (l.1 + e l.2)

/-- a plaquette `(s, m, n)`, `m < n`, lies in the closed cell `q` (all four corners) -/
def PlaqIn (N : ℕ) (q : Site) (p : Site × Fin 3 × Fin 3) : Prop :=
  p.2.1 < p.2.2 ∧ CellSite N q p.1 ∧ CellSite N q (p.1 + e p.2.1 + e p.2.2)

open Classical in
/-- the finitely many links of the closed cell `q` -/
noncomputable def cellLinks (N : ℕ) (q : Site) : Finset (Site × Fin 3) :=
  (((Finset.Icc (fun i => (N : ℤ) * q i) (fun i => (N : ℤ) * q i + N)) ×ˢ
    (Finset.univ : Finset (Fin 3))).filter (LinkIn N q))

open Classical in
noncomputable def cellPlaqs (N : ℕ) (q : Site) : Finset (Site × Fin 3 × Fin 3) :=
  (((Finset.Icc (fun i => (N : ℤ) * q i) (fun i => (N : ℤ) * q i + N)) ×ˢ
    ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3)))).filter (PlaqIn N q))

/-- link field (values off the links of `Y` are irrelevant) -/
abbrev LF := Site × Fin 3 → ℝ

/-- exterior derivative of a link field on the plaquette `(s, m, n)`. -/
def dX (X : LF) (p : Site × Fin 3 × Fin 3) : ℝ :=
  X (p.1, p.2.1) + X (p.1 + e p.2.1, p.2.2) - X (p.1 + e p.2.2, p.2.1) - X (p.1, p.2.2)

/-- gauge transformation `X + dχ` on a link -/
def addGrad (X : LF) (χ : Site → ℝ) : LF := fun l => X l + (χ (l.1 + e l.2) - χ l.1)

/-- coarse site: all coordinates divisible by `N`. -/
def Coarse (N : ℕ) (s : Site) : Prop := ∀ i, (N : ℤ) ∣ s i

/-- a coarse edge of the cell `q` in direction `m`: from the coarse site `N q + N ε`, `ε ∈ {0,1}³`, `ε_m = 0`,
  to that site `+ N e_m`.  Represented by its base site `p`; it consists of the links `(p + k e_m, m)`, `k < N`. -/
def CoarseEdgeIn (N : ℕ) (q : Site) (p : Site) (m : Fin 3) : Prop :=
  Coarse N p ∧ CellSite N q p ∧ CellSite N q (p + (N : ℤ) • e m)

/-- zero coarse sums: on every coarse edge of every cell of `Y` the sum of `X` over its `N` links is `0`. -/
def ZeroCoarseSums (N : ℕ) (Y : Finset Site) (X : LF) : Prop :=
  ∀ q ∈ Y, ∀ p m, CoarseEdgeIn N q p m → ∑ k ∈ Finset.range N, X (p + (k : ℤ) • e m, m) = 0

/-- `Σ_{links of the closed cell q} X²` -/
noncomputable def nrmL (N : ℕ) (q : Site) (X : LF) : ℝ := ∑ l ∈ cellLinks N q, (X l) ^ 2

/-- `Σ_{plaquettes of the closed cell q} (dX)²` -/
noncomputable def nrmP (N : ℕ) (q : Site) (X : LF) : ℝ := ∑ p ∈ cellPlaqs N q, (dX X p) ^ 2

/-- closed cells `q`, `q'` touch (share at least one site): sup-distance of the cell indices ≤ 1. -/
def Touch (q q' : Site) : Prop := ∀ i, |q i - q' i| ≤ 1

open Classical in
/-- Lemma 6.4 (Lemma P).  `C_P` absolute, chosen before `N`, `Y`, `X`; `N ≥ 2`.
  Hypothesis: zero coarse sums.  Conclusion: `χ` zero at all coarse sites of cells of `Y`, with
  (i) `X̃ = 0` on all coarse edges; (ii) per-cell bound with the touching cells; (iii) `X̃ = 0` on a closed cell where `X = 0`. -/
def LemmaP : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (Y : Finset Site) (X : LF), ZeroCoarseSums N Y X →
    ∃ χ : Site → ℝ,
      (∀ q ∈ Y, ∀ s, CellSite N q s → Coarse N s → χ s = 0) ∧
      (∀ q ∈ Y, ∀ p m, CoarseEdgeIn N q p m → ∀ k ∈ Finset.range N,
          addGrad X χ (p + (k : ℤ) • e m, m) = 0) ∧
      (∀ q ∈ Y, nrmL N q (addGrad X χ) ≤
          C * (Real.log (2 * N)) ^ 4 * (N : ℝ) ^ 2 * ∑ q' ∈ Y.filter (Touch q), nrmP N q' X) ∧
      (∀ q ∈ Y, (∀ l ∈ cellLinks N q, X l = 0) → ∀ l ∈ cellLinks N q, addGrad X χ l = 0)

/-! ### Sanity lemmas (no content beyond consistency of the definitions) -/

/-- `dX` of `addGrad` is `dX` (gauge invariance) -/
theorem dX_addGrad (X : LF) (χ : Site → ℝ) (p : Site × Fin 3 × Fin 3) :
    dX (addGrad X χ) p = dX X p := by
  unfold dX addGrad
  have h1 : (p.1 + e p.2.1) + e p.2.2 = (p.1 + e p.2.2) + e p.2.1 := by abel
  rw [h1]; ring

open Classical in
/-- For `X = 0` the conclusion holds with `χ = 0` for every `C ≥ 0` (so the statement is not contradictory there). -/
theorem lemmaP_zero (C : ℝ) (hC : 0 ≤ C) (N : ℕ) (Y : Finset Site) :
    (∀ q ∈ Y, ∀ s, CellSite N q s → Coarse N s → (fun _ : Site => (0 : ℝ)) s = 0) ∧
    (∀ q ∈ Y, ∀ p m, CoarseEdgeIn N q p m → ∀ k ∈ Finset.range N,
        addGrad (fun _ => (0 : ℝ)) (fun _ : Site => (0 : ℝ)) (p + (k : ℤ) • e m, m) = 0) ∧
    (∀ q ∈ Y, nrmL N q (addGrad (fun _ => (0 : ℝ)) (fun _ : Site => (0 : ℝ))) ≤
        C * (Real.log (2 * N)) ^ 4 * (N : ℝ) ^ 2 * ∑ q' ∈ Y.filter (Touch q), nrmP N q' (fun _ => (0 : ℝ))) := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => by simp [addGrad], fun q _ => ?_⟩
  simp [nrmL, addGrad, nrmP, dX]

/-- the empty `Y` gives no condition -/
theorem zeroCoarse_empty (N : ℕ) (X : LF) : ZeroCoarseSums N ∅ X := by
  intro q hq; simp at hq

/-- A cell has `N`-link coarse edges: the corner edge `p = N q`, direction `0` is a coarse edge of `q`
   (the definition is not vacuous). -/
theorem coarseEdge_nonempty (N : ℕ) (hN : 2 ≤ N) (q : Site) :
    CoarseEdgeIn N q (fun i => (N : ℤ) * q i) 0 := by
  refine ⟨fun i => ⟨q i, rfl⟩, fun i => ⟨le_rfl, by have : (0:ℤ) ≤ N := by positivity
                                                    show (N:ℤ) * q i ≤ N * q i + N; omega⟩, fun i => ?_⟩
  have hN0 : (0:ℤ) ≤ N := by positivity
  by_cases h : i = 0
  · subst h
    have : ((fun i => (N : ℤ) * q i) + (N : ℤ) • e 0) 0 = N * q 0 + N := by simp [e]
    rw [this]; constructor <;> omega
  · have : ((fun i => (N : ℤ) * q i) + (N : ℤ) • e 0) i = N * q i := by simp [e, Pi.single_apply, h]
    rw [this]; constructor <;> omega

end LemP
end UVLean
