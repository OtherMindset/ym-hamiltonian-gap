/- Reply 29, B3 geometry 3: coarse sites within cell distance `ρ` of `c0` are the sites `o + u` of the box
`{0..2ρ}³` with `o = c0 - ρ`, and conversely. No `sorry`. -/
import LongTable.S11be2
import LongTable.S10e1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

theorem box1_rep (L : ℕ) [NeZero L] (ρ : ℕ) (a : ZMod L) (h : cd L a ≤ ρ) :
    ∃ u : ℕ, u ≤ 2 * ρ ∧ ((u : ℕ) : ZMod L) = a + (ρ : ZMod L) ∧ (cd L a + ρ = u ∨ u + cd L a = ρ) := by
  have hv : ((a.valMinAbs : ℤ) : ZMod L) = a := ZMod.coe_valMinAbs a
  have hn : (a.valMinAbs).natAbs ≤ ρ := h
  refine ⟨(a.valMinAbs + ρ).toNat, ?_, ?_, ?_⟩
  · omega
  · have : (((a.valMinAbs + ρ).toNat : ℕ) : ℤ) = a.valMinAbs + ρ := by omega
    have h2 : ((((a.valMinAbs + ρ).toNat : ℕ) : ℤ) : ZMod L) = ((a.valMinAbs + ρ : ℤ) : ZMod L) := by rw [this]
    push_cast at h2
    exact h2
  · unfold cd
    omega

theorem box1_back (L : ℕ) [NeZero L] (ρ : ℕ) (hρ : 2 * ρ ≤ L) (u : ℕ) (hu : u ≤ 2 * ρ) (a : ZMod L)
    (h : ((u : ℕ) : ZMod L) = a + (ρ : ZMod L)) : cd L a ≤ ρ := by
  have : a = (((u : ℤ) - ρ : ℤ) : ZMod L) := by push_cast; rw [h]; ring
  rw [this, cd_of_int L _ (by omega)]
  omega


/-- the origin of the box of radius `ρ` around `c0` -/
def boxO {n' : Tor} (N : ℕ) (c0 : CS n' N) (ρ : ℕ) : Site (cn n' N) :=
  fun i => c0 i - (ρ : ZMod (n' i / N))

theorem site_rep {n' : Tor} (N : ℕ) [hnz : ∀ i, NeZero (n' i / N)] (c0 c : CS n' N) (ρ : ℕ)
    (h : Cube.cdc c c0 ≤ ρ) :
    ∃ u : Pos, (∀ i, (![u.1, u.2.1, u.2.2] : Fin 3 → ℕ) i ≤ cd (n' i / N) (c i - c0 i) + ρ) ∧
      Cube7.csite (n := cn n' N) (boxO N c0 ρ) u = c := by
  have hi : ∀ i, cd (n' i / N) (c i - c0 i) ≤ ρ := fun i =>
    le_trans (Finset.le_sup (f := fun j => cd (n' j / N) (c j - c0 j)) (Finset.mem_univ i)) h
  have hr : ∀ i, ∃ u : ℕ, u ≤ cd (n' i / N) (c i - c0 i) + ρ ∧ ((u : ℕ) : ZMod (n' i / N)) = (c i - c0 i) + (ρ : ZMod (n' i / N)) := by
    intro i
    obtain ⟨u, _, hu, hd⟩ := @box1_rep (n' i / N) (hnz i) ρ (c i - c0 i) (hi i)
    exact ⟨u, by omega, hu⟩
  choose u hu1 hu2 using hr
  refine ⟨(u 0, u 1, u 2), ?_, ?_⟩
  · intro i; fin_cases i <;> simpa using hu1 _
  · funext i
    simp only [Cube7.csite, boxO]
    have : ((![u 0, u 1, u 2] : Fin 3 → ℕ) i) = u i := by fin_cases i <;> rfl
    show c0 i - (ρ : ZMod (n' i / N)) + (((![u 0, u 1, u 2] : Fin 3 → ℕ) i : ℕ) : ZMod (n' i / N)) = c i
    rw [this, hu2 i]; ring


theorem site_back {n' : Tor} (N : ℕ) [hnz : ∀ i, NeZero (n' i / N)] (c0 : CS n' N) (ρ : ℕ)
    (hρ : ∀ i, 2 * ρ ≤ n' i / N) (u : Pos) (hu : u.1 ≤ 2 * ρ ∧ u.2.1 ≤ 2 * ρ ∧ u.2.2 ≤ 2 * ρ) :
    Cube.cdc (Cube7.csite (n := cn n' N) (boxO N c0 ρ) u) c0 ≤ ρ := by
  unfold Cube.cdc
  refine Finset.sup_le fun i _ => ?_
  have hui : (![u.1, u.2.1, u.2.2] : Fin 3 → ℕ) i ≤ 2 * ρ := by
    fin_cases i <;> simp [hu.1, hu.2.1, hu.2.2]
  refine @box1_back (n' i / N) (hnz i) ρ (hρ i) _ hui _ ?_
  simp only [Cube7.csite, boxO]
  show (((![u.1, u.2.1, u.2.2] : Fin 3 → ℕ) i : ℕ) : ZMod (n' i / N)) =
    c0 i - (ρ : ZMod (n' i / N)) + (((![u.1, u.2.1, u.2.2] : Fin 3 → ℕ) i : ℕ) : ZMod (n' i / N)) - c0 i + ρ
  ring

/-- the coarse links of the box of radius `ρ` around `c0` -/
noncomputable def boxLinks {n' : Tor} (N : ℕ) [∀ i, NeZero (n' i / N)] (c0 : CS n' N) (ρ : ℕ) :
    Finset (Link (cn n' N)) :=
  Finset.univ.filter fun b => ∃ u : Pos, okLink (2 * ρ) u b.2 ∧
    Cube7.csite (n := cn n' N) (boxO N c0 ρ) u = b.1

theorem mem_boxLinks {n' : Tor} (N : ℕ) [∀ i, NeZero (n' i / N)] (c0 : CS n' N) (ρ : ℕ)
    (b : Link (cn n' N)) (h : Cube.cdc b.1 c0 + 1 ≤ ρ) : b ∈ boxLinks N c0 ρ := by
  obtain ⟨u, hu1, hu2⟩ := site_rep N c0 b.1 ρ (by omega)
  have hi : ∀ i, cd (n' i / N) (b.1 i - c0 i) ≤ Cube.cdc b.1 c0 := fun i =>
    Finset.le_sup (f := fun j => cd (n' j / N) (b.1 j - c0 j)) (Finset.mem_univ i)
  have h0 := hu1 0
  have h1 := hu1 1
  have h2 := hu1 2
  have e0 := hi 0
  have e1 := hi 1
  have e2 := hi 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, u, ?_, hu2⟩
  obtain ⟨z, μ⟩ := b
  fin_cases μ <;> simp [okLink, stp] <;> omega

end Blk
end Lat3
end UVLean
