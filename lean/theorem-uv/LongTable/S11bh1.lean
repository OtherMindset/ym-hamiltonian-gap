/- Reply 29, B3: passing to `x^♭`. Geometry: links of plaquettes of a cell lie in its closed cell, and the root
cell of a link of the closed cell `q` is within distance `1` of `q`. No `sorry`. -/
import LongTable.S11be2
import LongTable.S11bf1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

theorem csS_closed {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N)
    (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (q : CS n' N) (l : Link n')
    (hl : linkInClosedCell N q l) : Cube.cdc (csS (n := cn n' N) N l.1) q ≤ 1 := by
  obtain ⟨k, hk, hz⟩ := hl
  have := csS_iota N hN hd h4 q (fun i => (k i : ℤ)) (fun i => by
    have := hk i; constructor
    · exact_mod_cast Nat.zero_le _
    · split_ifs at this <;> omega)
  have e : l.1 = iota N q (fun i => ((k i : ℕ) : ℤ)) := by
    funext j
    simp [iota, embSite, dsp, hz j]
  rw [e]; exact this

theorem shift_coord {n : Tor} (μ : Fin 3) (z : Site n) (i : Fin 3) :
    (shift μ z) i = z i + (if i = μ then 1 else 0) := by
  simp only [shift, ee, Pi.add_apply]
  by_cases h : i = μ
  · subst h; simp
  · rw [Pi.single_eq_of_ne h]; simp [h]

theorem plaq_links_closed {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]
    (q : CS n' N) (u : Site n' × Fin 3) (hu : u ∈ plaqsOf N q) :
    linkInClosedCell N q (u.1, (planeDirs u.2).1) ∧
    linkInClosedCell N q (shift (planeDirs u.2).1 u.1, (planeDirs u.2).2) ∧
    linkInClosedCell N q (shift (planeDirs u.2).2 u.1, (planeDirs u.2).1) ∧
    linkInClosedCell N q (u.1, (planeDirs u.2).2) := by
  obtain ⟨k, hk, hz⟩ := (mem_plaqsOf q u).1 hu
  have hne : (planeDirs u.2).1 ≠ (planeDirs u.2).2 := planeDirs_ne u.2
  set μ := (planeDirs u.2).1 with hμ
  set ν := (planeDirs u.2).2 with hν
  have hsh : ∀ (a : Fin 3) (i : Fin 3), (shift a u.1) i =
      ((N * (q i).val + (k i + if i = a then 1 else 0) : ℕ) : ZMod (n' i)) := by
    intro a i
    rw [shift_coord, hz i]
    split_ifs <;> push_cast <;> ring
  have hb : ∀ i, k i + (if i = μ ∨ i = ν then 1 else 0) ≤ N := hk
  have hno : ∀ i, i = μ → i ≠ ν := fun i h1 h2 => hne (h1.symm.trans h2)
  refine ⟨⟨k, fun i => ?_, hz⟩, ⟨fun i => k i + (if i = μ then 1 else 0), fun i => ?_, hsh μ⟩,
    ⟨fun i => k i + (if i = ν then 1 else 0), fun i => ?_, hsh ν⟩, ⟨k, fun i => ?_, hz⟩⟩
  all_goals
    have := hb i
    have := hno i
    dsimp only
    split_ifs at * <;> first | omega | (exfalso; simp_all)

end Blk
end Lat3
end UVLean
