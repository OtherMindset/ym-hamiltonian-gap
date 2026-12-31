/- Reply 32, job K1c (part 3): the supports of `b̂` and of its linearised curvature, and the sum bound
`∑_u ‖L⁰_u(v;1)‖² ≤ C (R+1)^23 ((s/g)² + (1+N³)(s²/g)²)` with `C` depending only on the group.  No `sorry`. -/
import LongTable.S13c5

open scoped Classical
open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- the four links of the plaquette `(z', I)` all have `(z', I)` among the plaquettes of their start -/
theorem plaq_cand (z' : Site n') (I : Fin 3) :
    (z', I) ∈ cand (z', (planeDirs I).1).1 ∧ (z', I) ∈ cand (shift (planeDirs I).1 z', (planeDirs I).2).1 ∧
    (z', I) ∈ cand (shift (planeDirs I).2 z', (planeDirs I).1).1 ∧ (z', I) ∈ cand (z', (planeDirs I).2).1 := by
  refine ⟨mem_cand_none z' I, ?_, ?_, mem_cand_none z' I⟩
  · have := mem_cand_some (shift (planeDirs I).1 z') (planeDirs I).1 I
    rwa [show shift (planeDirs I).1 z' - ee n' (planeDirs I).1 = z' by simp [shift]] at this
  · have := mem_cand_some (shift (planeDirs I).2 z') (planeDirs I).2 I
    rwa [show shift (planeDirs I).2 z' - ee n' (planeDirs I).2 = z' by simp [shift]] at this

/-- all links that start in a cell of `cells4 S` -/
noncomputable def Lsup (N : ℕ) (S : Finset (Link n')) : Finset (Link n') :=
  (cells4 (n := n) N S).biUnion (fun q => linksOfCell (n' := n') N q)

theorem card_Lsup (N : ℕ) (S : Finset (Link n')) : (Lsup (n := n) N S).card ≤ 12 * S.card * N ^ 3 := by
  unfold Lsup
  have h1 := Finset.card_biUnion_le_card_mul (cells4 (n := n) N S) (fun q => linksOfCell (n' := n') N q)
    (3 * N ^ 3) (fun q _ => card_linksOfCell N q)
  have h2 := card_cells4 (n := n) N S
  have h3 : (cells4 (n := n) N S).card * (3 * N ^ 3) ≤ (4 * S.card) * (3 * N ^ 3) :=
    Nat.mul_le_mul_right _ h2
  have h4 : (4 * S.card) * (3 * N ^ 3) = 12 * S.card * N ^ 3 := by ring
  omega

/-- the plaquettes that touch a link of `Lsup` -/
noncomputable def Ysup (N : ℕ) (S : Finset (Link n')) : Finset (Site n' × Fin 3) :=
  (Lsup (n := n) N S).biUnion (fun l => cand l.1)

theorem card_Ysup (N : ℕ) (S : Finset (Link n')) : (Ysup (n := n) N S).card ≤ 144 * S.card * N ^ 3 := by
  unfold Ysup
  have h1 := Finset.card_biUnion_le_card_mul (Lsup (n := n) N S) (fun l : Link n' => cand l.1) 12
    (fun l _ => card_cand l.1)
  have h2 := card_Lsup (n := n) N S
  have h3 : (Lsup (n := n) N S).card * 12 ≤ (12 * S.card * N ^ 3) * 12 := Nat.mul_le_mul_right _ h2
  have h4 : (12 * S.card * N ^ 3) * 12 = 144 * S.card * N ^ 3 := by ring
  omega

theorem bhat_Lsup [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (B : Conf n' G) (S : Finset (Link n')) (hS : ∀ l, B l ≠ 1 → l ∈ S) (l : Link n')
    (hl : gact (pathU (n := n) N B) B l ≠ 1) : l ∈ Lsup (n := n) N S := by
  unfold Lsup
  rw [Finset.mem_biUnion]
  exact ⟨csS (n := n) N l.1, bhat_support N hN h hn B S hS l hl, mem_linksOfCell N hN h hn _ l rfl⟩

/-- outside `Ysup` the four links of a plaquette carry `b̂ = 1` -/
theorem bhat_four [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (B : Conf n' G) (S : Finset (Link n')) (hS : ∀ l, B l ≠ 1 → l ∈ S) (z' : Site n') (I : Fin 3)
    (hY : (z', I) ∉ Ysup (n := n) N S) (l : Link n') (hl : (z', I) ∈ cand l.1) :
    gact (pathU (n := n) N B) B l = 1 := by
  by_contra hne
  apply hY
  unfold Ysup
  rw [Finset.mem_biUnion]
  exact ⟨l, bhat_Lsup N hN h hn B S hS l hne, hl⟩

/-- vanishing of `L⁰` when the four links carry `b̂ = 1` -/
theorem L0_zero (Lg : LieData G) (g : ℝ) (bh : Conf n' G) [∀ i, NeZero (n' i)] (z' : Site n') (I : Fin 3)
    (h : ∀ l : Link n', (z', I) ∈ cand l.1 → bh l = 1) :
    Ext.L0 Lg (1 : Conf n' G) (vfld Lg g bh) z' I = 0 := by
  have pc := plaq_cand z' I
  have e1 := vfld_one Lg g bh _ (h _ pc.1)
  have e2 := vfld_one Lg g bh _ (h _ pc.2.1)
  have e3 := vfld_one Lg g bh _ (h _ pc.2.2.1)
  have e4 := vfld_one Lg g bh _ (h _ pc.2.2.2)
  unfold Ext.L0
  rw [e1, e2, e3, e4]
  simp


theorem L0_zero_norm [∀ i, NeZero (n' i)] (Lg : LieData G) (g : ℝ) (bh : Conf n' G) (z' : Site n') (I : Fin 3)
    (h : ∀ l : Link n', (z', I) ∈ cand l.1 → bh l = 1) :
    ‖Ext.L0 Lg (1 : Conf n' G) (vfld Lg g bh) z' I‖ = 0 := by
  rw [L0_zero Lg g bh z' I h]; simp

/-- sum of squares over plaquettes, from the three-way bound -/
theorem sum_sq_three [∀ i, NeZero (n' i)] (P Y : Finset (Site n' × Fin 3)) (f : Site n' → Fin 3 → ℝ)
    (a e : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) (hf : ∀ z I, 0 ≤ f z I)
    (hP : ∀ z I, (z, I) ∈ P → f z I ≤ a + e) (hY : ∀ z I, (z, I) ∉ P → (z, I) ∈ Y → f z I ≤ e)
    (h0 : ∀ z I, (z, I) ∉ P → (z, I) ∉ Y → f z I = 0) :
    ∑ z, ∑ I, f z I ^ 2 ≤ P.card * (a + e) ^ 2 + Y.card * e ^ 2 := by
  have key : ∀ z I, f z I ^ 2 ≤ (if (z, I) ∈ P then (a + e) ^ 2 else 0) + (if (z, I) ∈ Y then e ^ 2 else 0) := by
    intro z I
    by_cases hp : (z, I) ∈ P
    · rw [if_pos hp]
      have := hP z I hp
      have h2 : f z I ^ 2 ≤ (a + e) ^ 2 := pow_le_pow_left₀ (hf z I) this 2
      have : 0 ≤ (if (z, I) ∈ Y then e ^ 2 else 0) := by split_ifs <;> positivity
      linarith
    · rw [if_neg hp, zero_add]
      by_cases hy : (z, I) ∈ Y
      · rw [if_pos hy]; exact pow_le_pow_left₀ (hf z I) (hY z I hp hy) 2
      · rw [if_neg hy, h0 z I hp hy]; simp
  calc ∑ z, ∑ I, f z I ^ 2 = ∑ x : Site n' × Fin 3, f x.1 x.2 ^ 2 := by
        rw [Fintype.sum_prod_type]
    _ ≤ ∑ x : Site n' × Fin 3, ((if x ∈ P then (a + e) ^ 2 else 0) + (if x ∈ Y then e ^ 2 else 0)) :=
        Finset.sum_le_sum (fun x _ => key x.1 x.2)
    _ = P.card * (a + e) ^ 2 + Y.card * e ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem]
        simp

end Blk
end Lat3
end UVLean
