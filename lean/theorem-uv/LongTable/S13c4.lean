/- Reply 32, job K1c (part 1): the tree-path holonomy `p = pathU B` of a configuration with few non-trivial links
has `dist1 p ≤ 3 d |S|`; the field `b̂ = gact p B` is small on all links and `≠ 1` only in cells that contain a link of `S`.
No `sorry`. -/
import LongTable.S13c3
import LongTable.S10j1

open scoped Classical
open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem csite_digits_inj [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i)
    (hn : ∀ i, 0 < n i) (q : Site n) {x y w x' y' w' : ℕ} (hx : x < N) (hy : y < N) (hw : w < N)
    (hx' : x' < N) (hy' : y' < N) (hw' : w' < N)
    (he : csite N n' q x y w = csite N n' q x' y' w') : x = x' ∧ y = y' ∧ w = w' := by
  have c : ∀ j : Fin 3, ![x, y, w] j = ![x', y', w'] j := by
    intro j
    have := congrArg ZMod.val (congrFun he j)
    have e1 := csite_val N hN h hn q x y w hx hy hw j
    have e2 := csite_val N hN h hn q x' y' w' hx' hy' hw' j
    rw [e1, e2] at this
    omega
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  simp at c0 c1 c2
  exact ⟨c0, c1, c2⟩

/-- a list product along a line of links, with at most `|S|` non-trivial entries, each `≤ d` -/
theorem line_prod_dist (Lg : LieData G) (E : LieEst Lg) (d : ℝ) (hd : 0 ≤ d) (S : Finset (Link n'))
    (f : ℕ → G) (lk : ℕ → Link n') (a : ℕ)
    (hf : ∀ i < a, f i ≠ 1 → Lg.dist1 (f i) ≤ d)
    (hS : ∀ i < a, f i ≠ 1 → lk i ∈ S) (hinj : ∀ i < a, ∀ i' < a, lk i = lk i' → i = i') :
    Lg.dist1 ((List.range a).map f).prod ≤ d * S.card := by
  have h1 := list_dist Lg E d hd ((List.range a).map f) (by
    intro x hx hx1
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hf i (List.mem_range.1 hi) hx1)
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_left _ hd
  have hc : ((List.range a).map f).countP (fun x => x ≠ 1) =
      ((Finset.range a).filter fun i => f i ≠ 1).card := by
    rw [List.countP_map, List.countP_eq_length_filter]
    convert len_filter_range a (fun i => f i ≠ 1) using 3
    funext i
    exact decide_eq_decide.2 Iff.rfl
  rw [hc]
  have : ((Finset.range a).filter fun i => f i ≠ 1).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn lk ?_ ?_
    · intro i hi
      have hi' := Finset.mem_filter.1 hi
      exact hS i (Finset.mem_range.1 hi'.1) hi'.2
    · intro i hi i' hi' he
      have hi := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi').1
      exact hinj i hi i' hi' he
  exact_mod_cast this

/-- **the tree-path holonomy is small**: if `dist1 B ≤ d` everywhere and `B ≠ 1` only on `S`, then
`dist1 (pathU B w) ≤ 3 d |S|` -/
theorem pathU_dist [∀ i, NeZero (n i)] (Lg : LieData G) (E : LieEst Lg) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (B : Conf n' G) (d : ℝ) (hd : 0 ≤ d)
    (hB : ∀ l, Lg.dist1 (B l) ≤ d) (S : Finset (Link n')) (hS : ∀ l, B l ≠ 1 → l ∈ S) (w : Site n') :
    Lg.dist1 (pathU (n := n) N B w) ≤ 3 * d * S.card := by
  rw [pathU_eq_hh N B w (csS (n := n) N w) rfl]
  set q := csS (n := n) N w with hq
  have r0 : rm N w 0 < N := Nat.mod_lt _ hN
  have r1 : rm N w 1 < N := Nat.mod_lt _ hN
  have r2 : rm N w 2 < N := Nat.mod_lt _ hN
  unfold Cube7.hh
  have l1 : Lg.dist1 ((List.range (rm N w 0)).map fun i =>
      Cube7.toLF (Cube7.pull n' (embSite N n' q) B) i 0 0 0).prod ≤ d * S.card := by
    refine line_prod_dist Lg E d hd S _ (fun i => (csite N n' q i 0 0, 0)) _ (fun i hi _ => hB _)
      (fun i hi hne => hS _ hne) ?_
    intro i hi i' hi' he
    have he' : csite N n' q i 0 0 = csite N n' q i' 0 0 := congrArg Prod.fst he
    exact (csite_digits_inj N hN h hn q (x := i) (y := 0) (w := 0) (x' := i') (y' := 0) (w' := 0)
      (by omega) hN hN (by omega) hN hN he').1
  have l2 : Lg.dist1 ((List.range (rm N w 1)).map fun j =>
      Cube7.toLF (Cube7.pull n' (embSite N n' q) B) (rm N w 0) j 0 1).prod ≤ d * S.card := by
    refine line_prod_dist Lg E d hd S _ (fun j => (csite N n' q (rm N w 0) j 0, 1)) _ (fun i hi _ => hB _)
      (fun i hi hne => hS _ hne) ?_
    intro i hi i' hi' he
    have he' : csite N n' q (rm N w 0) i 0 = csite N n' q (rm N w 0) i' 0 := congrArg Prod.fst he
    exact (csite_digits_inj N hN h hn q (x := rm N w 0) (y := i) (w := 0) (x' := rm N w 0) (y' := i')
      (w' := 0) r0 (by omega) hN r0 (by omega) hN he').2.1
  have l3 : Lg.dist1 ((List.range (rm N w 2)).map fun k =>
      Cube7.toLF (Cube7.pull n' (embSite N n' q) B) (rm N w 0) (rm N w 1) k 2).prod ≤ d * S.card := by
    refine line_prod_dist Lg E d hd S _ (fun k => (csite N n' q (rm N w 0) (rm N w 1) k, 2)) _
      (fun i hi _ => hB _) (fun i hi hne => hS _ hne) ?_
    intro i hi i' hi' he
    have he' : csite N n' q (rm N w 0) (rm N w 1) i = csite N n' q (rm N w 0) (rm N w 1) i' :=
      congrArg Prod.fst he
    exact (csite_digits_inj N hN h hn q (x := rm N w 0) (y := rm N w 1) (w := i) (x' := rm N w 0)
      (y' := rm N w 1) (w' := i') r0 r1 (by omega) r0 r1 (by omega) he').2.2
  have a1 := E.dist_mul (((List.range (rm N w 0)).map fun i =>
      Cube7.toLF (Cube7.pull n' (embSite N n' q) B) i 0 0 0).prod *
      ((List.range (rm N w 1)).map fun j =>
        Cube7.toLF (Cube7.pull n' (embSite N n' q) B) (rm N w 0) j 0 1).prod)
    ((List.range (rm N w 2)).map fun k =>
      Cube7.toLF (Cube7.pull n' (embSite N n' q) B) (rm N w 0) (rm N w 1) k 2).prod
  have a2 := E.dist_mul ((List.range (rm N w 0)).map fun i =>
      Cube7.toLF (Cube7.pull n' (embSite N n' q) B) i 0 0 0).prod
    ((List.range (rm N w 1)).map fun j =>
        Cube7.toLF (Cube7.pull n' (embSite N n' q) B) (rm N w 0) j 0 1).prod
  linarith

/-- `b̂ = gact p B` is small on every link -/
theorem bhat_dist [∀ i, NeZero (n i)] (Lg : LieData G) (E : LieEst Lg) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (B : Conf n' G) (d : ℝ) (hd : 0 ≤ d)
    (hB : ∀ l, Lg.dist1 (B l) ≤ d) (S : Finset (Link n')) (hS : ∀ l, B l ≠ 1 → l ∈ S) (l : Link n') :
    Lg.dist1 (gact (pathU (n := n) N B) B l) ≤ (6 * S.card + 1) * d := by
  unfold gact
  have p1 := pathU_dist Lg E N hN h hn B d hd hB S hS l.1
  have p2 := pathU_dist Lg E N hN h hn B d hd hB S hS (shift l.2 l.1)
  have a1 := E.dist_mul (pathU (n := n) N B l.1 * B l) (pathU (n := n) N B (shift l.2 l.1))⁻¹
  have a2 := E.dist_mul (pathU (n := n) N B l.1) (B l)
  rw [Lg.dist1_inv] at a1
  have := hB l
  nlinarith

/-- the cells that contain a link of `S` -/
noncomputable def cellsF (N : ℕ) (S : Finset (Link n')) : Finset (Site n) :=
  S.image (fun l => csS (n := n) N l.1)

/-- those cells together with their three lower neighbours -/
noncomputable def cells4 (N : ℕ) (S : Finset (Link n')) : Finset (Site n) :=
  cellsF N S ∪ (Finset.univ : Finset (Fin 3)).biUnion
    (fun μ => (cellsF N S).image (fun q => q - ee n μ))

theorem card_cells4 (N : ℕ) (S : Finset (Link n')) : (cells4 (n := n) N S).card ≤ 4 * S.card := by
  have h1 : (cellsF (n := n) N S).card ≤ S.card := Finset.card_image_le
  have h2 : ((Finset.univ : Finset (Fin 3)).biUnion
      (fun μ => (cellsF (n := n) N S).image (fun q => q - ee n μ))).card ≤ 3 * S.card := by
    refine (Finset.card_biUnion_le_card_mul _ (fun μ => (cellsF (n := n) N S).image (fun q => q - ee n μ))
      S.card (fun μ _ => Finset.card_image_le.trans h1)).trans ?_
    simp
  have := Finset.card_union_le (cellsF (n := n) N S) ((Finset.univ : Finset (Fin 3)).biUnion
      (fun μ => (cellsF (n := n) N S).image (fun q => q - ee n μ)))
  unfold cells4
  omega

/-- the links that start in the cell `q` -/
noncomputable def linksOfCell (N : ℕ) (q : Site n) : Finset (Link n') :=
  (((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N) ×ˢ (Finset.univ : Finset (Fin 3)))).image
    (fun p => (csite N n' q p.1.1 p.1.2.1 p.1.2.2, p.2))

theorem card_linksOfCell (N : ℕ) (q : Site n) : (linksOfCell (n' := n') N q).card ≤ 3 * N ^ 3 := by
  unfold linksOfCell
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_product]
  nlinarith

theorem mem_linksOfCell [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i)
    (hn : ∀ i, 0 < n i) (q : Site n) (l : Link n') (hl : csS (n := n) N l.1 = q) :
    l ∈ linksOfCell (n' := n') N q := by
  unfold linksOfCell
  rw [Finset.mem_image]
  refine ⟨((rm N l.1 0, rm N l.1 1, rm N l.1 2), l.2), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    exact ⟨Nat.mod_lt _ hN, Nat.mod_lt _ hN, Nat.mod_lt _ hN⟩
  · have e := site_of_cell N hN h hn l.1 q hl
    have hv : (fun i => ![((rm N l.1 0 : ℕ) : ℤ), ((rm N l.1 1 : ℕ) : ℤ), ((rm N l.1 2 : ℕ) : ℤ)] i) =
        rmv N l.1 := by
      funext i; fin_cases i <;> rfl
    have key : csite N n' q (rm N l.1 0) (rm N l.1 1) (rm N l.1 2) = l.1 := by
      unfold csite; rw [hv]; exact e.symm
    exact Prod.ext key rfl

/-- **a tree path through a cell that contains no link of `S` is trivial** -/
theorem pathU_triv [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (B : Conf n' G) (w : Site n') (hB : ∀ l : Link n', csS (n := n) N l.1 = csS (n := n) N w → B l = 1) :
    pathU (n := n) N B w = 1 := by
  rw [pathU_eq_hh N B w (csS (n := n) N w) rfl]
  set q := csS (n := n) N w with hq
  have r0 : rm N w 0 < N := Nat.mod_lt _ hN
  have r1 : rm N w 1 < N := Nat.mod_lt _ hN
  have r2 : rm N w 2 < N := Nat.mod_lt _ hN
  unfold Cube7.hh
  have e1 : ((List.range (rm N w 0)).map fun i =>
      Cube7.toLF (Cube7.pull n' (embSite N n' q) B) i 0 0 0).prod = 1 := by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hi
    exact hB (csite N n' q i 0 0, 0) (csite_csS N hN h hn q i 0 0 (by omega) hN hN)
  have e2 : ((List.range (rm N w 1)).map fun j =>
      Cube7.toLF (Cube7.pull n' (embSite N n' q) B) (rm N w 0) j 0 1).prod = 1 := by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hi
    exact hB (csite N n' q (rm N w 0) i 0, 1) (csite_csS N hN h hn q _ i 0 r0 (by omega) hN)
  have e3 : ((List.range (rm N w 2)).map fun k =>
      Cube7.toLF (Cube7.pull n' (embSite N n' q) B) (rm N w 0) (rm N w 1) k 2).prod = 1 := by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hi
    exact hB (csite N n' q (rm N w 0) (rm N w 1) i, 2) (csite_csS N hN h hn q _ _ i r0 r1 (by omega))
  rw [e1, e2, e3]; simp

/-- **`b̂ ≠ 1` only on links that start in one of the cells `cells4 S`** -/
theorem bhat_support [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (B : Conf n' G) (S : Finset (Link n')) (hS : ∀ l, B l ≠ 1 → l ∈ S) (l : Link n')
    (hl : gact (pathU (n := n) N B) B l ≠ 1) : csS (n := n) N l.1 ∈ cells4 N S := by
  by_contra hq
  apply hl
  have hF' : ∀ l' : Link n', B l' ≠ 1 → csS (n := n) N l'.1 ∈ cellsF N S := fun l' hl' =>
    Finset.mem_image.2 ⟨l', hS l' hl', rfl⟩
  have hF : ∀ l' : Link n', B l' ≠ 1 → csS (n := n) N l'.1 ∈ cells4 N S := fun l' hl' =>
    Finset.mem_union_left _ (hF' l' hl')
  have c1 : pathU (n := n) N B l.1 = 1 := pathU_triv N hN h hn B l.1 (fun l' hl' => by
    by_contra hne
    exact hq (hl' ▸ hF l' hne))
  have c2 : B l = 1 := by
    by_contra hne
    exact hq (hF l hne)
  have c3 : pathU (n := n) N B (shift l.2 l.1) = 1 := by
    apply pathU_triv N hN h hn B
    intro l' hl'
    by_contra hne
    have hs := csS_shift (n := n) N hN h hn l.2 l.1
    by_cases hlt : rm N l.1 l.2 + 1 < N
    · rw [if_pos hlt] at hs
      have hc := hF l' hne
      rw [hl', hs] at hc
      exact hq hc
    · rw [if_neg hlt] at hs
      have hc := hF' l' hne
      rw [hl', hs] at hc
      apply hq
      unfold cells4
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨l.2, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_image]
      exact ⟨_, hc, by simp [shift]⟩
  unfold gact
  rw [c1, c2, c3]; simp

end Blk
end Lat3
end UVLean
