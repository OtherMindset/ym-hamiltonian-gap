/- Reply 32, job K1a (part 2): the links of the cube `Q` of side `R`, a free link on every coarse edge, the
configuration `Bc`, `dec Bc = 1`, and `gact (pathU Bc) Bc = 1` on all tree and edge links of the torus.  No `sorry`. -/
import LongTable.S13c1
import LongTable.S10e1
import LongTable.S13b1

open scoped Classical
open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- the links of the cube `Q` of side `R` with corner `z` (both ends in `z + {0..R}³`) -/
def Qlinks (R : ℕ) (z : Site n') : Set (Link n') :=
  {l | ∃ (u : Cube7.Pos) (μ : Fin 3), Cube7.okLink R u μ ∧ l = (Cube7.csite z u, μ)}

/-- the coordinates of a position as a function on `Fin 3` -/
def vecP (u : Cube7.Pos) : Fin 3 → ℕ := ![u.1, u.2.1, u.2.2]

theorem pos_ext {u v : Cube7.Pos} (h : ∀ j, vecP u j = vecP v j) : u = v := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [vecP] at h0 h1 h2
  obtain ⟨a, b, c⟩ := u
  obtain ⟨a', b', c'⟩ := v
  simp_all

theorem okLink_iff (R : ℕ) (u : Cube7.Pos) (μ : Fin 3) :
    Cube7.okLink R u μ ↔ ∀ j, vecP u j + (if j = μ then 1 else 0) ≤ R := by
  constructor
  · intro h j
    fin_cases μ <;> fin_cases j <;> simp [Cube7.okLink, Cube7.stp, vecP] at h ⊢ <;> omega
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    fin_cases μ <;> simp [Cube7.okLink, Cube7.stp, vecP] at h0 h1 h2 ⊢ <;> omega

theorem csite_apply (o : Site n') (u : Cube7.Pos) (j : Fin 3) :
    Cube7.csite o u j = o j + ((vecP u j : ℕ) : ZMod (n' j)) := by
  fin_cases j <;> rfl

/-- **`Q` meets each coarse edge in at most `R` links** -/
theorem axis_count_le [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i)
    (R : ℕ) (hR : R < N) (z : Site n') (e : Link n) :
    ((Finset.range N).filter fun i => axisL N n' e i ∈ Qlinks R z).card ≤ R := by
  have hW : ∀ j, R < n' j := by
    intro j
    have := Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero (NeZero.ne (n j)))
    rw [h j]; omega
  have hq : ∀ i ∈ (Finset.range N).filter (fun i => axisL N n' e i ∈ Qlinks R z),
      ∃ u : Cube7.Pos, Cube7.okLink R u e.2 ∧ axisL N n' e i = (Cube7.csite z u, e.2) := by
    intro i hi
    obtain ⟨u, μ, hu, he⟩ := (Finset.mem_filter.1 hi).2
    have hμ : μ = e.2 := by
      have := congrArg Prod.snd he
      simpa [axisL] using this.symm
    subst hμ
    exact ⟨u, hu, he⟩
  choose! uu huu using hq
  have hmap : ∀ i ∈ (Finset.range N).filter (fun i => axisL N n' e i ∈ Qlinks R z),
      vecP (uu i) e.2 ∈ Finset.range R := by
    intro i hi
    have := (okLink_iff R _ _).1 (huu i hi).1 e.2
    simp at this ⊢; omega
  have hinj : Set.InjOn (fun i => vecP (uu i) e.2)
      ((Finset.range N).filter (fun i => axisL N n' e i ∈ Qlinks R z) : Set ℕ) := by
    intro i hi i' hi' heq
    have hi : i ∈ (Finset.range N).filter (fun i => axisL N n' e i ∈ Qlinks R z) := hi
    have hi' : i' ∈ (Finset.range N).filter (fun i => axisL N n' e i ∈ Qlinks R z) := hi'
    have hiN := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have hiN' := Finset.mem_range.1 (Finset.mem_filter.1 hi').1
    have s1 := congrArg Prod.fst (huu i hi).2
    have s2 := congrArg Prod.fst (huu i' hi').2
    simp only [axisL] at s1 s2
    have hv : ∀ j, vecP (uu i) j = vecP (uu i') j := by
      intro j
      by_cases hj : j = e.2
      · subst hj; exact heq
      · have c1 : (embSite N n' e.1 + i • ee n' e.2) j = z j + ((vecP (uu i) j : ℕ) : ZMod (n' j)) := by
          rw [← csite_apply]; exact congrFun s1 j
        have c2 : (embSite N n' e.1 + i' • ee n' e.2) j = z j + ((vecP (uu i') j : ℕ) : ZMod (n' j)) := by
          rw [← csite_apply]; exact congrFun s2 j
        have L : (embSite N n' e.1 + i • ee n' e.2) j = (embSite N n' e.1 + i' • ee n' e.2) j := by
          simp [ee, Pi.single_eq_of_ne hj]
        have c3 := add_left_cancel (c1.symm.trans (L.trans c2))
        rw [ZMod.natCast_eq_natCast_iff'] at c3
        have b1 := (okLink_iff R _ _).1 (huu i hi).1 j
        have b2 := (okLink_iff R _ _).1 (huu i' hi').1 j
        have hl1 : vecP (uu i) j < n' j := by have := hW j; omega
        have hl2 : vecP (uu i') j < n' j := by have := hW j; omega
        rwa [Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at c3
    have hu : uu i = uu i' := pos_ext hv
    have hl : axisL N n' e i = axisL N n' e i' := by
      rw [(huu i hi).2, (huu i' hi').2, hu]
    exact (axis_inj N hN h hiN hiN' hl).2
  have := Finset.card_le_card_of_injOn _ hmap hinj
  simpa using this

theorem exists_free_axis [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i)
    (R : ℕ) (hR : R < N) (z : Site n') (e : Link n) : ∃ i < N, axisL N n' e i ∉ Qlinks R z := by
  by_contra hcon
  push_neg at hcon
  have hc := axis_count_le N hN h R hR z e
  rw [Finset.filter_true_of_mem (fun i hi => hcon i (Finset.mem_range.1 hi)), Finset.card_range] at hc
  omega

/-- the carrier index of each coarse edge: a link of the edge outside `Q` -/
noncomputable def istQ (N : ℕ) (R : ℕ) (z : Site n') (e : Link n) : ℕ :=
  if hh : ∃ i < N, axisL N n' e i ∉ Qlinks R z then Classical.choose hh else 0

theorem istQ_spec [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (R : ℕ) (hR : R < N)
    (z : Site n') (e : Link n) : istQ N R z e < N ∧ axisL N n' e (istQ N R z e) ∉ Qlinks R z := by
  have hh := exists_free_axis N hN h R hR z e
  unfold istQ
  rw [dif_pos hh]
  exact Classical.choose_spec hh

/-- the configuration `B` of K1: the gauge transform of `Ub` by `k = kbox Ub z R` on the links of `Q`, one
carrier on each coarse edge, `1` elsewhere -/
noncomputable def Bc (n : Tor) (N : ℕ) (R : ℕ) (z : Site n') (Ub : Conf n' G) : Conf n' G :=
  Bcar N (Qlinks R z) (gact (Cube7.kbox Ub z R) Ub) (istQ (n := n) N R z)

theorem Bc_Q (N R : ℕ) (z : Site n') (Ub : Conf n' G) (l : Link n') (hl : l ∈ Qlinks R z) :
    Bc n N R z Ub l = gact (Cube7.kbox Ub z R) Ub l :=
  Bcar_Q N _ _ _ l hl

theorem Bc_dec [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (R : ℕ) (hR : R < N)
    (z : Site n') (Ub : Conf n' G) : dec N h (Bc n N R z Ub) = 1 :=
  dec_Bcar N hN h _ _ _ (fun e => (istQ_spec N hN h R hR z e).1) (fun e => (istQ_spec N hN h R hR z e).2)

theorem Bc_one (N : ℕ) (R : ℕ) (z : Site n') (Ub : Conf n' G) (l : Link n')
    (hl : l ∉ Qlinks R z) (hc : ∀ e : Link n, l ≠ axisL N n' e (istQ N R z e)) : Bc n N R z Ub l = 1 :=
  Bcar_other N _ _ _ l hl hc

/-- **K1a.** With `p = pathU N B` (the tree path from the root of each cell), `gact p B` is `1` on every
tree link and every edge link of the whole torus. -/
theorem K1a_tree_edge [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i)
    (hn : ∀ i, 0 < n i) (R : ℕ) (hR : R < N) (z : Site n') (Ub : Conf n' G) (l : Link n')
    (hl : isTree N l ∨ isEdge N l) :
    gact (pathU (n := n) N (Bc n N R z Ub)) (Bc n N R z Ub) l = 1 := by
  rcases hl with ht | he
  · exact tree_id N hN h hn (Bc n N R z Ub) l ht
  · unfold gact
    rw [edge_shift_one N hN h hn _ l he, inv_one, mul_one, edge_line N hN h hn _ l he,
      Bc_dec N hN h R hR z Ub]
    rfl

/-- **K1 (translation formula), assembled.** For every `hh`, on the links of `Q` the gauge transform of
`U(hh,V)` by `α = p k` is `U(h̃,1)`, `h̃_e = α_e h_e b_e⁻¹ α_e⁻¹ b̂_e`, with `b̂ = gact p B`. -/
theorem K1_translate [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i)
    (hn : ∀ i, 0 < n i) (R : ℕ) (hR : R < N) (z : Site n') (hh b : Link n' → G) (V : Conf n G) :
    ∀ l ∈ Qlinks R z,
      gact (fun w => pathU (n := n) N (Bc n N R z (Ucfg N b V)) w * Cube7.kbox (Ucfg N b V) z R w)
        (Ucfg N hh V) l =
      Ucfg N (htilde hh b (Bc n N R z (Ucfg N b V)) (Cube7.kbox (Ucfg N b V) z R)
        (pathU (n := n) N (Bc n N R z (Ucfg N b V)))) (1 : Conf n' G) l :=
  K1_alg N hh b V (Bc n N R z (Ucfg N b V)) _ _ (Qlinks R z)
    (fun l hl => Bc_Q N R z _ l hl)
    (fun l _ hl => K1a_tree_edge N hN h hn R hR z _ l hl)

/-- for `hh = b` the transformed field is `b̂ = gact p B` -/
theorem htilde_self (b : Link n' → G) (B : Conf n' G) (k p : Site n' → G) :
    htilde b b B k p = gact p B := by
  funext l
  unfold htilde
  group

end Blk
end Lat3
end UVLean
