/- Reply 23, B2 (part 4): the map `Θ : U ↦ (tree, dec U, h(U))` preserves the product Haar measure.
No `sorry`. -/
import LongTable.S8m3

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open Cube7

/-- free links -/
def isFree (N : ℕ) (l : Link n') : Prop := ¬ isTree N l ∧ ¬ isEdge N l

theorem tree_not_edge (N : ℕ) (l : Link n') (ht : isTree N l) : ¬ isEdge N l := by
  intro he; have := ht.2; have := he.2; omega

theorem edge_not_tree (N : ℕ) (l : Link n') (he : isEdge N l) : ¬ isTree N l :=
  fun ht => tree_not_edge N l ht he

/-- the links of a coarse line are tree links or edge links -/
theorem line_class (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (q : Site n)
    (μ : Fin 3) {i : ℕ} (hi : i < N) :
    isTree N (embSite N n' q + i • ee n' μ, μ) ∨ isEdge N (embSite N n' q + i • ee n' μ, μ) := by
  have hd := emb_digits N hN h hn q μ hi
  have rmj : ∀ j, rm N (embSite N n' q + i • ee n' μ) j = (if j = μ then i else 0) := fun j => (hd j).1
  by_cases hl : i + 1 < N
  · left
    refine ⟨fun j hj => ?_, ?_⟩
    · show rm N _ j = 0
      rw [rmj]; rw [if_neg (ne_of_gt hj)]
    · show rm N _ μ + 1 < N
      rw [rmj]; simpa using hl
  · right
    have hl' : i + 1 = N := by omega
    refine ⟨fun j hj => ?_, ?_⟩
    · show rm N _ j = 0
      rw [rmj]; rw [if_neg hj]
    · show rm N _ μ + 1 = N
      rw [rmj]; simpa using hl'

section
variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]

theorem dec_congr (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (U U' : Conf n' G) (hU : ∀ l, (isTree N l ∨ isEdge N l) → U l = U' l) :
    dec N h U = dec N h U' := by
  funext l
  unfold dec
  congr 1
  refine List.map_congr_left (fun i hi => ?_)
  have hi := List.mem_range.1 hi
  exact hU _ (line_class N hN h hn l.1 l.2 hi)

theorem continuous_pathU (N : ℕ) (z : Site n') :
    Continuous (fun U : Conf n' G => pathU (n := n) N U z) := by
  set q := csS (n := n) N z with hq
  have : (fun U : Conf n' G => pathU (n := n) N U z) = fun U =>
      hh (toLF (pull n' (embSite N n' q) U)) (rm N z 0) (rm N z 1) (rm N z 2) :=
    funext fun U => pathU_eq_hh N U z q hq.symm
  rw [this]
  generalize rm N z 0 = a
  generalize rm N z 1 = b
  generalize rm N z 2 = c
  unfold hh
  have hc : ∀ x y w : ℕ, ∀ μ : Fin 3,
      Continuous (fun U : Conf n' G => toLF (pull n' (embSite N n' q) U) x y w μ) := by
    intro x y w μ
    exact continuous_apply _
  refine ((continuous_list_prod _ ?_).mul (continuous_list_prod _ ?_)).mul (continuous_list_prod _ ?_)
  all_goals intro i _
  all_goals first
    | exact hc _ _ _ _
    | skip

open Classical in
/-- the free-link update of reply 23 -/
noncomputable def TF (N : ℕ) (h : ∀ i, n' i = N * n i) : Conf n' G → Conf n' G :=
  Simul.upd (Finset.univ.filter (fun l : Link n' => isFree N l))
    (fun l U => pathU (n := n) N U l.1)
    (fun l U => (pathU (n := n) N U (shift l.2 l.1))⁻¹ *
      (if isCross N l then (dec N h U (cl N l))⁻¹ else 1))

open Classical in
/-- the edge-link update of reply 23 -/
noncomputable def TE (N : ℕ) : Conf n' G → Conf n' G :=
  Simul.upd (Finset.univ.filter (fun l : Link n' => isEdge N l))
    (fun l U => pathU (n := n) N U l.1) (fun _ _ => 1)

/-- `Θ(U)` : `U` on tree links, `dec U` on edge links, `h(U)` on free links -/
noncomputable def Theta (N : ℕ) (h : ∀ i, n' i = N * n i) (U : Conf n' G) : Conf n' G :=
  TE (n := n) N (TF (n := n) N h U)

open Classical in
theorem TF_free (N : ℕ) (h : ∀ i, n' i = N * n i) (U : Conf n' G) (l : Link n') (hl : isFree N l) :
    TF (n := n) N h U l = hfree (n := n) N U (dec N h U) l := by
  unfold TF Simul.upd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl, if_true]
  unfold hfree
  simp only [mul_assoc]

open Classical in
theorem TF_nonfree (N : ℕ) (h : ∀ i, n' i = N * n i) (U : Conf n' G) (l : Link n') (hl : ¬ isFree N l) :
    TF (n := n) N h U l = U l := by
  unfold TF Simul.upd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl, if_false]

open Classical in
theorem TF_mp (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) :
    MeasurePreserving (TF (n := n) N h) (eta n' G) (eta n' G) := by
  unfold TF eta
  refine Simul.upd_mp _ _ _ (fun l => (continuous_pathU N l.1).measurable) (fun l => ?_) ?_ ?_
  · refine Continuous.measurable ?_
    refine (continuous_pathU N _).inv.mul ?_
    split_ifs
    · exact ((continuous_apply _).comp (dec_continuous N h)).inv
    · exact continuous_const
  · intro l _ U U' hU
    exact pathU_congr_tree N hN h hn U U' (fun k hk => hU k (fun hm => (Finset.mem_filter.1 hm).2.1 hk)) _
  · intro l _ U U' hU
    have hUU : ∀ k, (isTree N k ∨ isEdge N k) → U k = U' k := by
      intro k hk
      refine hU k (fun hm => ?_)
      have hf := (Finset.mem_filter.1 hm).2
      rcases hk with hk | hk
      · exact hf.1 hk
      · exact hf.2 hk
    have e1 := pathU_congr_tree N hN h hn U U' (fun k hk => hUU k (Or.inl hk)) (shift l.2 l.1)
    have e2 := dec_congr N hN h hn U U' hUU
    simp only [e1, e2]

open Classical in
theorem TE_mp (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) :
    MeasurePreserving (TE (n := n) (G := G) N) (eta n' G) (eta n' G) := by
  unfold TE eta
  refine Simul.upd_mp _ _ _ (fun l => (continuous_pathU N l.1).measurable) (fun l => measurable_const) ?_ ?_
  · intro l _ U U' hU
    exact pathU_congr_tree N hN h hn U U' (fun k hk => hU k (fun hm =>
      edge_not_tree N k (Finset.mem_filter.1 hm).2 hk)) _
  · intro l _ U U' _; rfl

theorem Theta_mp (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) :
    MeasurePreserving (Theta (n := n) (G := G) N h) (eta n' G) (eta n' G) :=
  (TE_mp N hN h hn).comp (TF_mp N hN h hn)

end

end Blk
end Lat3
end UVLean
