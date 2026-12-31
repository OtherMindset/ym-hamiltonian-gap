/- Reply 32, job K1b (group sizes): `dist1 B ≤ 2 R s` on the links of `Q`, `≤ 2 R² s` on every link, at most
`6 (R+1)³` links with `B ≠ 1`, at most `72 (R+1)³` plaquettes with `hol B ≠ 1`, each with
`dist1 hol B ≤ 8 R² s`; the gauge transformation by `p` only conjugates the holonomy.  No `sorry`. -/
import LongTable.S13c2

open scoped Classical
open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem len_filter_range (N : ℕ) (p : ℕ → Prop) :
    ((List.range N).filter (fun i => decide (p i))).length = ((Finset.range N).filter p).card := by
  simp [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe]

/-- the links of `Q` as a finite set -/
noncomputable def Qfin (R : ℕ) (z : Site n') : Finset (Link n') :=
  (((Finset.range (R + 1) ×ˢ Finset.range (R + 1) ×ˢ Finset.range (R + 1)) ×ˢ
      (Finset.univ : Finset (Fin 3))).filter (fun p => Cube7.okLink R p.1 p.2)).image
    (fun p => (Cube7.csite z p.1, p.2))

theorem mem_Qfin (R : ℕ) (z : Site n') (l : Link n') : l ∈ Qfin R z ↔ l ∈ Qlinks R z := by
  unfold Qfin Qlinks
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, p.2, (Finset.mem_filter.1 hp).2, rfl⟩
  · rintro ⟨⟨a, b, c⟩, μ, hok, rfl⟩
    have hj := (okLink_iff R (a, b, c) μ).1 hok
    have h0 := hj 0
    have h1 := hj 1
    have h2 := hj 2
    simp [vecP] at h0 h1 h2
    refine ⟨((a, b, c), μ), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨?_, hok⟩
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs at h0 h1 h2 <;> omega

theorem card_Qfin (R : ℕ) (z : Site n') : (Qfin R z).card ≤ 3 * (R + 1) ^ 3 := by
  unfold Qfin
  refine (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans ?_)
  simp [Finset.card_product]
  nlinarith

/-- if no link of the edge lies in `Qs`, the carrier value is `1` -/
theorem cval_eq_one (N : ℕ) (Qs : Set (Link n')) (A : Conf n' G) (ist : Link n → ℕ) (hist : ∀ e, ist e < N)
    (e : Link n) (hno : ∀ i < N, axisL N n' e i ∉ Qs) : cval N Qs A ist e = 1 := by
  unfold cval
  have hP : ((List.range (ist e)).map fun i => Ap Qs A (axisL N n' e i)).prod = 1 := by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hi
    simp [Ap, hno i (by have := hist e; omega)]
  have hS : ((List.range (N - (ist e + 1))).map fun i => Ap Qs A (axisL N n' e (ist e + 1 + i))).prod = 1 := by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hi
    simp [Ap, hno (ist e + 1 + i) (by omega)]
  rw [hP, hS]; simp

/-- the carriers that matter, as a finite set (at most one for each link of `Q`) -/
noncomputable def carrF (N R : ℕ) (z : Site n') : Finset (Link n') :=
  (Qfin R z).image (fun l =>
    if hh : ∃ e : Link n, ∃ i < N, l = axisL N n' e i then
      axisL N n' (Classical.choose hh) (istQ N R z (Classical.choose hh)) else l)

/-- the links with `B ≠ 1` lie in `Q` or are carriers of an edge that meets `Q` -/
theorem Bc_support [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (R : ℕ) (hR : R < N)
    (z : Site n') (Ub : Conf n' G) (l : Link n') (hl : Bc n N R z Ub l ≠ 1) :
    l ∈ Qfin R z ∪ carrF (n := n) N R z := by
  by_cases hq : l ∈ Qlinks R z
  · exact Finset.mem_union_left _ ((mem_Qfin R z l).2 hq)
  · apply Finset.mem_union_right
    by_cases hc : ∃ e : Link n, l = axisL N n' e (istQ N R z e)
    · obtain ⟨e, rfl⟩ := hc
      have hspec := istQ_spec N hN h R hR z e
      have hv : Bc n N R z Ub (axisL N n' e (istQ N R z e)) = cval N (Qlinks R z) _ (istQ N R z) e :=
        Bcar_carrier N hN h _ _ _ (fun e => (istQ_spec N hN h R hR z e).1)
          (fun e => (istQ_spec N hN h R hR z e).2) e
      rw [hv] at hl
      by_contra hno
      apply hl
      apply cval_eq_one N _ _ _ (fun e => (istQ_spec N hN h R hR z e).1) e
      intro i hi hmem
      apply hno
      unfold carrF
      rw [Finset.mem_image]
      refine ⟨axisL N n' e i, (mem_Qfin R z _).2 hmem, ?_⟩
      have hh : ∃ e' : Link n, ∃ j < N, axisL N n' e i = axisL N n' e' j := ⟨e, i, hi, rfl⟩
      rw [dif_pos hh]
      obtain ⟨j, hjN, hj⟩ := Classical.choose_spec hh
      have := axis_inj N hN h hi hjN hj
      rw [← this.1]
    · exact absurd (Bc_one N R z Ub l hq (fun e he => hc ⟨e, he⟩)) hl

theorem card_carrF (N R : ℕ) (z : Site n') : (carrF (n := n) N R z).card ≤ 3 * (R + 1) ^ 3 :=
  Finset.card_image_le.trans (card_Qfin R z)

/-- the (at most 12) plaquettes that may contain a link starting at `w` -/
noncomputable def cand (w : Site n') : Finset (Site n' × Fin 3) :=
  (Finset.univ : Finset (Option (Fin 3) × Fin 3)).image
    (fun p => (match p.1 with | none => w | some j => w - ee n' j, p.2))

theorem card_cand (w : Site n') : (cand w).card ≤ 12 := by
  unfold cand
  refine Finset.card_image_le.trans ?_
  simp

theorem mem_cand_none (w : Site n') (I : Fin 3) : (w, I) ∈ cand w := by
  unfold cand; rw [Finset.mem_image]; exact ⟨(none, I), Finset.mem_univ _, rfl⟩

theorem mem_cand_some (w : Site n') (j I : Fin 3) : (w - ee n' j, I) ∈ cand w := by
  unfold cand; rw [Finset.mem_image]; exact ⟨(some j, I), Finset.mem_univ _, rfl⟩

/-- a plaquette with `hol ≠ 1` contains a link with `B ≠ 1`, and lies in `cand` of the start of that link -/
theorem hol_ne_one (B : Conf n' G) (z' : Site n') (I : Fin 3) (h : hol B z' I ≠ 1) :
    ∃ l : Link n', B l ≠ 1 ∧ (z', I) ∈ cand l.1 := by
  by_contra hno
  push_neg at hno
  apply h
  have key : ∀ l : Link n', (z', I) ∈ cand l.1 → B l = 1 := by
    intro l hl
    by_contra hne
    exact hno l hne hl
  have e1 : (z', I) ∈ cand (z', (planeDirs I).1).1 := mem_cand_none z' I
  have e4 : (z', I) ∈ cand (z', (planeDirs I).2).1 := mem_cand_none z' I
  have e2 : (z', I) ∈ cand (shift (planeDirs I).1 z', (planeDirs I).2).1 := by
    have := mem_cand_some (shift (planeDirs I).1 z') (planeDirs I).1 I
    rwa [show shift (planeDirs I).1 z' - ee n' (planeDirs I).1 = z' by simp [shift]] at this
  have e3 : (z', I) ∈ cand (shift (planeDirs I).2 z', (planeDirs I).1).1 := by
    have := mem_cand_some (shift (planeDirs I).2 z') (planeDirs I).2 I
    rwa [show shift (planeDirs I).2 z' - ee n' (planeDirs I).2 = z' by simp [shift]] at this
  unfold hol
  simp only
  rw [key _ e1, key _ e2, key _ e3, key _ e4]
  simp

/-- the plaquettes that can have `hol Bc ≠ 1` -/
noncomputable def PsetK (N R : ℕ) (z : Site n') : Finset (Site n' × Fin 3) :=
  (Qfin R z ∪ carrF (n := n) N R z).biUnion (fun l => cand l.1)

theorem card_Sset (N R : ℕ) (z : Site n') : (Qfin R z ∪ carrF (n := n) N R z).card ≤ 6 * (R + 1) ^ 3 :=
  (Finset.card_union_le _ _).trans (by have := card_Qfin R z; have := card_carrF (n := n) N R z; omega)

theorem card_PsetK (N R : ℕ) (z : Site n') : (PsetK (n := n) N R z).card ≤ 72 * (R + 1) ^ 3 := by
  unfold PsetK
  have h1 := Finset.card_biUnion_le_card_mul (Qfin R z ∪ carrF (n := n) N R z)
    (fun l : Link n' => cand l.1) 12 (fun l _ => card_cand l.1)
  have h2 := card_Sset (n := n) N R z
  have h3 : (Qfin R z ∪ carrF (n := n) N R z).card * 12 ≤ (6 * (R + 1) ^ 3) * 12 :=
    Nat.mul_le_mul_right 12 h2
  have h4 : (6 * (R + 1) ^ 3) * 12 = 72 * (R + 1) ^ 3 := by ring
  omega

theorem Bc_hol_one [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (R : ℕ) (hR : R < N)
    (z : Site n') (Ub : Conf n' G) (z' : Site n') (I : Fin 3) (hP : (z', I) ∉ PsetK (n := n) N R z) :
    hol (Bc n N R z Ub) z' I = 1 := by
  by_contra hne
  obtain ⟨l, hl, hc⟩ := hol_ne_one _ z' I hne
  apply hP
  unfold PsetK
  rw [Finset.mem_biUnion]
  exact ⟨l, Bc_support N hN h R hR z Ub l hl, hc⟩

/-- the holonomy of a configuration with `dist1 ≤ d` on all links has `dist1 ≤ 4 d` -/
theorem hol_dist_le (Lg : LieData G) (E : LieEst Lg) (B : Conf n' G) (d : ℝ) (hB : ∀ l, Lg.dist1 (B l) ≤ d)
    (z' : Site n') (I : Fin 3) : Lg.dist1 (hol B z' I) ≤ 4 * d := by
  unfold hol
  simp only
  have a1 := E.dist_mul (B (z', (planeDirs I).1) * B (shift (planeDirs I).1 z', (planeDirs I).2) *
    (B (shift (planeDirs I).2 z', (planeDirs I).1))⁻¹) (B (z', (planeDirs I).2))⁻¹
  have a2 := E.dist_mul (B (z', (planeDirs I).1) * B (shift (planeDirs I).1 z', (planeDirs I).2))
    (B (shift (planeDirs I).2 z', (planeDirs I).1))⁻¹
  have a3 := E.dist_mul (B (z', (planeDirs I).1)) (B (shift (planeDirs I).1 z', (planeDirs I).2))
  rw [Lg.dist1_inv] at a1 a2
  have := hB (z', (planeDirs I).1)
  have := hB (shift (planeDirs I).1 z', (planeDirs I).2)
  have := hB (shift (planeDirs I).2 z', (planeDirs I).1)
  have := hB (z', (planeDirs I).2)
  linarith

/-- **K1b (group sizes).** If `dist1 hol(Ub,u) ≤ s` on the plaquettes of `Q`, then `dist1 B ≤ 2 R s` on `Q`,
`dist1 B ≤ 2 R² s` on every link (carriers are products of at most `R` links of `Q`), `B ≠ 1` on at most
`6 (R+1)³` links, `hol B ≠ 1` on at most `72 (R+1)³` plaquettes, and `dist1 hol B ≤ 8 R² s` everywhere. -/
theorem K1b [∀ i, NeZero (n i)] (Lg : LieData G) (E : LieEst Lg) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (R : ℕ) (hR : R < N) (z : Site n') (Ub : Conf n' G) (s : ℝ) (hs0 : 0 ≤ s)
    (h12 : ∀ a b c, a < R → b < R → c ≤ R → Lg.dist1 (hol Ub (Cube7.csite z (a, b, c)) 0) ≤ s)
    (h13 : ∀ a b c, a < R → b ≤ R → c < R → Lg.dist1 (hol Ub (Cube7.csite z (a, b, c)) 1) ≤ s)
    (h23 : ∀ a b c, a ≤ R → b < R → c < R → Lg.dist1 (hol Ub (Cube7.csite z (a, b, c)) 2) ≤ s) :
    (∀ l ∈ Qlinks R z, Lg.dist1 (Bc n N R z Ub l) ≤ 2 * R * s) ∧
    (∀ l, Lg.dist1 (Bc n N R z Ub l) ≤ 2 * R * R * s) ∧
    (∀ l, Bc n N R z Ub l ≠ 1 → l ∈ Qfin R z ∪ carrF (n := n) N R z) ∧
    (Qfin R z ∪ carrF (n := n) N R z).card ≤ 6 * (R + 1) ^ 3 ∧
    (∀ z' I, (z', I) ∉ PsetK (n := n) N R z → hol (Bc n N R z Ub) z' I = 1) ∧
    (PsetK (n := n) N R z).card ≤ 72 * (R + 1) ^ 3 ∧
    (∀ z' I, Lg.dist1 (hol (Bc n N R z Ub) z' I) ≤ 8 * R * R * s) := by
  have hW : ∀ j, R < n' j := by
    intro j
    have := Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero (NeZero.ne (n j)))
    rw [h j]; omega
  have hbox := Cube7.box_gauge Lg E Ub z R hW s hs0 h12 h13 h23
  have hQ : ∀ l ∈ Qlinks R z, Lg.dist1 (Bc n N R z Ub l) ≤ 2 * R * s := by
    rintro l ⟨u, μ, hok, rfl⟩
    rw [Bc_Q N R z Ub _ ⟨u, μ, hok, rfl⟩]
    exact hbox u μ hok
  have hRpos : ∀ l ∈ Qlinks R z, 1 ≤ R := by
    rintro l ⟨u, μ, hok, rfl⟩
    have := (okLink_iff R u μ).1 hok μ
    simp at this; omega
  have hs2 : 0 ≤ 2 * (R : ℝ) * s := by positivity
  have hall : ∀ l, Lg.dist1 (Bc n N R z Ub l) ≤ 2 * R * R * s := by
    intro l
    by_cases hq : l ∈ Qlinks R z
    · refine (hQ l hq).trans ?_
      have : (1 : ℝ) ≤ R := by exact_mod_cast hRpos l hq
      nlinarith
    · by_cases hc : ∃ e : Link n, l = axisL N n' e (istQ N R z e)
      · obtain ⟨e, rfl⟩ := hc
        have hv : Bc n N R z Ub (axisL N n' e (istQ N R z e)) = cval N (Qlinks R z) _ (istQ N R z) e :=
          Bcar_carrier N hN h _ _ _ (fun e => (istQ_spec N hN h R hR z e).1)
            (fun e => (istQ_spec N hN h R hR z e).2) e
        rw [hv]
        have hcv := cval_dist Lg E N (Qlinks R z) (gact (Cube7.kbox Ub z R) Ub) (istQ N R z)
          (fun e => (istQ_spec N hN h R hR z e).1) (fun e => (istQ_spec N hN h R hR z e).2)
          (2 * R * s) hs2 (fun l hl => by rw [← Bc_Q N R z Ub l hl]; exact hQ l hl) e
        have hcnt := axis_count_le N hN h R hR z e
        rw [len_filter_range N (fun i => axisL N n' e i ∈ Qlinks R z)] at hcv
        refine hcv.trans ?_
        have : (((Finset.range N).filter fun i => axisL N n' e i ∈ Qlinks R z).card : ℝ) ≤ R := by
          exact_mod_cast hcnt
        nlinarith
      · rw [Bc_one N R z Ub l hq (fun e he => hc ⟨e, he⟩), Lg.dist1_one]
        positivity
  refine ⟨hQ, hall, Bc_support N hN h R hR z Ub, card_Sset N R z,
    fun z' I hP => Bc_hol_one N hN h R hR z Ub z' I hP, card_PsetK N R z, fun z' I => ?_⟩
  have := hol_dist_le Lg E _ _ hall z' I
  linarith

/-- the gauge transformation by `p` only conjugates the holonomy of `B` -/
theorem hol_gact_dist (Lg : LieData G) (p : Site n' → G) (B : Conf n' G) (z' : Site n') (I : Fin 3) :
    Lg.dist1 (hol (gact p B) z' I) = Lg.dist1 (hol B z' I) := by
  rw [hol_gauge, Lg.dist1_conj]

end Blk
end Lat3
end UVLean
