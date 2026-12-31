/- Reply 31 / reply 32, job K1a (part 1): list-product lemmas, the axis links of a coarse edge, and the
carrier construction `Bcar`: a configuration that equals `A` on a set `Qs` of links, has one carrier on each
coarse edge, is `1` elsewhere, and has `dec Bcar = 1`.  No `sorry`. -/
import LongTable.S8m3
import LongTable.S7a2

open scoped Classical
open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-! ### lists -/

theorem range_map_split {α : Type*} (g : ℕ → α) (j m : ℕ) :
    (List.range (j + 1 + m)).map g =
      (List.range j).map g ++ g j :: (List.range m).map (fun i => g (j + 1 + i)) := by
  rw [List.range_add, List.range_succ, List.map_append, List.map_append, List.map_map]
  simp [Function.comp_def]

theorem prod_range_split (g : ℕ → G) (j m : ℕ) :
    ((List.range (j + 1 + m)).map g).prod =
      ((List.range j).map g).prod * g j * ((List.range m).map (fun i => g (j + 1 + i))).prod := by
  rw [range_map_split, List.prod_append, List.prod_cons, mul_assoc]

theorem list_dist (Lg : LieData G) (E : LieEst Lg) (d : ℝ) (hd : 0 ≤ d) :
    ∀ L : List G, (∀ x ∈ L, x ≠ 1 → Lg.dist1 x ≤ d) →
      Lg.dist1 L.prod ≤ d * (L.countP (fun x => x ≠ 1) : ℕ) := by
  intro L
  induction L with
  | nil => intro _; simp [Lg.dist1_one]
  | cons a L ih =>
    intro h
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases ha : a = 1
    · subst ha
      simpa [List.countP_cons] using ih'
    · have h1 := h a (List.mem_cons_self) ha
      have := E.dist_mul a L.prod
      rw [List.prod_cons, List.countP_cons_of_pos (by simpa using ha)]
      push_cast
      nlinarith

/-! ### axis links -/

/-- the `i`-th link of the coarse edge `e` (a link of the fine torus on the axis of `e`) -/
def axisL (N : ℕ) (n' : Tor) {n : Tor} (e : Link n) (i : ℕ) : Link n' :=
  (embSite N n' e.1 + i • ee n' e.2, e.2)

theorem dec_eq_axis (N : ℕ) (h : ∀ i, n' i = N * n i) (U : Conf n' G) (e : Link n) :
    dec N h U e = ((List.range N).map fun i => U (axisL N n' e i)).prod := rfl

theorem axis_inj [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) {e e' : Link n} {i i' : ℕ}
    (hi : i < N) (hi' : i' < N) (he : axisL N n' e i = axisL N n' e' i') : e = e' ∧ i = i' := by
  obtain ⟨w, μ⟩ := e
  obtain ⟨w', μ'⟩ := e'
  simp only [axisL, Prod.mk.injEq] at he
  obtain ⟨hs, rfl⟩ := he
  have coord : ∀ c : Fin 3, (if c = μ then i else 0) = (if c = μ then i' else 0) ∧
      (w c).val = (w' c).val := by
    intro c
    have hc := congrFun hs c
    rw [site_coord (n' := n') N i μ w c, site_coord (n' := n') N i' μ w' c] at hc
    rw [ZMod.natCast_eq_natCast_iff', h c] at hc
    have hw := ZMod.val_lt (w c)
    have hw' := ZMod.val_lt (w' c)
    have hδ : (if c = μ then i else 0) < N := by split_ifs <;> omega
    have hδ' : (if c = μ then i' else 0) < N := by split_ifs <;> omega
    have hl : N * (w c).val + (if c = μ then i else 0) < N * n c := by
      have : N * ((w c).val + 1) ≤ N * n c := Nat.mul_le_mul_left _ hw
      nlinarith
    have hl' : N * (w' c).val + (if c = μ then i' else 0) < N * n c := by
      have : N * ((w' c).val + 1) ≤ N * n c := Nat.mul_le_mul_left _ hw'
      nlinarith
    rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'] at hc
    have d1 := dm N hN (w c).val _ hδ
    have d2 := dm N hN (w' c).val _ hδ'
    rw [hc] at d1
    exact ⟨by rw [← d1.2, d2.2], by rw [← d1.1, d2.1]⟩
  have hw : w = w' := funext fun c => ZMod.val_injective _ (coord c).2
  have hi2 : i = i' := by simpa using (coord μ).1
  exact ⟨by rw [hw], hi2⟩

/-! ### the carrier construction -/

/-- `A` on `Qs`, `1` elsewhere -/
noncomputable def Ap (Qs : Set (Link n')) (A : Conf n' G) : Conf n' G := fun l => if l ∈ Qs then A l else 1

/-- the value that makes the ordered product along the edge `e` equal to `1`: the carrier is the
`ist e`-th link of the edge -/
noncomputable def cval (N : ℕ) (Qs : Set (Link n')) (A : Conf n' G) (ist : Link n → ℕ) (e : Link n) : G :=
  (((List.range (ist e)).map fun i => Ap Qs A (axisL N n' e i)).prod)⁻¹ *
  (((List.range (N - (ist e + 1))).map fun i => Ap Qs A (axisL N n' e (ist e + 1 + i))).prod)⁻¹

/-- `Bcar`: `A` on `Qs`, the carrier value on the carrier of each coarse edge, `1` elsewhere -/
noncomputable def Bcar (N : ℕ) (Qs : Set (Link n')) (A : Conf n' G) (ist : Link n → ℕ) : Conf n' G :=
  fun l => if l ∈ Qs then A l else
    if hc : ∃ e : Link n, l = axisL N n' e (ist e) then cval N Qs A ist (Classical.choose hc) else 1

theorem Bcar_Q (N : ℕ) (Qs : Set (Link n')) (A : Conf n' G) (ist : Link n → ℕ) (l : Link n')
    (hl : l ∈ Qs) : Bcar N Qs A ist l = A l := by
  simp [Bcar, hl]

theorem Bcar_carrier [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (Qs : Set (Link n')) (A : Conf n' G)
    (ist : Link n → ℕ) (hist : ∀ e, ist e < N) (hnot : ∀ e, axisL N n' e (ist e) ∉ Qs) (e : Link n) :
    Bcar N Qs A ist (axisL N n' e (ist e)) = cval N Qs A ist e := by
  have hc : ∃ e' : Link n, axisL N n' e (ist e) = axisL N n' e' (ist e') := ⟨e, rfl⟩
  simp only [Bcar, if_neg (hnot e), dif_pos hc]
  have := axis_inj N hN h (hist _) (hist _) (Classical.choose_spec hc)
  rw [← this.1]

theorem Bcar_other (N : ℕ) (Qs : Set (Link n')) (A : Conf n' G) (ist : Link n → ℕ) (l : Link n')
    (hl : l ∉ Qs) (hc : ∀ e, l ≠ axisL N n' e (ist e)) : Bcar N Qs A ist l = 1 := by
  have : ¬ ∃ e : Link n, l = axisL N n' e (ist e) := fun ⟨e, he⟩ => hc e he
  simp [Bcar, hl, this]

/-- **`dec Bcar = 1`.** -/
theorem dec_Bcar [∀ i, NeZero (n i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (Qs : Set (Link n')) (A : Conf n' G)
    (ist : Link n → ℕ) (hist : ∀ e, ist e < N) (hnot : ∀ e, axisL N n' e (ist e) ∉ Qs) :
    dec N h (Bcar N Qs A ist) = 1 := by
  funext e
  rw [dec_eq_axis]
  have hg : ∀ i, i < N → i ≠ ist e → Bcar N Qs A ist (axisL N n' e i) = Ap Qs A (axisL N n' e i) := by
    intro i hi hne
    by_cases hq : axisL N n' e i ∈ Qs
    · rw [Bcar_Q N Qs A ist _ hq]; simp [Ap, hq]
    · rw [Bcar_other N Qs A ist _ hq]
      · simp [Ap, hq]
      · intro e' he'
        have := axis_inj N hN h hi (hist e') he'
        exact hne (by rw [this.2, ← this.1])
  obtain ⟨m, hm⟩ : ∃ m, N = ist e + 1 + m := ⟨N - (ist e + 1), by have := hist e; omega⟩
  have hNm : N - (ist e + 1) = m := by omega
  have e1 : ((List.range N).map fun i => Bcar N Qs A ist (axisL N n' e i)) =
      (List.range (ist e + 1 + m)).map fun i => Bcar N Qs A ist (axisL N n' e i) := by rw [← hm]
  rw [e1, prod_range_split]
  have hP : ((List.range (ist e)).map fun i => Bcar N Qs A ist (axisL N n' e i)) =
      (List.range (ist e)).map fun i => Ap Qs A (axisL N n' e i) :=
    List.map_congr_left fun i hi => hg i (by have := List.mem_range.1 hi; have := hist e; omega)
      (by have := List.mem_range.1 hi; omega)
  have hS : ((List.range m).map fun i => Bcar N Qs A ist (axisL N n' e (ist e + 1 + i))) =
      (List.range m).map fun i => Ap Qs A (axisL N n' e (ist e + 1 + i)) :=
    List.map_congr_left fun i hi => hg _ (by have := List.mem_range.1 hi; omega)
      (by omega)
  rw [hP, hS, Bcar_carrier N hN h Qs A ist hist hnot e]
  unfold cval
  rw [hNm]
  simp only [Pi.one_apply]
  group

/-- the size of a carrier: at most `d` times the number of links of the edge that lie in `Qs` -/
theorem cval_dist (Lg : LieData G) (E : LieEst Lg) (N : ℕ) (Qs : Set (Link n')) (A : Conf n' G)
    (ist : Link n → ℕ) (hist : ∀ e, ist e < N) (hnot : ∀ e, axisL N n' e (ist e) ∉ Qs)
    (d : ℝ) (hd : 0 ≤ d) (hA : ∀ l ∈ Qs, Lg.dist1 (A l) ≤ d) (e : Link n) :
    Lg.dist1 (cval N Qs A ist e) ≤
      d * (((List.range N).filter fun i => axisL N n' e i ∈ Qs).length : ℕ) := by
  obtain ⟨m, hm⟩ : ∃ m, N = ist e + 1 + m := ⟨N - (ist e + 1), by have := hist e; omega⟩
  have hNm : N - (ist e + 1) = m := by omega
  set f : ℕ → G := fun i => Ap Qs A (axisL N n' e i) with hf
  have hfj : f (ist e) = 1 := by simp [hf, Ap, hnot e]
  have hfd : ∀ i, f i ≠ 1 → Lg.dist1 (f i) ≤ d ∧ axisL N n' e i ∈ Qs := by
    intro i hi
    by_cases hq : axisL N n' e i ∈ Qs
    · exact ⟨by simp only [hf, Ap, if_pos hq]; exact hA _ hq, hq⟩
    · exact absurd (by simp [hf, Ap, hq]) hi
  unfold cval
  rw [hNm]
  set Pl := (List.range (ist e)).map f with hPl
  set Sl := (List.range m).map (fun i => f (ist e + 1 + i)) with hSl
  have hd1 := list_dist Lg E d hd Pl (by
    intro x hx hx1
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact (hfd i hx1).1)
  have hd2 := list_dist Lg E d hd Sl (by
    intro x hx hx1
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact (hfd _ hx1).1)
  have hsplit : (List.range N).map f = Pl ++ f (ist e) :: Sl := by
    rw [hm]; exact range_map_split f (ist e) m
  have hcn : ((List.range N).map f).countP (fun x => x ≠ 1) = Pl.countP (fun x => x ≠ 1) +
      Sl.countP (fun x => x ≠ 1) := by
    rw [hsplit, List.countP_append, List.countP_cons_of_neg (by simp [hfj])]
  have hle : ((List.range N).map f).countP (fun x => x ≠ 1) ≤
      ((List.range N).filter fun i => axisL N n' e i ∈ Qs).length := by
    rw [List.countP_map, ← List.countP_eq_length_filter]
    exact List.countP_mono_left (fun i _ hi => by simpa using (hfd i (by simpa using hi)).2)
  calc Lg.dist1 ((Pl.prod)⁻¹ * (Sl.prod)⁻¹) ≤ Lg.dist1 (Pl.prod)⁻¹ + Lg.dist1 (Sl.prod)⁻¹ := E.dist_mul _ _
    _ = Lg.dist1 Pl.prod + Lg.dist1 Sl.prod := by rw [Lg.dist1_inv, Lg.dist1_inv]
    _ ≤ d * (Pl.countP (fun x => x ≠ 1) : ℕ) + d * (Sl.countP (fun x => x ≠ 1) : ℕ) := add_le_add hd1 hd2
    _ = d * (((List.range N).map f).countP (fun x => x ≠ 1) : ℕ) := by rw [hcn]; push_cast; ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hd
        exact_mod_cast hle

end Blk
end Lat3
end UVLean
