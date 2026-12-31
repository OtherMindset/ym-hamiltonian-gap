/- Session C, job C8a, the block-local events: plaquettes and links inside a closed block of a fine
torus, their behaviour under the reflections and their dependence on one closed side. No `sorry`. -/
import LongTable.Rp25

open MeasureTheory Set
open scoped ENNReal

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt UVLean.Stmt2

set_option linter.unusedSectionVars false

/-- The torus of cells: sides `2 mc i`. -/
abbrev ctor (mc : Fin 3 → ℕ) : Lat3.Tor := fun i => 2 * mc i

variable {mc : Fin 3 → ℕ} [∀ i, NeZero (mc i)] {n : Lat3.Tor} [∀ i, NeZero (n i)] {M : ℕ}

/-- The relative coordinate of the site `z` in the block of the cell `c` (block side `M`). -/
def rel (M : ℕ) (c : Cell mc) (z : Lat3.Site n) (j : Fin 3) : ZMod (n j) :=
  z j - emb1 (n := ctor mc) (n' := n) M j (c j)

/-- The link `l` lies in the closed block of the cell `c`. -/
def blockLink (M : ℕ) (c : Cell mc) (l : Lat3.Link n) : Prop :=
  ∀ j, (rel M c l.1 j).val + (if l.2 = j then 1 else 0) ≤ M

/-- The plaquette `(z, I)` lies in the closed block of the cell `c`. -/
def blockPlaq (M : ℕ) (c : Cell mc) (z : Lat3.Site n) (I : Fin 3) : Prop :=
  ∀ j, (rel M c z j).val
    + (if (Lat3.planeDirs I).1 = j ∨ (Lat3.planeDirs I).2 = j then 1 else 0) ≤ M

theorem one_lt_side (j : Fin 3) : 1 < ctor mc j := by
  have := NeZero.pos (mc j); unfold ctor; omega

theorem M_lt (hM : ∀ i, n i = M * ctor mc i) (j : Fin 3) : 2 * M ≤ n j := by
  rw [hM j, mul_comm 2 M]
  have := NeZero.pos (mc j)
  exact Nat.mul_le_mul_left M (by unfold ctor; omega)

theorem M_pos (hM : ∀ i, n i = M * ctor mc i) : 0 < M := by
  rcases Nat.eq_zero_or_pos M with h | h
  · exact absurd (by rw [hM 0, h, zero_mul]) (NeZero.ne (n 0))
  · exact h

theorem flip_val_mp {N : ℕ} [NeZero N] (M e : ℕ) (hM : M < N) (r : ZMod N) (h : r.val + e ≤ M) :
    (((M - e : ℕ) : ZMod N) - r).val + e ≤ M := by
  have e1 : ((M - e : ℕ) : ZMod N) - r = ((M - e - r.val : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (show r.val ≤ M - e by omega), ZMod.natCast_zmod_val]
  rw [e1, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- The reflection of the relative coordinate inside a block. -/
theorem flip_val {N : ℕ} [NeZero N] (M e : ℕ) (hM : M < N) (r : ZMod N) :
    (((M - e : ℕ) : ZMod N) - r).val + e ≤ M ↔ r.val + e ≤ M := by
  refine ⟨fun h => ?_, flip_val_mp M e hM r⟩
  have := flip_val_mp M e hM _ h
  rwa [sub_sub_cancel] at this

/-- Reflecting the coordinate `i` of the site and the cell. -/
theorem rel_flip (hM : ∀ i, n i = M * ctor mc i) (i : Fin 3) (k : ZMod (ctor mc i)) (c : Cell mc)
    (z : Lat3.Site n) (e : ℕ) (he : e ≤ 1) :
    (rel M c (Function.update z i (2 * emb1 (n' := n) M i k - (e : ZMod (n i)) - z i)) i).val + e ≤ M
      ↔ (rel M (rfl_ i k c) z i).val + e ≤ M := by
  have M0 := M_pos hM
  have Ml : M < n i := by have := M_lt hM i; omega
  have one : emb1 (n := ctor mc) (n' := n) M i 1 = (M : ZMod (n i)) := by
    have : Fact (1 < ctor mc i) := ⟨one_lt_side i⟩
    unfold emb1; rw [ZMod.val_one, mul_one]
  have two : emb1 (n := ctor mc) (n' := n) M i (2 * k) = 2 * emb1 M i k := by
    rw [two_mul, two_mul, emb1_add M hM]
  have key : rel M c (Function.update z i (2 * emb1 (n' := n) M i k - (e : ZMod (n i)) - z i)) i
      = ((M - e : ℕ) : ZMod (n i)) - rel M (rfl_ i k c) z i := by
    unfold rel rfl_
    rw [Function.update_self, Function.update_self, emb1_sub M hM, emb1_sub M hM, two, one,
      Nat.cast_sub (show e ≤ M by omega)]
    ring
  rw [key, flip_val M e Ml]

theorem rel_other (i j : Fin 3) (h : j ≠ i) (k : ZMod (ctor mc i)) (c : Cell mc) (z : Lat3.Site n)
    (w : ZMod (n i)) : rel M c (Function.update z i w) j = rel M (rfl_ i k c) z j := by
  unfold rel rfl_
  rw [Function.update_of_ne h, Function.update_of_ne h]

theorem blockLink_refl (hM : ∀ i, n i = M * ctor mc i) (i : Fin 3) (k : ZMod (ctor mc i)) (c : Cell mc)
    (l : Lat3.Link n) :
    blockLink M c ((linkRefl i (emb1 (n' := n) M i k)).σ l) ↔ blockLink M (rfl_ i k c) l := by
  obtain ⟨z, μ⟩ := l
  unfold blockLink
  refine forall_congr' fun j => ?_
  by_cases hj : j = i
  · subst hj
    by_cases hμ : μ = j
    · have := rel_flip hM j k c z 1 le_rfl
      simpa [linkRefl, hμ] using this
    · have := rel_flip hM j k c z 0 zero_le_one
      simpa [linkRefl, hμ] using this
  · show (rel M c (Function.update z i _) j).val + (if μ = j then 1 else 0) ≤ M ↔ _
    rw [rel_other i j hj k]

theorem blockPlaq_refl (hM : ∀ i, n i = M * ctor mc i) (i : Fin 3) (k : ZMod (ctor mc i)) (c : Cell mc)
    (z : Lat3.Site n) (I : Fin 3) :
    blockPlaq M c (if (Lat3.planeDirs I).1 = i ∨ (Lat3.planeDirs I).2 = i
        then Cz i (emb1 (n' := n) M i k) z else Rz i (emb1 (n' := n) M i k) z) I
      ↔ blockPlaq M (rfl_ i k c) z I := by
  unfold blockPlaq
  refine forall_congr' fun j => ?_
  by_cases hj : j = i
  · subst hj
    by_cases h : (Lat3.planeDirs I).1 = j ∨ (Lat3.planeDirs I).2 = j
    · have := rel_flip hM j k c z 1 le_rfl
      simp only [if_pos h]
      simpa [Cz] using this
    · have := rel_flip hM j k c z 0 zero_le_one
      simp only [if_neg h]
      simpa [Rz] using this
  · have e1 : rel M c (Cz i (emb1 (n' := n) M i k) z) j = rel M (rfl_ i k c) z j :=
      rel_other i j hj k c z _
    have e2 : rel M c (Rz i (emb1 (n' := n) M i k) z) j = rel M (rfl_ i k c) z j :=
      rel_other i j hj k c z _
    by_cases h : (Lat3.planeDirs I).1 = i ∨ (Lat3.planeDirs I).2 = i
    · rw [if_pos h, e1]
    · rw [if_neg h, e2]

/-- A link of a block on one side is a closed link of that side. -/
theorem blockLink_closed (hM : ∀ i, n i = M * ctor mc i) (i : Fin 3) (k : ZMod (ctor mc i))
    (c : Cell mc) (hs : Side i k c) (hn : n i = 2 * (M * mc i)) (l : Lat3.Link n)
    (hl : blockLink M c l) :
    (linkPos (n := n) i (emb1 (n' := n) M i k) (M * mc i) hn).closed l := by
  obtain ⟨z, μ⟩ := l
  have hr := hl i
  have M0 := M_pos hM
  set j : ℕ := (c i - k).val with hj
  have jm : j < mc i := hs
  set r : ℕ := (rel M c z i).val with hr'
  have e : z i - emb1 (n' := n) M i k = ((M * j + r : ℕ) : ZMod (n i)) := by
    have e1 : z i - emb1 (n' := n) M i k = emb1 (n := ctor mc) (n' := n) M i (c i - k) + rel M c z i := by
      unfold rel; rw [emb1_sub M hM]; ring
    rw [e1, Nat.cast_add, hr', ZMod.natCast_zmod_val]
    rfl
  have bound : M * j + r + (if μ = i then 1 else 0) ≤ M * mc i := by
    have h2 : M * (j + 1) ≤ M * mc i := Nat.mul_le_mul_left M jm
    have h3 : r + (if μ = i then 1 else 0) ≤ M := hr
    rw [mul_add, mul_one] at h2
    omega
  have v : (z i - emb1 (n' := n) M i k).val = M * j + r := by
    rw [e, ZMod.val_natCast_of_lt]
    have h1 : 0 < M * mc i := Nat.mul_pos M0 (NeZero.pos _)
    omega
  refine ⟨?_, fun hf => ?_⟩
  · show (z i - emb1 (n' := n) M i k).val ≤ M * mc i
    rw [v]; omega
  · have : μ = i := of_decide_eq_true hf
    show (z i - emb1 (n' := n) M i k).val < M * mc i
    rw [v]; rw [if_pos this] at bound; omega

/-- The four links of a plaquette of a block lie in the block. -/
theorem plaq_links (hM : ∀ i, n i = M * ctor mc i) (c : Cell mc) (z : Lat3.Site n) (I : Fin 3)
    (h : blockPlaq M c z I) :
    blockLink M c (z, (Lat3.planeDirs I).1) ∧ blockLink M c (z, (Lat3.planeDirs I).2) ∧
      blockLink M c (Lat3.shift (Lat3.planeDirs I).1 z, (Lat3.planeDirs I).2) ∧
      blockLink M c (Lat3.shift (Lat3.planeDirs I).2 z, (Lat3.planeDirs I).1) := by
  have ne : (Lat3.planeDirs I).1 ≠ (Lat3.planeDirs I).2 := by
    fin_cases I <;> simp [Lat3.planeDirs]
  unfold blockPlaq at h
  revert ne h
  generalize (Lat3.planeDirs I).1 = μ
  generalize (Lat3.planeDirs I).2 = ν
  intro h ne
  have low : ∀ d, (μ = d ∨ ν = d) → ∀ j, (rel M c z j).val + (if d = j then 1 else 0) ≤ M := by
    intro d hd j
    refine le_trans (Nat.add_le_add_left ?_ _) (h j)
    by_cases hdj : d = j
    · subst hdj; simp [hd]
    · simp [hdj]
  have sh : ∀ a b : Fin 3, a ≠ b → (μ = a ∨ ν = a) → (μ = b ∨ ν = b) →
      blockLink M c (Lat3.shift a z, b) := by
    intro a b hab ha hb j
    show (rel M c (Lat3.shift a z) j).val + (if b = j then 1 else 0) ≤ M
    by_cases hj : j = a
    · subst hj
      have hr : (rel M c z j).val + 1 ≤ M := by
        have := h j; rwa [if_pos ha] at this
      have e : rel M c (Lat3.shift j z) j = (((rel M c z j).val + 1 : ℕ) : ZMod (n j)) := by
        unfold rel
        rw [shift_same, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]; ring
      have Ml := M_lt hM j
      have M0 := M_pos hM
      rw [e, ZMod.val_natCast_of_lt (by omega), if_neg (Ne.symm hab)]
      omega
    · have e : rel M c (Lat3.shift a z) j = rel M c z j := by
        unfold rel; rw [shift_ne (Ne.symm hj)]
      rw [e]
      exact low b hb j
  exact ⟨low μ (Or.inl rfl), low ν (Or.inr rfl), sh μ ν ne (Or.inl rfl) (Or.inr rfl),
    sh ν μ ne.symm (Or.inr rfl) (Or.inl rfl)⟩

/-- Every link lies in some block. -/
theorem link_in_block (hM : ∀ i, n i = M * ctor mc i) (l : Lat3.Link n) :
    ∃ c : Cell mc, blockLink M c l := by
  have M0 := M_pos hM
  refine ⟨fun j => (((l.1 j).val / M : ℕ) : ZMod (ctor mc j)), fun j => ?_⟩
  have lt : (l.1 j).val / M < ctor mc j := by
    rw [Nat.div_lt_iff_lt_mul M0, mul_comm, ← hM j]; exact ZMod.val_lt _
  have e : rel M (fun j => (((l.1 j).val / M : ℕ) : ZMod (ctor mc j))) l.1 j
      = (((l.1 j).val % M : ℕ) : ZMod (n j)) := by
    unfold rel emb1
    rw [ZMod.val_natCast_of_lt lt, sub_eq_iff_eq_add, ← Nat.cast_add, Nat.mod_add_div,
      ZMod.natCast_zmod_val]
  have m := Nat.mod_lt (l.1 j).val M0
  have Ml := M_lt hM j
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  split_ifs <;> omega

theorem plaq_in_block (hM : ∀ i, n i = M * ctor mc i) (z : Lat3.Site n) (I : Fin 3) :
    ∃ c : Cell mc, blockPlaq M c z I := by
  have M0 := M_pos hM
  refine ⟨fun j => (((z j).val / M : ℕ) : ZMod (ctor mc j)), fun j => ?_⟩
  have lt : (z j).val / M < ctor mc j := by
    rw [Nat.div_lt_iff_lt_mul M0, mul_comm, ← hM j]; exact ZMod.val_lt _
  have e : rel M (fun j => (((z j).val / M : ℕ) : ZMod (ctor mc j))) z j
      = (((z j).val % M : ℕ) : ZMod (n j)) := by
    unfold rel emb1
    rw [ZMod.val_natCast_of_lt lt, sub_eq_iff_eq_add, ← Nat.cast_add, Nat.mod_add_div,
      ZMod.natCast_zmod_val]
  have m := Nat.mod_lt (z j).val M0
  have Ml := M_lt hM j
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  split_ifs <;> omega

/-! ### Block-local families of events -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  (Θ : (i : Fin 3) → ZMod (ctor mc i) → Ω → Ω) (sub : (i : Fin 3) → ZMod (ctor mc i) → MeasurableSpace Ω)

/-- A family of events indexed by the cells that is carried by `Θ` to the reflected family, and whose
members on one side are measurable for that side. -/
structure Local (E : Cell mc → Set Ω) : Prop where
  meas : ∀ c, MeasurableSet (E c)
  side : ∀ i k c, Side i k c → MeasurableSet[sub i k] (E c)
  preimage : ∀ i k c, Θ i k ⁻¹' E c = E (rfl_ i k c)

theorem Local.inter {E F : Cell mc → Set Ω} (hE : Local Θ sub E) (hF : Local Θ sub F) :
    Local Θ sub (fun c => E c ∩ F c) where
  meas c := (hE.meas c).inter (hF.meas c)
  side i k c h := MeasurableSet.inter (m := sub i k) (hE.side i k c h) (hF.side i k c h)
  preimage i k c := by rw [preimage_inter, hE.preimage, hF.preimage]

theorem Local.iInter {ι : Type*} [Countable ι] {E : ι → Cell mc → Set Ω} (h : ∀ a, Local Θ sub (E a)) :
    Local Θ sub (fun c => ⋂ a, E a c) where
  meas c := MeasurableSet.iInter fun a => (h a).meas c
  side i k c hs := @MeasurableSet.iInter Ω ι (sub i k) _ _ fun a => (h a).side i k c hs
  preimage i k c := by simp only [preimage_iInter, fun a => (h a).preimage i k c]

/-- A configuration on a fine torus (`M` fine sites per cell) that the reflections of `Ω` reflect, and
whose closed-side links are functions of the closed side. -/
structure Obs (M : ℕ) (X : Ω → Lat3.Conf n G) [Group G] [MeasurableSpace G] : Prop where
  size : ∀ i, n i = M * ctor mc i
  meas : ∀ l, Measurable fun ω => X ω l
  equiv : ∀ i k ω, X (Θ i k ω) = Th i (emb1 (n' := n) M i k) (X ω)
  side : ∀ i k (hn : n i = 2 * (M * mc i)) l,
    (linkPos (n := n) i (emb1 (n' := n) M i k) (M * mc i) hn).closed l →
      @Measurable Ω G (sub i k) _ fun ω => X ω l

theorem half_size (hM : ∀ i, n i = M * ctor mc i) (i : Fin 3) : n i = 2 * (M * mc i) := by
  rw [hM i]; unfold ctor; ring

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {Θ sub}

theorem measurable_list_prod {α : Type*} {m : MeasurableSpace α} (f : ℕ → α → G) (N : ℕ)
    (h : ∀ j < N, Measurable (f j)) : Measurable fun a => ((List.range N).map fun j => f j a).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    exact (ih fun j hj => h j (Nat.lt_succ_of_lt hj)).mul (h N (Nat.lt_succ_self N))

/-- Decimation of an observable is an observable with the smaller block. -/
theorem Obs.dec {n' : Lat3.Tor} [∀ i, NeZero (n' i)] {N : ℕ} {X : Ω → Lat3.Conf n G}
    (h : Obs Θ sub (N * M) X) (hN : ∀ i, n i = N * n' i) (hM : ∀ i, n' i = M * ctor mc i) :
    Obs Θ sub M (fun ω => Lat3.dec N hN (X ω)) where
  size := hM
  meas l := measurable_list_prod _ N fun j _ => h.meas _
  equiv i k ω := by
    have e : emb1 (n := n') (n' := n) N i (emb1 (n' := n') M i k) = emb1 (n' := n) (N * M) i k := by
      show ((N * (emb1 (n' := n') M i k).val : ℕ) : ZMod (n i)) = (((N * M) * k.val : ℕ) : ZMod (n i))
      rw [emb1_val M hM, mul_assoc]
    have hi : 1 < n' i := by
      have := M_lt hM i; have := M_pos hM; omega
    rw [h.equiv i k ω, ← e]
    exact dec_Th N hN i _ hi (X ω)
  side i k hn l hl := by
    have hn2 : n i = 2 * (N * (M * mc i)) := by rw [hN i, hn]; ring
    have hn3 : n i = 2 * ((N * M) * mc i) := by rw [hn2, mul_assoc]
    refine @measurable_list_prod G _ _ _ _ _ _ _ _ Ω (sub i k)
      (fun j ω => X ω (Lat3.embSite N n l.1 + j • Lat3.ee n l.2, l.2)) N fun j hj => ?_
    refine h.side i k hn3 _ ?_
    have c := closed_fine N hN i (emb1 (n' := n') M i k) (M * mc i) hn hn2 l hl j hj
    have e : emb1 (n := n') (n' := n) N i (emb1 (n' := n') M i k) = emb1 (n' := n) (N * M) i k := by
      show ((N * (emb1 (n' := n') M i k).val : ℕ) : ZMod (n i)) = (((N * M) * k.val : ℕ) : ZMod (n i))
      rw [emb1_val M hM, mul_assoc]
    rw [e] at c
    exact ⟨c.1.trans_eq (mul_assoc _ _ _).symm, fun hf => (c.2 hf).trans_eq (mul_assoc _ _ _).symm⟩

theorem meas_hol {α : Type*} {m : MeasurableSpace α} (X : α → Lat3.Conf n G) (z : Lat3.Site n)
    (I : Fin 3) (μ1 : Measurable fun a => X a (z, (Lat3.planeDirs I).1))
    (μ2 : Measurable fun a => X a (Lat3.shift (Lat3.planeDirs I).1 z, (Lat3.planeDirs I).2))
    (μ3 : Measurable fun a => X a (Lat3.shift (Lat3.planeDirs I).2 z, (Lat3.planeDirs I).1))
    (μ4 : Measurable fun a => X a (z, (Lat3.planeDirs I).2)) :
    Measurable fun a => Lat3.hol (X a) z I := by
  unfold Lat3.hol
  exact ((μ1.mul μ2).mul μ3.inv).mul μ4.inv

/-- A set of plaquette values that does not see conjugation or inversion. -/
structure Invariant (S : Set G) : Prop where
  meas : MeasurableSet S
  conj : ∀ g h : G, h * g * h⁻¹ ∈ S ↔ g ∈ S
  inv : ∀ g : G, g⁻¹ ∈ S ↔ g ∈ S

theorem Invariant.compl {S : Set G} (h : Invariant S) : Invariant Sᶜ :=
  ⟨h.meas.compl, fun g k => not_congr (h.conj g k), fun g => not_congr (h.inv g)⟩

/-- "All plaquettes of the block are in `S`" is a block-local family. -/
theorem local_good {X : Ω → Lat3.Conf n G} (h : Obs Θ sub M X) {S : Set G} (hS : Invariant S) :
    Local Θ sub (fun c => {ω | ∀ z I, blockPlaq M c z I → Lat3.hol (X ω) z I ∈ S}) where
  meas c := by
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun z => MeasurableSet.iInter fun I => MeasurableSet.iInter fun _ => ?_
    exact meas_hol X z I (h.meas _) (h.meas _) (h.meas _) (h.meas _) hS.meas
  side i k c hs := by
    have hn := half_size h.size i
    simp only [setOf_forall]
    refine @MeasurableSet.iInter Ω _ (sub i k) _ _ fun z =>
      @MeasurableSet.iInter Ω _ (sub i k) _ _ fun I =>
      @MeasurableSet.iInter Ω _ (sub i k) _ _ fun hz => ?_
    obtain ⟨l1, l4, l2, l3⟩ := plaq_links h.size c z I hz
    have mm : ∀ l, blockLink M c l → @Measurable Ω G (sub i k) _ fun ω => X ω l := fun l hl =>
      h.side i k hn l (blockLink_closed h.size i k c hs hn l hl)
    exact @meas_hol n _ G _ _ _ _ _ _ _ _ Ω (sub i k) X z I (mm _ l1) (mm _ l2) (mm _ l3) (mm _ l4)
      S hS.meas
  preimage i k c := by
    ext ω
    simp only [mem_preimage, mem_setOf_eq, h.equiv i k ω]
    constructor
    · intro H z I hz
      set r := fun w : Lat3.Site n => if (Lat3.planeDirs I).1 = i ∨ (Lat3.planeDirs I).2 = i
        then Cz i (emb1 (n' := n) M i k) w else Rz i (emb1 (n' := n) M i k) w with hr
      have invol : r (r z) = z := by
        simp only [hr]
        split_ifs
        · unfold Cz
          rw [Function.update_self, Function.update_idem, sub_sub_cancel, Function.update_eq_self]
        · unfold Rz
          rw [Function.update_self, Function.update_idem, sub_sub_cancel, Function.update_eq_self]
      have b : blockPlaq M c (r z) I := (blockPlaq_refl h.size i k c z I).2 hz
      have := H (r z) I b
      rw [hol_refl (fun g => g ∈ S) hS.conj hS.inv i _ (X ω) (r z) I] at this
      have e : (if (Lat3.planeDirs I).1 = i ∨ (Lat3.planeDirs I).2 = i
          then Cz i (emb1 (n' := n) M i k) (r z) else Rz i (emb1 (n' := n) M i k) (r z)) = r (r z) := rfl
      rwa [e, invol] at this
    · intro H z I hz
      rw [hol_refl (fun g => g ∈ S) hS.conj hS.inv i _ (X ω) z I]
      refine H _ I ((blockPlaq_refl h.size i k (rfl_ i k c) z I).2 ?_)
      rwa [rfl_rfl]

end UVLean.Rp
