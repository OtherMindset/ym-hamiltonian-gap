/- Session C, job C2: the chessboard estimate on a torus of cells with even sides, abstract form.
   No `sorry`. -/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.ZMod.Basic

open MeasureTheory Finset

namespace UVLean.Rp

/-- Cells of the torus with sides `2 m i`. -/
abbrev Cell {d : ℕ} (m : Fin d → ℕ) := (i : Fin d) → ZMod (2 * m i)

variable {d : ℕ} {m : Fin d → ℕ} [∀ i, NeZero (m i)]

/-- Reflection of the cells in the planes `k` and `k + m i` of direction `i`. -/
def rfl_ (i : Fin d) (k : ZMod (2 * m i)) (c : Cell m) : Cell m :=
  Function.update c i (2 * k - 1 - c i)

/-- The side of these planes that starts at `k`. -/
def Side (i : Fin d) (k : ZMod (2 * m i)) (c : Cell m) : Prop := (c i - k).val < m i

instance (i : Fin d) (k : ZMod (2 * m i)) : DecidablePred (Side (m := m) i k) :=
  fun c => inferInstanceAs (Decidable ((c i - k).val < m i))

theorem rfl_rfl (i : Fin d) (k : ZMod (2 * m i)) (c : Cell m) : rfl_ i k (rfl_ i k c) = c := by
  unfold rfl_
  rw [Function.update_self, Function.update_idem, sub_sub_cancel, Function.update_eq_self]

theorem val_neg_sub_one {N : ℕ} [NeZero N] (y : ZMod N) : (-y - 1).val = N - 1 - y.val := by
  have hy := ZMod.val_lt y
  have e : -y - 1 = ((N - 1 - y.val : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by have := NeZero.pos N; omega),
      ZMod.natCast_self, ZMod.natCast_zmod_val, Nat.cast_one]
    ring
  rw [e, ZMod.val_natCast_of_lt (by omega)]

theorem side_rfl (i : Fin d) (k : ZMod (2 * m i)) (c : Cell m) :
    Side i k (rfl_ i k c) ↔ ¬ Side i k c := by
  unfold Side rfl_
  rw [Function.update_self]
  have e : 2 * k - 1 - c i - k = -(c i - k) - 1 := by ring
  rw [e, val_neg_sub_one]
  have := ZMod.val_lt (c i - k)
  omega

/-- The hypotheses of the chessboard estimate. `sub i k` is the σ-algebra of the functions of the
closed side of the planes `(k, k + m i)` that starts at `k`. -/
structure Chessboard (m : Fin d → ℕ) [∀ i, NeZero (m i)] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (E : Cell m → Set Ω) where
  Θ : (i : Fin d) → ZMod (2 * m i) → Ω → Ω
  preserving : ∀ i k, MeasurePreserving (Θ i k) P P
  involutive : ∀ i k, Function.Involutive (Θ i k)
  sub : (i : Fin d) → ZMod (2 * m i) → MeasurableSpace Ω
  sub_le : ∀ i k, sub i k ≤ mΩ
  meas : ∀ c, MeasurableSet (E c)
  meas_side : ∀ i k c, Side i k c → MeasurableSet[sub i k] (E c)
  preimage : ∀ i k c, Θ i k ⁻¹' E c = E (rfl_ i k c)
  positive : ∀ i k (F : Ω → ℝ), Measurable[sub i k] F → (∃ B, ∀ ω, |F ω| ≤ B) →
    0 ≤ ∫ ω, F ω * F (Θ i k ω) ∂P

/-! ### The combinatorial step -/

/-- On a cycle of even length: a nonempty member of a family closed under "keep one half and
reflect it" leads to the whole cycle. -/
theorem cycle_full {n : ℕ} [NeZero n] (Q : Set (ZMod (2 * n)) → Prop)
    (hQ : ∀ R k, Q R → ∃ R', Q R' ∧ ∀ x ∈ R, (x - k).val < n → x ∈ R' ∧ 2 * k - 1 - x ∈ R')
    (h : ∃ R, Q R ∧ R.Nonempty) : ∃ R, Q R ∧ ∀ x, x ∈ R := by
  classical
  have hn : 0 < n := NeZero.pos n
  -- runs of length `ℓ`
  let Run : ℕ → Prop := fun ℓ => ∃ R a, Q R ∧ ∀ t < ℓ, a + (t : ZMod (2 * n)) ∈ R
  have full : ∀ ℓ, n ≤ ℓ → Run ℓ → ∃ R, Q R ∧ ∀ x, x ∈ R := by
    rintro ℓ hℓ ⟨R, a, hR, hrun⟩
    obtain ⟨R', hR', h'⟩ := hQ R a hR
    refine ⟨R', hR', fun x => ?_⟩
    have mem : ∀ y : ZMod (2 * n), (y - a).val < n → y ∈ R ∧ (y - a).val < n := by
      intro y hy
      have := hrun (y - a).val (lt_of_lt_of_le hy hℓ)
      rw [ZMod.natCast_zmod_val, add_sub_cancel] at this
      exact ⟨this, hy⟩
    by_cases hx : (x - a).val < n
    · exact (h' x (mem x hx).1 hx).1
    · set y := 2 * a - 1 - x with hy
      have hy' : (y - a).val < n := by
        have e : y - a = -(x - a) - 1 := by rw [hy]; ring
        rw [e, val_neg_sub_one]
        have := ZMod.val_lt (x - a)
        omega
      have h2 := (h' y (mem y hy').1 hy').2
      have e : 2 * a - 1 - y = x := by rw [hy]; ring
      rwa [e] at h2
  have double : ∀ ℓ, ℓ < n → Run ℓ → Run (2 * ℓ) := by
    rintro ℓ hℓ ⟨R, a, hR, hrun⟩
    obtain ⟨R', hR', h'⟩ := hQ R a hR
    refine ⟨R', a - (ℓ : ZMod (2 * n)), hR', fun t ht => ?_⟩
    have key : ∀ s < ℓ, a + (s : ZMod (2 * n)) ∈ R' ∧
        2 * a - 1 - (a + (s : ZMod (2 * n))) ∈ R' := by
      intro s hs
      refine h' _ (hrun s hs) ?_
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
      omega
    rcases lt_or_ge t ℓ with htl | htl
    · have h2 := (key (ℓ - 1 - t) (by omega)).2
      have e : 2 * a - 1 - (a + ((ℓ - 1 - t : ℕ) : ZMod (2 * n)))
          = a - (ℓ : ZMod (2 * n)) + (t : ZMod (2 * n)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
      rwa [e] at h2
    · have h1 := (key (t - ℓ) (by omega)).1
      have e : a + ((t - ℓ : ℕ) : ZMod (2 * n))
          = a - (ℓ : ZMod (2 * n)) + (t : ZMod (2 * n)) := by
        rw [Nat.cast_sub htl]; ring
      rwa [e] at h1
  have grow : ∀ j ℓ, n ≤ ℓ + j → 1 ≤ ℓ → Run ℓ → ∃ R, Q R ∧ ∀ x, x ∈ R := by
    intro j
    induction j with
    | zero => intro ℓ h1 _ hr; exact full ℓ (by omega) hr
    | succ j ih =>
      intro ℓ h1 h2 hr
      rcases lt_or_ge ℓ n with hl | hl
      · exact ih (2 * ℓ) (by omega) (by omega) (double ℓ hl hr)
      · exact full ℓ hl hr
  obtain ⟨R, hR, a, ha⟩ := h
  refine grow n 1 (by omega) le_rfl ⟨R, a, hR, fun t ht => ?_⟩
  have : t = 0 := by omega
  subst this
  simpa using ha

/-- Keep the cells of `A` on one side and add their mirror images. -/
def half (i : Fin d) (k : ZMod (2 * m i)) (p : Cell m → Prop) [DecidablePred p]
    (A : Finset (Cell m)) : Finset (Cell m) :=
  A.filter p ∪ (A.filter p).image (rfl_ i k)

/-- From a nonempty member of a family closed under `half` one reaches the whole torus. -/
theorem torus_full (M : Finset (Cell m) → Prop)
    (hM : ∀ A i k, M A → M (half i k (Side i k) A)) {A₀ : Finset (Cell m)} (h0 : M A₀)
    (hne : A₀.Nonempty) : M univ := by
  obtain ⟨b, hb⟩ := hne
  -- after `j` directions, `A` contains all cells that agree with `b'` from direction `j` on
  have step : ∀ j : ℕ, j ≤ d → ∃ (A : Finset (Cell m)) (b' : Cell m), M A ∧
      ∀ c : Cell m, (∀ i : Fin d, j ≤ i.val → c i = b' i) → c ∈ A := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨A₀, b, h0, fun c hc => ?_⟩
      have : c = b := funext fun i => hc i (Nat.zero_le _)
      rwa [this]
    | succ j ih =>
      intro hj
      obtain ⟨A, b', hA, hsl⟩ := ih (by omega)
      set i : Fin d := ⟨j, by omega⟩ with hi
      set Q : Set (ZMod (2 * m i)) → Prop := fun R => ∃ A, M A ∧
        ∀ v ∈ R, ∀ c : Cell m, c i = v → (∀ i' : Fin d, j + 1 ≤ i'.val → c i' = b' i') →
          (∀ i' : Fin d, j ≤ i'.val → c i' = Function.update b' i v i') ∧ c ∈ A with hQdef
      have hslice : ∀ (v : ZMod (2 * m i)) (c : Cell m), c i = v →
          (∀ i' : Fin d, j + 1 ≤ i'.val → c i' = b' i') →
          ∀ i' : Fin d, j ≤ i'.val → c i' = Function.update b' i v i' := by
        intro v c hv hc i' hi'
        rcases eq_or_ne i' i with h | h
        · subst h; rw [Function.update_self, hv]
        · rw [Function.update_of_ne h]
          refine hc i' ?_
          have : i'.val ≠ j := fun e => h (Fin.ext e)
          omega
      have hQ : ∀ R k, Q R → ∃ R', Q R' ∧
          ∀ x ∈ R, (x - k).val < m i → x ∈ R' ∧ 2 * k - 1 - x ∈ R' := by
        rintro R k ⟨B, hB, hR⟩
        refine ⟨{x | ∀ c : Cell m, c i = x → (∀ i' : Fin d, j + 1 ≤ i'.val → c i' = b' i') →
          c ∈ half i k (Side i k) B}, ⟨_, hM B i k hB, fun v hv c h1 h2 =>
          ⟨hslice v c h1 h2, hv c h1 h2⟩⟩, fun x hx hxk => ⟨?_, ?_⟩⟩
        · intro c h1 h2
          refine mem_union_left _ (mem_filter.2 ⟨(hR x hx c h1 h2).2, ?_⟩)
          unfold Side; rwa [h1]
        · intro c h1 h2
          refine mem_union_right _ (mem_image.2 ⟨rfl_ i k c, mem_filter.2 ⟨?_, ?_⟩, rfl_rfl i k c⟩)
          · have e1 : rfl_ i k c i = x := by
              unfold rfl_; rw [Function.update_self, h1, sub_sub_cancel]
            refine (hR x hx (rfl_ i k c) e1 fun i' hi' => ?_).2
            have hne : i' ≠ i := by
              intro e; rw [e] at hi'; simp [hi] at hi'
            unfold rfl_; rw [Function.update_of_ne hne]; exact h2 i' hi'
          · unfold Side rfl_
            rw [Function.update_self, h1, sub_sub_cancel]; exact hxk
      have hstart : ∃ R, Q R ∧ R.Nonempty := by
        refine ⟨{b' i}, ⟨A, hA, fun v hv c h1 h2 => ?_⟩, Set.singleton_nonempty _⟩
        have h3 := hslice v c h1 h2
        refine ⟨h3, hsl c fun i' hi' => ?_⟩
        rw [h3 i' hi', Set.mem_singleton_iff.1 hv, Function.update_eq_self]
      obtain ⟨R, ⟨B, hB, hR⟩, hfull⟩ := cycle_full Q hQ hstart
      exact ⟨B, b', hB, fun c hc => (hR (c i) (hfull _) c rfl hc).2⟩
  obtain ⟨A, b', hA, hsl⟩ := step d le_rfl
  have : A = univ := eq_univ_of_forall fun c => hsl c fun i hi => absurd i.isLt (by omega)
  rwa [this] at hA

/-! ### The estimate -/

section Est
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Cell m → Set Ω} (H : Chessboard m P E)

noncomputable def fc (E : Cell m → Set Ω) (ε : ℝ) (c : Cell m) : Ω → ℝ :=
  fun ω => (E c).indicator (fun _ => (1 : ℝ)) ω + ε

noncomputable def Iε (P : Measure Ω) (E : Cell m → Set Ω) (ε : ℝ) (A : Finset (Cell m)) : ℝ :=
  ∫ ω, ∏ c ∈ A, fc E ε c ω ∂P

theorem integrable_bdd {F : Ω → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ ω, |F ω| ≤ B) :
    Integrable F P :=
  Integrable.of_bound hF.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB ω)

omit [∀ i, NeZero (m i)] mΩ in
theorem fc_bounds {ε : ℝ} (hε : 0 ≤ ε) (c : Cell m) (ω : Ω) :
    ε ≤ fc E ε c ω ∧ fc E ε c ω ≤ 1 + ε := by
  unfold fc
  classical
  by_cases h : ω ∈ E c
  · rw [Set.indicator_of_mem h]; constructor <;> linarith
  · rw [Set.indicator_of_notMem h]; constructor <;> linarith

omit [∀ i, NeZero (m i)] mΩ in
theorem prod_fc_abs {ε : ℝ} (hε : 0 ≤ ε) (A : Finset (Cell m)) (ω : Ω) :
    |∏ c ∈ A, fc E ε c ω| ≤ (1 + ε) ^ A.card := by
  have h0 : ∀ c ∈ A, 0 ≤ fc E ε c ω := fun c _ => hε.trans (fc_bounds hε c ω).1
  rw [abs_of_nonneg (prod_nonneg h0), ← prod_const]
  exact prod_le_prod₀ h0 fun c _ => (fc_bounds hε c ω).2

omit [∀ i, NeZero (m i)] in
theorem meas_prod_fc (m' : MeasurableSpace Ω) (ε : ℝ) (A : Finset (Cell m))
    (hA : ∀ c ∈ A, MeasurableSet[m'] (E c)) : Measurable[m'] (fun ω => ∏ c ∈ A, fc E ε c ω) := by
  refine Finset.measurable_prod A fun c hc => ?_
  exact (measurable_const.indicator (hA c hc)).add_const ε

include H

theorem Iε_pos {ε : ℝ} (hε : 0 < ε) (A : Finset (Cell m)) : 0 < Iε P E ε A := by
  have hm : Measurable (fun ω => ∏ c ∈ A, fc E ε c ω) :=
    meas_prod_fc mΩ ε A fun c _ => H.meas c
  have hint := integrable_bdd (P := P) hm (prod_fc_abs hε.le A)
  have h : ∫ _ω, ε ^ A.card ∂P ≤ Iε P E ε A := by
    refine integral_mono (integrable_const _) hint fun ω => ?_
    show ε ^ A.card ≤ ∏ c ∈ A, fc E ε c ω
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => hε.le) fun c _ => (fc_bounds hε.le c ω).1
  rw [integral_const, probReal_univ, one_smul] at h
  exact lt_of_lt_of_le (pow_pos hε _) h

/-- Cauchy–Schwarz for the reflection form. -/
theorem cauchy_schwarz (i : Fin d) (k : ZMod (2 * m i)) {F G : Ω → ℝ}
    (hF : Measurable[H.sub i k] F) (hG : Measurable[H.sub i k] G)
    {B C : ℝ} (hB : ∀ ω, |F ω| ≤ B) (hC : ∀ ω, |G ω| ≤ C) :
    (∫ ω, F ω * G (H.Θ i k ω) ∂P) ^ 2 ≤
      (∫ ω, F ω * F (H.Θ i k ω) ∂P) * ∫ ω, G ω * G (H.Θ i k ω) ∂P := by
  have hθ := (H.preserving i k).measurable
  have mF : Measurable F := hF.mono (H.sub_le i k) le_rfl
  have mG : Measurable G := hG.mono (H.sub_le i k) le_rfl
  have ii : ∀ {U V : Ω → ℝ}, Measurable U → Measurable V → ∀ {b c : ℝ}, (∀ ω, |U ω| ≤ b) →
      (∀ ω, |V ω| ≤ c) → Integrable (fun ω => U ω * V (H.Θ i k ω)) P := by
    intro U V hU hV b c hb hc
    refine integrable_bdd (hU.mul (hV.comp hθ)) (B := b * c) fun ω => ?_
    rw [abs_mul]
    exact mul_le_mul (hb ω) (hc _) (abs_nonneg _) ((abs_nonneg _).trans (hb ω))
  have sym : ∫ ω, G ω * F (H.Θ i k ω) ∂P = ∫ ω, F ω * G (H.Θ i k ω) ∂P := by
    have h := (H.preserving i k).integral_comp
      (MeasurableEquiv.measurableEmbedding
        ⟨(H.involutive i k).toPerm _, hθ, hθ⟩) (fun ω => F ω * G (H.Θ i k ω))
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    show G ω * F (H.Θ i k ω) = F (H.Θ i k ω) * G (H.Θ i k (H.Θ i k ω))
    rw [H.involutive i k ω, mul_comm]
  have quad : ∀ t : ℝ, 0 ≤ (∫ ω, G ω * G (H.Θ i k ω) ∂P) * (t * t)
      + (2 * ∫ ω, F ω * G (H.Θ i k ω) ∂P) * t + ∫ ω, F ω * F (H.Θ i k ω) ∂P := by
    intro t
    have h := H.positive i k (fun ω => F ω + t * G ω) (hF.add (hG.const_mul t))
      ⟨B + |t| * C, fun ω => (abs_add_le _ _).trans (add_le_add (hB ω) (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg t)))⟩
    have e : (fun ω => (F ω + t * G ω) * (F (H.Θ i k ω) + t * G (H.Θ i k ω)))
        = fun ω => F ω * F (H.Θ i k ω) + (t * (F ω * G (H.Θ i k ω))
          + (t * (G ω * F (H.Θ i k ω)) + t * t * (G ω * G (H.Θ i k ω)))) := by
      funext ω; ring
    have i1 := ii mF mF hB hB
    have i2 := (ii mF mG hB hC).const_mul t
    have i3 := (ii mG mF hC hB).const_mul t
    have i4 := (ii mG mG hC hC).const_mul (t * t)
    have i34 : Integrable (fun ω => t * (G ω * F (H.Θ i k ω))
        + t * t * (G ω * G (H.Θ i k ω))) P := i3.add i4
    have i234 : Integrable (fun ω => t * (F ω * G (H.Θ i k ω))
        + (t * (G ω * F (H.Θ i k ω)) + t * t * (G ω * G (H.Θ i k ω)))) P := i2.add i34
    rw [e, integral_add i1 i234, integral_add i2 i34, integral_add i3 i4, integral_const_mul,
      integral_const_mul, integral_const_mul, sym] at h
    linarith
  have hd := discrim_le_zero quad
  unfold discrim at hd
  nlinarith

/-- The integral over a doubled half is the reflection form of the half. -/
theorem Iε_half (ε : ℝ) (i : Fin d) (k : ZMod (2 * m i)) (B : Finset (Cell m))
    (hB : ∀ c ∈ B, Side i k c) :
    Iε P E ε (B ∪ B.image (rfl_ i k)) =
        ∫ ω, (∏ c ∈ B, fc E ε c ω) * (∏ c ∈ B, fc E ε c (H.Θ i k ω)) ∂P ∧
      (B ∪ B.image (rfl_ i k)).card = 2 * B.card := by
  have hinj : Set.InjOn (rfl_ (m := m) i k) B := fun a _ b _ e => by
    rw [← rfl_rfl i k a, e, rfl_rfl]
  have hdis : Disjoint B (B.image (rfl_ i k)) := by
    rw [disjoint_left]
    intro c hc hc'
    obtain ⟨c', hc1, rfl⟩ := mem_image.1 hc'
    exact (side_rfl i k c').1 (hB _ hc) (hB _ hc1)
  refine ⟨?_, ?_⟩
  · unfold Iε
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    show ∏ c ∈ B ∪ B.image (rfl_ i k), fc E ε c ω = _
    rw [prod_union hdis, prod_image hinj]
    congr 1
    refine prod_congr rfl fun c _ => ?_
    unfold fc
    rw [← H.preimage i k c]
    rfl
  · rw [card_union_of_disjoint hdis, card_image_of_injOn hinj, two_mul]

theorem Iε_split {ε : ℝ} (hε : 0 < ε) (i : Fin d) (k : ZMod (2 * m i)) (A : Finset (Cell m)) :
    Iε P E ε A ^ 2 ≤ Iε P E ε (half i k (Side i k) A) *
        Iε P E ε (half i k (fun c => ¬ Side i k c) A) ∧
      (half i k (Side i k) A).card + (half i k (fun c => ¬ Side i k c) A).card = 2 * A.card := by
  set B := A.filter (Side i k) with hBd
  set C := (A.filter fun c => ¬ Side i k c).image (rfl_ i k) with hCd
  have hB : ∀ c ∈ B, Side i k c := fun c hc => (mem_filter.1 hc).2
  have hC : ∀ c ∈ C, Side i k c := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
    exact (side_rfl i k c').2 (mem_filter.1 hc').2
  have hinj : Set.InjOn (rfl_ (m := m) i k) (A.filter fun c => ¬ Side i k c) := fun a _ b _ e => by
    rw [← rfl_rfl i k a, e, rfl_rfl]
  have hback : C.image (rfl_ i k) = A.filter fun c => ¬ Side i k c := by
    rw [hCd, image_image]
    have : rfl_ (m := m) i k ∘ rfl_ i k = id := funext (rfl_rfl i k)
    rw [this, image_id]
  have eh : half i k (fun c => ¬ Side i k c) A = C ∪ C.image (rfl_ i k) := by
    rw [hback, union_comm]; rfl
  obtain ⟨hB1, hB2⟩ := Iε_half H ε i k B hB
  obtain ⟨hC1, hC2⟩ := Iε_half H ε i k C hC
  have mB : Measurable[H.sub i k] (fun ω => ∏ c ∈ B, fc E ε c ω) :=
    meas_prod_fc _ ε B fun c hc => H.meas_side i k c (hB c hc)
  have mC : Measurable[H.sub i k] (fun ω => ∏ c ∈ C, fc E ε c ω) :=
    meas_prod_fc _ ε C fun c hc => H.meas_side i k c (hC c hc)
  have cs := cauchy_schwarz H i k mB mC (prod_fc_abs hε.le B) (prod_fc_abs hε.le C)
  have eA : ∫ ω, (∏ c ∈ B, fc E ε c ω) * (∏ c ∈ C, fc E ε c (H.Θ i k ω)) ∂P = Iε P E ε A := by
    unfold Iε
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    show _ = ∏ c ∈ A, fc E ε c ω
    have e2 : ∏ c ∈ C, fc E ε c (H.Θ i k ω) = ∏ c ∈ A.filter (fun c => ¬ Side i k c), fc E ε c ω := by
      rw [hCd, prod_image hinj]
      refine prod_congr rfl fun c _ => ?_
      unfold fc
      rw [← H.preimage i k c]
      show (E c).indicator (fun _ => (1 : ℝ)) (H.Θ i k (H.Θ i k ω)) + ε = _
      rw [H.involutive i k ω]
    show (∏ c ∈ B, fc E ε c ω) * (∏ c ∈ C, fc E ε c (H.Θ i k ω)) = _
    rw [e2, hBd, prod_filter_mul_prod_filter_not]
  rw [eA, ← hB1, ← hC1] at cs
  refine ⟨?_, ?_⟩
  · rw [eh]; exact cs
  · have h1 : (half i k (Side i k) A).card = 2 * B.card := hB2
    have h2 : C.card = (A.filter fun c => ¬ Side i k c).card := card_image_of_injOn hinj
    rw [h1, eh, hC2, h2, ← mul_add, hBd, card_filter_add_card_filter_not]

/-- The chessboard estimate for `1_E + ε`. -/
theorem chessboard_eps {ε : ℝ} (hε : 0 < ε) (c : Cell m) :
    Iε P E ε {c} ^ Fintype.card (Cell m) ≤ Iε P E ε univ := by
  classical
  set N := Fintype.card (Cell m) with hN
  set q := Iε P E ε univ with hq
  have hq0 : 0 < q := Iε_pos H hε _
  set ψ : Finset (Cell m) → ℝ := fun A => Iε P E ε A ^ N / q ^ A.card with hψ
  have hψ0 : ∀ A, 0 < ψ A := fun A => div_pos (pow_pos (Iε_pos H hε A) _) (pow_pos hq0 _)
  obtain ⟨A₀, -, hmax⟩ := exists_max_image (univ : Finset (Finset (Cell m))) ψ univ_nonempty
  have hmax' : ∀ A, ψ A ≤ ψ A₀ := fun A => hmax A (mem_univ _)
  have closed : ∀ A i k, ψ A = ψ A₀ → ψ (half i k (Side i k) A) = ψ A₀ := by
    intro A i k hA
    obtain ⟨h1, h2⟩ := Iε_split H hε i k A
    set A1 := half i k (Side i k) A
    set A2 := half i k (fun c => ¬ Side i k c) A
    have key : ψ A ^ 2 ≤ ψ A1 * ψ A2 := by
      simp only [hψ]
      rw [div_pow, div_mul_div_comm, ← pow_add, ← pow_mul q, mul_comm A.card, ← h2, ← mul_pow]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hq0.le _)
      rw [← pow_mul, mul_comm N, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) h1 N
    rw [hA] at key
    refine le_antisymm (hmax' A1) ?_
    have h3 : ψ A1 * ψ A2 ≤ ψ A1 * ψ A₀ := mul_le_mul_of_nonneg_left (hmax' A2) (hψ0 A1).le
    have h4 : ψ A₀ * ψ A₀ ≤ ψ A1 * ψ A₀ := by rw [← sq]; exact key.trans h3
    exact le_of_mul_le_mul_right h4 (hψ0 A₀)
  have hψuniv : ψ univ = 1 := by
    simp only [hψ]
    rw [← hq, card_univ, ← hN, div_self (pow_pos hq0 _).ne']
  have hψempty : ψ ∅ = 1 := by
    simp only [hψ, Iε, prod_empty, card_empty, pow_zero, div_one, integral_const, probReal_univ,
      one_smul, one_pow]
  have hM : ψ A₀ = 1 := by
    rcases A₀.eq_empty_or_nonempty with h | h
    · rw [h, hψempty]
    · have := torus_full (fun A => ψ A = ψ A₀) closed rfl h
      rw [← this, hψuniv]
  have h := hmax' {c}
  rw [hM] at h
  simp only [hψ, card_singleton, pow_one] at h
  rwa [div_le_one hq0] at h

/-- **Chessboard estimate**, power form. -/
theorem chessboard_pow (c : Cell m) :
    P.real (E c) ^ Fintype.card (Cell m) ≤ P.real (⋂ c, E c) := by
  set N := Fintype.card (Cell m) with hN
  have hind : ∀ A : Finset (Cell m), ∀ ω, ∏ c ∈ A, (E c).indicator (fun _ => (1 : ℝ)) ω
      = (⋂ c ∈ A, E c).indicator (fun _ => (1 : ℝ)) ω := by
    intro A ω
    classical
    by_cases h : ω ∈ ⋂ c ∈ A, E c
    · rw [Set.indicator_of_mem h]
      refine prod_eq_one fun c hc => ?_
      rw [Set.indicator_of_mem (Set.mem_iInter₂.1 h c hc)]
    · rw [Set.indicator_of_notMem h]
      rw [Set.mem_iInter₂] at h
      push Not at h
      obtain ⟨c, hc, hne⟩ := h
      exact prod_eq_zero hc (by rw [Set.indicator_of_notMem hne])
  have hmeas : ∀ A : Finset (Cell m), MeasurableSet (⋂ c ∈ A, E c) :=
    fun A => A.measurableSet_biInter fun c _ => H.meas c
  have expand : ∀ (A : Finset (Cell m)) (ε : ℝ), Iε P E ε A
      = ∑ t ∈ A.powerset, P.real (⋂ c ∈ t, E c) * ε ^ (A \ t).card := by
    intro A ε
    unfold Iε fc
    simp_rw [prod_add, prod_const, hind]
    rw [integral_finsetSum]
    · refine sum_congr rfl fun t _ => ?_
      rw [integral_mul_const, integral_indicator_const _ (hmeas t), smul_eq_mul, mul_one]
    · intro t _
      exact ((integrable_const (1 : ℝ)).indicator (hmeas t)).mul_const _
  have lim : ∀ A : Finset (Cell m),
      Filter.Tendsto (fun ε => Iε P E ε A) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (P.real (⋂ c ∈ A, E c))) := by
    intro A
    have hc : Continuous (fun ε => Iε P E ε A) := by
      simp_rw [expand]; fun_prop
    have h0 : Iε P E 0 A = P.real (⋂ c ∈ A, E c) := by
      unfold Iε fc
      simp_rw [add_zero, hind]
      rw [integral_indicator_const _ (hmeas A), smul_eq_mul, mul_one]
    rw [← h0]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := (lim {c}).pow N
  have h2 := lim univ
  have e1 : (⋂ c' ∈ ({c} : Finset (Cell m)), E c') = E c := by simp
  have e2 : (⋂ c' ∈ (univ : Finset (Cell m)), E c') = ⋂ c, E c := by simp
  rw [e1] at h1
  rw [e2] at h2
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact chessboard_eps H hε c

/-- **Chessboard estimate**: `P(E_c) ≤ P(⋂ E)^{1/#}`. -/
theorem chessboard (c : Cell m) :
    P.real (E c) ≤ P.real (⋂ c, E c) ^ (1 / (Fintype.card (Cell m) : ℝ)) := by
  have h := chessboard_pow H c
  have hN : Fintype.card (Cell m) ≠ 0 := Fintype.card_ne_zero
  have h2 := Real.rpow_le_rpow (pow_nonneg measureReal_nonneg _) h
    (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card (Cell m) : ℝ))
  rwa [one_div, Real.pow_rpow_inv_natCast measureReal_nonneg hN, ← one_div] at h2

end Est

end UVLean.Rp
