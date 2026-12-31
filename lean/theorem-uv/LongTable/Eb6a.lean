/- Job Eb6 (part 1): signed polymer weights.  The peeling formula (6b) without `w ≥ 0`,
   the ratio bound (6c), and two comparison lemmas.  No `sorry`. -/
import LongTable.S9e2

open Finset Relation Classical

namespace UVLean
namespace Signed
open Cluster
set_option linter.unusedSectionVars false

section
variable {P : Type*} [Fintype P] {adj : P → P → Prop}

/-- signed polymer weights: no positivity -/
structure SW (adj : P → P → Prop) (w : Finset P → ℝ) (u : ℝ) : Prop where
  w0 : w ∅ = 1
  bound : ∀ A, |w A| ≤ u ^ A.card
  mul : ∀ A B, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ adj a b) → w (A ∪ B) = w A * w B

/-- `Z(S) = Σ_{A ⊆ S} w(A)` -/
noncomputable def Z (w : Finset P → ℝ) (S : Finset P) : ℝ := ∑ A ∈ S.powerset, w A

/-- `r_S(p) = Z(S) / Z(S ∖ p)` -/
noncomputable def rat (w : Finset P → ℝ) (p : P) (S : Finset P) : ℝ := Z w S / Z w (S.erase p)

variable {w w' v v' : Finset P → ℝ} {u d : ℝ}

theorem Z_empty (hw : SW adj w u) : Z w ∅ = 1 := by simp [Z, hw.w0]

/-- the fibre over a component -/
theorem fibre (hw : SW adj w u) {c : P} {T C : Finset P} (hC : Conn adj c C) (hCT : C ⊆ T) :
    ∑ A ∈ T.powerset.filter (fun A => c ∈ A ∧ compOf adj c A = C), w A =
      w C * Z w (T \ Ncl adj C) := by
  unfold Z
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun A => A \ C) (fun B => C ∪ B) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA
    obtain ⟨hAT, hcA, hcomp⟩ := hA
    simp only [mem_powerset]
    intro x hx
    simp only [mem_sdiff, mem_Ncl] at hx ⊢
    obtain ⟨hxA, hxC⟩ := hx
    refine ⟨hAT hxA, ?_⟩
    rintro (h | ⟨y, hy, hyx⟩)
    · exact hxC h
    · apply hxC
      rw [← hcomp]
      exact comp_adj (by rw [hcomp]; exact hy) hxA hyx
  · intro B hB
    simp only [mem_powerset, mem_filter] at hB ⊢
    have hBd : ∀ y ∈ C, ∀ x ∈ B, ¬ adj y x := by
      intro y hy x hx hyx
      exact (mem_Ncl.not.1 (mem_sdiff.1 (hB hx)).2) (Or.inr ⟨y, hy, hyx⟩)
    exact ⟨Finset.union_subset hCT (fun x hx => (mem_sdiff.1 (hB hx)).1),
      mem_union_left _ hC.1, comp_union hC hBd⟩
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA
    obtain ⟨_, _, hcomp⟩ := hA
    have : C ⊆ A := by rw [← hcomp]; exact compOf_sub c A
    exact Finset.union_sdiff_of_subset this
  · intro B hB
    simp only [mem_powerset] at hB
    have hd : Disjoint C B := by
      rw [Finset.disjoint_left]
      intro x hxC hxB
      exact (mem_Ncl.not.1 (mem_sdiff.1 (hB hxB)).2) (Or.inl hxC)
    exact Finset.union_sdiff_cancel_left hd
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA
    obtain ⟨_, _, hcomp⟩ := hA
    have hCA : C ⊆ A := by rw [← hcomp]; exact compOf_sub c A
    have e : A = C ∪ (A \ C) := (Finset.union_sdiff_of_subset hCA).symm
    have hd : Disjoint C (A \ C) := Finset.disjoint_sdiff
    have hn : ∀ a ∈ C, ∀ b ∈ A \ C, ¬ adj a b := by
      intro a ha b hb hab
      have hbA := (mem_sdiff.1 hb).1
      have : b ∈ compOf adj c A := comp_adj (by rw [hcomp]; exact ha) hbA hab
      rw [hcomp] at this
      exact (mem_sdiff.1 hb).2 this
    conv_lhs => rw [e]
    exact hw.mul _ _ hd hn

/-- **6b (peeling)** for signed weights -/
theorem decomp (hw : SW adj w u) {c : P} {S : Finset P} (hc : c ∉ S) :
    Z w (insert c S) = Z w S +
      ∑ C ∈ Finset.univ.filter (fun C : Finset P => Conn adj c C ∧ C ⊆ insert c S),
        w C * Z w (S \ Ncl adj C) := by
  have h1 : Z w (insert c S) = Z w S + ∑ A ∈ S.powerset, w (insert c A) := by
    unfold Z; exact Finset.sum_powerset_insert hc _
  have h2 : ∑ A ∈ S.powerset, w (insert c A) =
      ∑ A ∈ (insert c S).powerset.filter (fun A => c ∈ A), w A := by
    refine Finset.sum_nbij' (fun A => insert c A) (fun A => A.erase c) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      simp only [mem_powerset] at hA
      simp only [mem_filter, mem_powerset]
      exact ⟨Finset.insert_subset_insert _ hA, mem_insert_self _ _⟩
    · intro A hA
      simp only [mem_filter, mem_powerset] at hA
      simp only [mem_powerset]
      intro x hx
      rw [mem_erase] at hx
      rcases mem_insert.1 (hA.1 hx.2) with h | h
      · exact absurd h hx.1
      · exact h
    · intro A hA
      simp only [mem_powerset] at hA
      exact Finset.erase_insert (fun h => hc (hA h))
    · intro A hA
      simp only [mem_filter] at hA
      exact Finset.insert_erase hA.2
    · intro A _; rfl
  have h3 : ∑ A ∈ (insert c S).powerset.filter (fun A => c ∈ A), w A =
      ∑ C ∈ Finset.univ.filter (fun C : Finset P => Conn adj c C ∧ C ⊆ insert c S),
        ∑ A ∈ (insert c S).powerset.filter (fun A => c ∈ A ∧ compOf adj c A = C), w A := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun A => compOf adj c A)
      (t := Finset.univ.filter (fun C : Finset P => Conn adj c C ∧ C ⊆ insert c S))]
    · refine Finset.sum_congr rfl (fun C _ => ?_)
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext A
      simp only [mem_filter, mem_powerset]
      tauto
    · intro A hA
      simp only [mem_filter, mem_powerset] at hA
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨compOf_conn hA.2, (compOf_sub c A).trans hA.1⟩
  rw [h1, h2, h3]
  congr 1
  refine Finset.sum_congr rfl (fun C hC => ?_)
  simp only [mem_filter, mem_univ, true_and] at hC
  rw [fibre hw hC.1 hC.2]
  congr 2
  ext x
  simp only [mem_sdiff, mem_insert, mem_Ncl]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact absurd (Or.inl (h ▸ hC.1.1)) hx
    · exact ⟨h, hx⟩
  · rintro ⟨h, hx⟩; exact ⟨Or.inr h, hx⟩

/-! ### counting -/

variable (hsym : ∀ a b, adj a b → adj b a) (hirr : ∀ a b, adj a b → a ≠ b)
  (hnb : ∀ s, (Nb adj s).card ≤ 4)
include hnb

theorem card_Ncl_le (C : Finset P) : (Ncl adj C).card ≤ 5 * C.card := by
  have h1 : (C.biUnion (Nb adj)).card ≤ C.card * 4 :=
    le_trans card_biUnion_le (by
      simpa using Finset.sum_le_card_nsmul C (fun s => (Nb adj s).card) 4 (fun s _ => hnb s))
  have h2 := card_union_le C (C.biUnion (Nb adj))
  unfold Ncl
  omega

include hsym hirr

/-- the sum over the connected sets through `p`, grouped by size -/
theorem sum_conn_le (p : P) (H : Finset P → ℝ) (g : ℕ → ℝ) (hg : ∀ n, 1 ≤ n → 0 ≤ g n)
    (h : ∀ X, Conn adj p X → |H X| ≤ g X.card) :
    |∑ X ∈ univ.filter (fun X => Conn adj p X), H X|
      ≤ ∑ n ∈ Ico 1 (Fintype.card P + 1), 16 ^ (n - 1) * g n := by
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hmaps : ∀ X ∈ univ.filter (fun X => Conn adj p X), X.card ∈ Ico 1 (Fintype.card P + 1) := by
    intro X hX
    simp only [mem_filter, mem_univ, true_and] at hX
    exact mem_Ico.2 ⟨card_pos.2 ⟨p, hX.1⟩, Nat.lt_succ_of_le (card_le_univ X)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum (fun n hn => ?_)
  have hn1 : 1 ≤ n := (mem_Ico.1 hn).1
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hsub : (univ.filter (fun X => Conn adj p X)).filter (fun X => X.card = j + 1)
      = univ.filter (fun C : Finset P => Conn adj p C ∧ C.card = j + 1) := by
    rw [filter_filter]
  rw [hsub]
  have hc : ((univ.filter (fun C : Finset P => Conn adj p C ∧ C.card = j + 1)).card : ℝ) ≤ 16 ^ j := by
    have := card_conn_le hsym hirr 4 hnb p j
    have e : (4 : ℕ) ^ (2 * j) = 16 ^ j := by rw [pow_mul]; norm_num
    exact_mod_cast e ▸ this
  calc ∑ X ∈ univ.filter (fun C : Finset P => Conn adj p C ∧ C.card = j + 1), |H X|
      ≤ ∑ X ∈ univ.filter (fun C : Finset P => Conn adj p C ∧ C.card = j + 1), g (j + 1) := by
        refine sum_le_sum (fun X hX => ?_)
        simp only [mem_filter, mem_univ, true_and] at hX
        exact hX.2 ▸ h X hX.1
    _ = ((univ.filter (fun C : Finset P => Conn adj p C ∧ C.card = j + 1)).card : ℝ) * g (j + 1) := by
        simp
    _ ≤ 16 ^ j * g (j + 1) := mul_le_mul_of_nonneg_right hc (hg _ hn1)
    _ = 16 ^ (j + 1 - 1) * g (j + 1) := by simp

end

/-! ### two series -/

theorem sum_geom_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y < 1) (N : ℕ) :
    ∑ n ∈ Ico 1 N, y ^ n ≤ y / (1 - y) := by
  have := geom_sum_Ico_le_of_lt_one (m := 1) (n := N) hy0 hy
  simpa using this

theorem sum_ngeom_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y < 1) (s : Finset ℕ) :
    ∑ n ∈ s, (n : ℝ) * y ^ n ≤ y / (1 - y) ^ 2 := by
  have h : ‖y‖ < 1 := by rwa [Real.norm_of_nonneg hy0]
  exact sum_le_hasSum s (fun n _ => by positivity) (hasSum_coe_mul_geometric_of_norm_lt_one h)

/-! ### products of ratios -/

section
variable {P : Type*} [Fintype P] {w w' : Finset P → ℝ} {e : ℝ}

/-- all `Z` on subsets of `T` are positive and all ratios lie in `[1/2, 3/2]` -/
def Good (w : Finset P → ℝ) (T : Finset P) : Prop :=
  ∀ S ⊆ T, 0 < Z w S ∧ ∀ q, 1 / 2 ≤ rat w q S ∧ rat w q S ≤ 3 / 2

theorem Good.mono {S T : Finset P} (h : Good w T) (hS : S ⊆ T) : Good w S :=
  fun A hA => h A (hA.trans hS)

theorem Good.inv_bounds {T : Finset P} (h : Good w T) (D : Finset P) (q : P) :
    0 ≤ (rat w q (T \ D))⁻¹ ∧ (rat w q (T \ D))⁻¹ ≤ 2 := by
  have := (h (T \ D) sdiff_subset).2 q
  have hpos : (0 : ℝ) < rat w q (T \ D) := lt_of_lt_of_le (by norm_num) this.1
  refine ⟨(inv_pos.2 hpos).le, ?_⟩
  have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) this.1
  norm_num at this ⊢
  exact this

theorem Good.step {T : Finset P} (h : Good w T) (D : Finset P) (q : P) :
    Z w (T \ insert q D) / Z w T = Z w (T \ D) / Z w T * (rat w q (T \ D))⁻¹ := by
  have h1 := (h (T \ D) sdiff_subset).1
  unfold rat
  rw [sdiff_insert, inv_div]
  field_simp

theorem Good.ratio_le {T : Finset P} (h : Good w T) (D : Finset P) :
    |Z w (T \ D) / Z w T| ≤ 2 ^ D.card := by
  induction D using Finset.induction_on with
  | empty =>
    have := (h T Subset.rfl).1
    simp [this.ne']
  | @insert q D hq ih =>
    rw [h.step, abs_mul, card_insert_of_notMem hq, pow_succ]
    have hb := h.inv_bounds D q
    rw [abs_of_nonneg hb.1]
    exact mul_le_mul ih hb.2 hb.1 (by positivity)

theorem Good.ratio_sub {T T' : Finset P} (h : Good w T) (h' : Good w' T') (he : 0 ≤ e)
    (D₀ : Finset P)
    (hd : ∀ E ⊆ D₀, ∀ q ∈ D₀, |rat w q (T \ E) - rat w' q (T' \ E)| ≤ e) :
    ∀ D ⊆ D₀, |Z w (T \ D) / Z w T - Z w' (T' \ D) / Z w' T'| ≤ 2 * D.card * 2 ^ D.card * e := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _
    have h1 := (h T Subset.rfl).1
    have h2 := (h' T' Subset.rfl).1
    simp [h1.ne', h2.ne']
  | @insert q D hq ih =>
    intro hsub
    have hD : D ⊆ D₀ := (subset_insert _ _).trans hsub
    have hq0 : q ∈ D₀ := hsub (mem_insert_self _ _)
    rw [h.step, h'.step]
    set a := Z w (T \ D) / Z w T
    set a' := Z w' (T' \ D) / Z w' T'
    set b := (rat w q (T \ D))⁻¹ with hb
    set b' := (rat w' q (T' \ D))⁻¹ with hb'
    have hbb := h.inv_bounds D q
    have haa : |a'| ≤ 2 ^ D.card := h'.ratio_le D
    have hbsub : |b - b'| ≤ 4 * e := by
      have r1 := ((h (T \ D) sdiff_subset).2 q).1
      have r2 := ((h' (T' \ D) sdiff_subset).2 q).1
      have p1 : (0 : ℝ) < rat w q (T \ D) := lt_of_lt_of_le (by norm_num) r1
      have p2 : (0 : ℝ) < rat w' q (T' \ D) := lt_of_lt_of_le (by norm_num) r2
      have e1 : b - b' = b * b' * (rat w' q (T' \ D) - rat w q (T \ D)) := by
        rw [hb, hb']; field_simp
      have hbb' := h'.inv_bounds D q
      rw [e1, abs_mul, abs_mul, abs_of_nonneg hbb.1, abs_of_nonneg hbb'.1, abs_sub_comm]
      exact mul_le_mul (mul_le_mul hbb.2 hbb'.2 hbb'.1 (by norm_num) |>.trans (by norm_num))
        (hd D hD q hq0) (abs_nonneg _) (by norm_num)
    have key : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
    rw [key, card_insert_of_notMem hq]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hbb.1]
    have i1 : |a - a'| * b ≤ (2 * D.card * 2 ^ D.card * e) * 2 :=
      mul_le_mul (ih hD) hbb.2 hbb.1 (by positivity)
    have i2 : |a'| * |b - b'| ≤ 2 ^ D.card * (4 * e) :=
      mul_le_mul haa hbsub (abs_nonneg _) (by positivity)
    refine le_trans (add_le_add i1 i2) (le_of_eq ?_)
    push_cast
    ring

end

/-! ### 6c -/

section
variable {P : Type*} [Fintype P] {adj : P → P → Prop} {w : Finset P → ℝ} {u : ℝ}
variable (hsym : ∀ a b, adj a b → adj b a) (hirr : ∀ a b, adj a b → a ≠ b)
  (hnb : ∀ s, (Nb adj s).card ≤ 4)

/-- the peeling formula divided by `Z(S ∖ p)`, as a sum over all connected sets through `p` -/
theorem rat_eq (hw : SW adj w u) {p : P} {S : Finset P} (hp : p ∈ S) (h0 : Z w (S.erase p) ≠ 0) :
    rat w p S = 1 + ∑ X ∈ univ.filter (fun X => Conn adj p X),
      (if X ⊆ S then w X * (Z w (S.erase p \ Ncl adj X) / Z w (S.erase p)) else 0) := by
  have h := decomp hw (notMem_erase p S)
  rw [insert_erase hp] at h
  unfold rat
  rw [h, add_div, div_self h0, sum_div, ← sum_filter, filter_filter]
  congr 1
  exact sum_congr rfl (fun X _ => mul_div_assoc _ _ _)

include hsym hirr hnb

/-- **6c**: all `Z_S > 0` and all ratios lie in `[1/2, 3/2]` -/
theorem good (hw : SW adj w u) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2 ^ 14) (T : Finset P) : Good w T := by
  suffices H : ∀ S : Finset P, 0 < Z w S ∧ ∀ q, 1 / 2 ≤ rat w q S ∧ rat w q S ≤ 3 / 2 from
    fun S _ => H S
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hmem : ∀ p ∈ S, 1 / 2 ≤ rat w p S ∧ rat w p S ≤ 3 / 2 := by
      intro p hp
      have hG : Good w (S.erase p) := fun A hA => ih A (lt_of_le_of_lt hA (erase_ssubset hp))
      have h0 := (hG _ Subset.rfl).1
      rw [rat_eq hw hp h0.ne']
      have hy : (0 : ℝ) ≤ 512 * u := by positivity
      have hy' : 512 * u ≤ 1 / 32 := by linarith
      have := sum_conn_le hsym hirr hnb p
        (fun X => if X ⊆ S then w X * (Z w (S.erase p \ Ncl adj X) / Z w (S.erase p)) else 0)
        (fun n => (32 * u) ^ n) (fun n _ => by positivity) (by
          intro X _
          split_ifs
          · rw [abs_mul]
            have h1 := hG.ratio_le (Ncl adj X)
            have h2 : (2 : ℝ) ^ (Ncl adj X).card ≤ 32 ^ X.card := by
              calc (2 : ℝ) ^ (Ncl adj X).card ≤ 2 ^ (5 * X.card) :=
                    pow_le_pow_right₀ (by norm_num) (card_Ncl_le hnb X)
                _ = 32 ^ X.card := by rw [pow_mul]; norm_num
            calc |w X| * |Z w (S.erase p \ Ncl adj X) / Z w (S.erase p)| ≤ u ^ X.card * 32 ^ X.card :=
                  mul_le_mul (hw.bound X) (h1.trans h2) (abs_nonneg _) (by positivity)
              _ = (32 * u) ^ X.card := by rw [mul_pow]; ring
          · rw [abs_zero]; positivity)
      have hs : ∑ n ∈ Ico 1 (Fintype.card P + 1), (16 : ℝ) ^ (n - 1) * (32 * u) ^ n ≤ 1 / 2 := by
        have e : ∀ n ∈ Ico 1 (Fintype.card P + 1),
            (16 : ℝ) ^ (n - 1) * (32 * u) ^ n = (1 / 16) * (512 * u) ^ n := by
          intro n hn
          obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := (mem_Ico.1 hn).1; omega⟩
          rw [Nat.add_sub_cancel, show 512 * u = 16 * (32 * u) by ring, mul_pow 16, pow_succ (16 : ℝ)]
          ring
        rw [sum_congr rfl e, ← mul_sum]
        have h1 := sum_geom_le hy (by linarith : 512 * u < 1) (Fintype.card P + 1)
        have h2 : 512 * u / (1 - 512 * u) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        linarith [h1.trans h2]
      have := abs_le.1 (this.trans hs)
      constructor <;> linarith [this.1, this.2]
    have hpos : 0 < Z w S := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rw [Z_empty hw]; norm_num
      · have h0 := (ih _ (erase_ssubset hp)).1
        have h1 := (hmem p hp).1
        unfold rat at h1
        rw [le_div_iff₀ h0] at h1
        linarith
    refine ⟨hpos, fun q => ?_⟩
    by_cases hq : q ∈ S
    · exact hmem q hq
    · have : rat w q S = 1 := by
        unfold rat; rw [erase_eq_of_notMem hq, div_self hpos.ne']
      rw [this]; norm_num

end

end Signed
end UVLean
