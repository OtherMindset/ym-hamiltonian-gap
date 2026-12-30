/- Reply 22, job E (part 2): the expansion `Ẑ(S ∪ c) = Ẑ(S) + Σ_𝒞 w(𝒞) Ẑ(S ∖ N[𝒞])`.  No `sorry`. -/
import LongTable.S9e1

open Finset Relation Classical

namespace UVLean
namespace Cluster
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {Λ : Type*} [Fintype Λ] {adj : Λ → Λ → Prop}

/-- the connected component of `c` in `A` -/
noncomputable def compOf (adj : Λ → Λ → Prop) (c : Λ) (A : Finset Λ) : Finset Λ :=
  A.filter (fun x => ReflTransGen (RS adj A) c x)

/-- `C` together with its neighbours -/
noncomputable def Ncl (adj : Λ → Λ → Prop) (C : Finset Λ) : Finset Λ := C ∪ C.biUnion (Nb adj)

theorem mem_Ncl {C : Finset Λ} {x : Λ} : x ∈ Ncl adj C ↔ x ∈ C ∨ ∃ y ∈ C, adj y x := by
  simp [Ncl, Nb]

theorem compOf_sub (c : Λ) (A : Finset Λ) : compOf adj c A ⊆ A := Finset.filter_subset _ _

theorem compOf_conn {c : Λ} {A : Finset Λ} (hc : c ∈ A) : Conn adj c (compOf adj c A) := by
  have key : ∀ x, ReflTransGen (RS adj A) c x →
      x ∈ compOf adj c A ∧ ReflTransGen (RS adj (compOf adj c A)) c x := by
    intro x hx
    induction hx with
    | refl => exact ⟨by simp only [compOf, mem_filter]; exact ⟨hc, ReflTransGen.refl⟩, ReflTransGen.refl⟩
    | @tail b d hb hbd ih =>
      obtain ⟨hbA, hdA, hadj⟩ := hbd
      have hd : d ∈ compOf adj c A := by
        simp only [compOf, mem_filter]; exact ⟨hdA, hb.tail ⟨hbA, hdA, hadj⟩⟩
      exact ⟨hd, ih.2.tail ⟨ih.1, hd, hadj⟩⟩
  refine ⟨by simp only [compOf, mem_filter]; exact ⟨hc, ReflTransGen.refl⟩, fun x hx => ?_⟩
  simp only [compOf, mem_filter] at hx
  exact (key x hx.2).2

theorem comp_adj {c y x : Λ} {A : Finset Λ} (hy : y ∈ compOf adj c A) (hx : x ∈ A) (h : adj y x) :
    x ∈ compOf adj c A := by
  simp only [compOf, mem_filter] at hy ⊢
  exact ⟨hx, hy.2.tail ⟨hy.1, hx, h⟩⟩

theorem comp_union {c : Λ} {C B : Finset Λ} (hC : Conn adj c C) (hB : ∀ y ∈ C, ∀ x ∈ B, ¬ adj y x) :
    compOf adj c (C ∪ B) = C := by
  ext x
  constructor
  · intro hx
    simp only [compOf, mem_filter] at hx
    obtain ⟨hxA, hr⟩ := hx
    have key : ∀ z, ReflTransGen (RS adj (C ∪ B)) c z → z ∈ C := by
      intro z hz
      induction hz with
      | refl => exact hC.1
      | @tail b d hb hbd ih =>
        obtain ⟨hbA, hdA, hadj⟩ := hbd
        rcases mem_union.1 hdA with h | h
        · exact h
        · exact absurd hadj (hB b ih d h)
    exact key x hr
  · intro hx
    simp only [compOf, mem_filter]
    exact ⟨mem_union_left _ hx, reach_mono_set (Finset.subset_union_left) (hC.2 x hx)⟩

/-- the polymer weights -/
structure PolyW (adj : Λ → Λ → Prop) (w : Finset Λ → ℝ) (θ : ℝ) : Prop where
  w0 : w ∅ = 1
  nonneg : ∀ A, 0 ≤ w A
  bound : ∀ A, w A ≤ θ ^ A.card
  mul : ∀ A B, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ adj a b) → w (A ∪ B) = w A * w B

/-- `Ẑ(S) = Σ_{A ⊆ S} w(A)` -/
noncomputable def Zh (w : Finset Λ → ℝ) (S : Finset Λ) : ℝ := ∑ A ∈ S.powerset, w A

variable {w : Finset Λ → ℝ} {θ : ℝ}

theorem Zh_ge_one (hP : PolyW adj w θ) (S : Finset Λ) : 1 ≤ Zh w S := by
  unfold Zh
  have : w ∅ ≤ ∑ A ∈ S.powerset, w A :=
    Finset.single_le_sum (f := w) (fun A _ => hP.nonneg A) (by simp)
  linarith [hP.w0]

theorem Zh_mono (hP : PolyW adj w θ) {S S' : Finset Λ} (h : S ⊆ S') : Zh w S ≤ Zh w S' := by
  unfold Zh
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.2 h) (fun A _ _ => hP.nonneg A)

/-- the fibre over a component -/
theorem fibre (hP : PolyW adj w θ) {c : Λ} {T C : Finset Λ} (hC : Conn adj c C) (hCT : C ⊆ T) :
    ∑ A ∈ T.powerset.filter (fun A => c ∈ A ∧ compOf adj c A = C), w A =
      w C * Zh w (T \ Ncl adj C) := by
  unfold Zh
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
    simp only [mem_powerset, mem_sdiff, mem_filter] at hB ⊢
    have hBd : ∀ y ∈ C, ∀ x ∈ B, ¬ adj y x := by
      intro y hy x hx hyx
      exact (mem_Ncl.not.1 (mem_sdiff.1 (hB hx)).2) (Or.inr ⟨y, hy, hyx⟩)
    refine ⟨Finset.union_subset hCT (fun x hx => (mem_sdiff.1 (hB hx)).1), Or.inl hC.1 |> mem_union.2, comp_union hC hBd⟩
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA
    obtain ⟨hAT, hcA, hcomp⟩ := hA
    have : C ⊆ A := by rw [← hcomp]; exact compOf_sub c A
    exact Finset.union_sdiff_of_subset this
  · intro B hB
    simp only [mem_powerset, mem_sdiff] at hB
    have hd : Disjoint C B := by
      rw [Finset.disjoint_left]
      intro x hxC hxB
      exact (mem_Ncl.not.1 (mem_sdiff.1 (hB hxB)).2) (Or.inl hxC)
    exact Finset.union_sdiff_cancel_left hd
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA
    obtain ⟨hAT, hcA, hcomp⟩ := hA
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
    exact hP.mul _ _ hd hn

/-- **the expansion** -/
theorem decomp (hP : PolyW adj w θ) {c : Λ} {S : Finset Λ} (hc : c ∉ S) :
    Zh w (insert c S) = Zh w S +
      ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C ⊆ insert c S),
        w C * Zh w (S \ Ncl adj C) := by
  have h1 : Zh w (insert c S) = Zh w S + ∑ A ∈ S.powerset, w (insert c A) := by
    unfold Zh; exact Finset.sum_powerset_insert hc _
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
      have := hA.1 hx.2
      rcases mem_insert.1 this with h | h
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
      ∑ C ∈ Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C ⊆ insert c S),
        ∑ A ∈ (insert c S).powerset.filter (fun A => c ∈ A ∧ compOf adj c A = C), w A := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun A => compOf adj c A)
      (t := Finset.univ.filter (fun C : Finset Λ => Conn adj c C ∧ C ⊆ insert c S))]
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
  rw [fibre hP hC.1 hC.2]
  congr 2
  ext x
  simp only [mem_sdiff, mem_insert, mem_Ncl]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact absurd (Or.inl (hC.1.1 |> fun hc' => by rw [h]; exact hc')) hx
    · exact ⟨h, hx⟩
  · rintro ⟨h, hx⟩; exact ⟨Or.inr h, hx⟩

end

end Cluster
end UVLean
