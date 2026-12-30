/- Reply 22, job E (part 1): connected sets in a graph, closed walks, balls, and the count of
   connected sets.  No `sorry`. -/
import Mathlib

open Finset Relation Classical

namespace UVLean
namespace Cluster
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {Λ : Type*} [Fintype Λ]

/-- the edges of `adj` inside a set -/
def RS (adj : Λ → Λ → Prop) (A : Finset Λ) (a b : Λ) : Prop := a ∈ A ∧ b ∈ A ∧ adj a b

/-- `C` is connected, through edges inside `C`, and contains `s` -/
def Conn (adj : Λ → Λ → Prop) (s : Λ) (C : Finset Λ) : Prop :=
  s ∈ C ∧ ∀ x ∈ C, ReflTransGen (RS adj C) s x

/-- points at graph distance `≤ k` from `c` -/
def Reach (adj : Λ → Λ → Prop) : ℕ → Λ → Λ → Prop
  | 0, c, x => x = c
  | k + 1, c, x => Reach adj k c x ∨ ∃ y, Reach adj k c y ∧ adj y x

theorem Reach_mono (adj : Λ → Λ → Prop) {k k' : ℕ} (h : k ≤ k') {c x : Λ} (hx : Reach adj k c x) :
    Reach adj k' c x := by
  induction h with
  | refl => exact hx
  | step _ ih => exact Or.inl ih

theorem Reach_trans (adj : Λ → Λ → Prop) {i : ℕ} {c d : Λ} (h : Reach adj i c d) (k : ℕ) {x : Λ}
    (hx : Reach adj k d x) : Reach adj (i + k) c x := by
  induction k generalizing x with
  | zero =>
    simp only [Reach] at hx; subst hx; simpa using h
  | succ k ih =>
    rcases hx with hx | ⟨y, hy, hyx⟩
    · exact Reach_mono adj (by omega) (ih hx)
    · exact Or.inr ⟨y, ih hy, hyx⟩

theorem Reach_step (adj : Λ → Λ → Prop) {s u : Λ} (h : adj s u) (k : ℕ) {x : Λ}
    (hx : Reach adj k u x) : Reach adj (k + 1) s x := by
  have h1 : Reach adj 1 s u := Or.inr ⟨s, rfl, h⟩
  have := Reach_trans adj h1 k hx
  rwa [add_comm] at this

/-- walks, with their vertex set -/
inductive Wk (adj : Λ → Λ → Prop) : ℕ → Λ → Λ → Finset Λ → Prop
  | nil (s : Λ) : Wk adj 0 s s {s}
  | cons {m : ℕ} {s u e : Λ} {X : Finset Λ} : adj s u → Wk adj m u e X →
      Wk adj (m + 1) s e (insert s X)

theorem Wk.start_mem {adj : Λ → Λ → Prop} {m : ℕ} {s e : Λ} {X : Finset Λ} (h : Wk adj m s e X) :
    s ∈ X := by
  cases h <;> simp

theorem Wk.append {adj : Λ → Λ → Prop} {m n : ℕ} {s e f : Λ} {X Y : Finset Λ}
    (h : Wk adj m s e X) (h' : Wk adj n e f Y) : Wk adj (m + n) s f (X ∪ Y) := by
  induction h with
  | nil s =>
    have := h'.start_mem
    simpa [Finset.singleton_union, Finset.insert_eq_of_mem this] using h'
  | cons hadj hw ih =>
    have := Wk.cons hadj (ih h')
    simpa [Nat.add_right_comm, Finset.insert_union] using this

/-- the neighbours -/
noncomputable def Nb (adj : Λ → Λ → Prop) (s : Λ) : Finset Λ := Finset.univ.filter (fun u => adj s u)

/-- all vertex sets of walks with `m` steps from `s` -/
noncomputable def V (adj : Λ → Λ → Prop) : ℕ → Λ → Finset (Finset Λ)
  | 0, s => {{s}}
  | m + 1, s => (Nb adj s).biUnion (fun u => (V adj m u).image (fun X => insert s X))

theorem card_V (adj : Λ → Λ → Prop) (Δ : ℕ) (hΔ : ∀ s, (Nb adj s).card ≤ Δ) (m : ℕ) :
    ∀ s, (V adj m s).card ≤ Δ ^ m := by
  induction m with
  | zero => intro s; simp [V]
  | succ m ih =>
    intro s
    calc (V adj (m + 1) s).card ≤ ∑ u ∈ Nb adj s, ((V adj m u).image (fun X => insert s X)).card := by
          simp only [V]; exact Finset.card_biUnion_le
      _ ≤ ∑ u ∈ Nb adj s, Δ ^ m :=
          sum_le_sum (fun u _ => (card_image_le).trans (ih u))
      _ = (Nb adj s).card * Δ ^ m := by simp
      _ ≤ Δ * Δ ^ m := Nat.mul_le_mul_right _ (hΔ s)
      _ = Δ ^ (m + 1) := by ring

theorem Wk_mem_V (adj : Λ → Λ → Prop) {m : ℕ} {s e : Λ} {X : Finset Λ} (h : Wk adj m s e X) :
    X ∈ V adj m s := by
  induction h with
  | nil s => simp [V]
  | @cons m s u e X hadj hw ih =>
    unfold V
    rw [mem_biUnion]
    exact ⟨u, by simp [Nb, hadj], mem_image.2 ⟨X, ih, rfl⟩⟩


variable {adj : Λ → Λ → Prop}

theorem reach_mono_set {A B : Finset Λ} (h : A ⊆ B) {a b : Λ}
    (hr : ReflTransGen (RS adj A) a b) : ReflTransGen (RS adj B) a b := by
  induction hr with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨h hbc.1, h hbc.2.1, hbc.2.2⟩

/-- **split**: a connected set of at least two points breaks at a neighbour `u` of `s` into a
connected piece through `s` and a connected piece through `u`. -/
theorem split (hsym : ∀ a b, adj a b → adj b a) (hirr : ∀ a b, adj a b → a ≠ b)
    {s : Λ} {C : Finset Λ} (hC : Conn adj s C) (h2 : 2 ≤ C.card) :
    ∃ u C₁ C₂, adj s u ∧ Conn adj u C₁ ∧ Conn adj s C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = C := by
  -- a neighbour of `s` in `C`
  obtain ⟨x, hxC, hxs⟩ : ∃ x ∈ C, x ≠ s := by
    by_contra hcon
    push Not at hcon
    have : C ⊆ {s} := fun x hx => by simp [hcon x hx]
    have := Finset.card_le_card this
    simp at this; omega
  obtain ⟨u, hsu, huC⟩ : ∃ u, adj s u ∧ u ∈ C := by
    rcases (hC.2 x hxC).cases_head with h | ⟨b, hb, _⟩
    · exact absurd h.symm hxs
    · exact ⟨b, hb.2.2, hb.2.1⟩
  have hus : u ≠ s := (hirr s u hsu).symm
  set C₁ : Finset Λ := C.filter (fun x => x ≠ s ∧ ReflTransGen (RS adj (C.erase s)) u x) with hC₁
  set C₂ : Finset Λ := C \ C₁ with hC₂
  have hu1 : u ∈ C₁ := by
    simp only [hC₁, mem_filter]; exact ⟨huC, hus, ReflTransGen.refl⟩
  have hs2 : s ∈ C₂ := by
    simp only [hC₂, mem_sdiff, hC₁, mem_filter]; exact ⟨hC.1, fun h => h.2.1 rfl⟩
  have hdisj : Disjoint C₁ C₂ := by
    rw [hC₂]; exact Finset.disjoint_sdiff
  have hunion : C₁ ∪ C₂ = C := by
    rw [hC₂]; exact Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  -- C₁ connected
  have key1 : ∀ x, ReflTransGen (RS adj (C.erase s)) u x → x ∈ C₁ ∧ ReflTransGen (RS adj C₁) u x := by
    intro x hx
    induction hx with
    | refl => exact ⟨hu1, ReflTransGen.refl⟩
    | @tail b c hb hbc ih =>
      obtain ⟨hbC, hcC, hadj⟩ := hbc
      have hc1 : c ∈ C₁ := by
        simp only [hC₁, mem_filter]
        exact ⟨(Finset.mem_erase.1 hcC).2, (Finset.mem_erase.1 hcC).1, hb.tail ⟨hbC, hcC, hadj⟩⟩
      exact ⟨hc1, ih.2.tail ⟨ih.1, hc1, hadj⟩⟩
  have hconn1 : Conn adj u C₁ := ⟨hu1, fun x hx => by
    simp only [hC₁, mem_filter] at hx
    exact (key1 x hx.2.2).2⟩
  -- C₂ connected
  have key2 : ∀ x, ReflTransGen (RS adj C) s x → x ∈ C₂ → ReflTransGen (RS adj C₂) s x := by
    intro x hx
    induction hx with
    | refl => intro _; exact ReflTransGen.refl
    | @tail b c hb hbc ih =>
      intro hc2
      obtain ⟨hbC, hcC, hadj⟩ := hbc
      by_cases hb2 : b ∈ C₂
      · exact (ih hb2).tail ⟨hb2, hc2, hadj⟩
      · have hb1 : b ∈ C₁ := by
          by_contra hn
          exact hb2 (by simp [hC₂, hbC, hn])
        by_cases hcs : c = s
        · subst hcs; exact ReflTransGen.refl
        · exfalso
          have hb1' := hb1
          simp only [hC₁, mem_filter] at hb1'
          have hcerase : c ∈ C.erase s := Finset.mem_erase.2 ⟨hcs, hcC⟩
          have hberase : b ∈ C.erase s := Finset.mem_erase.2 ⟨hb1'.2.1, hbC⟩
          have : c ∈ C₁ := by
            simp only [hC₁, mem_filter]
            exact ⟨hcC, hcs, hb1'.2.2.tail ⟨hberase, hcerase, hadj⟩⟩
          exact (Finset.disjoint_left.1 hdisj this) hc2
  have hconn2 : Conn adj s C₂ := ⟨hs2, fun x hx => key2 x ((hC.2 x (by
    rw [← hunion]; exact Finset.mem_union_right _ hx))) hx⟩
  exact ⟨u, C₁, C₂, hsu, hconn1, hconn2, hdisj, hunion⟩

/-- a connected set of `i+1` points has a closed walk of `2i` steps covering it, and lies in the
ball of radius `i` -/
theorem conn_walk (hsym : ∀ a b, adj a b → adj b a) (hirr : ∀ a b, adj a b → a ≠ b) :
    ∀ i : ℕ, ∀ (s : Λ) (C : Finset Λ), Conn adj s C → C.card = i + 1 →
      Wk adj (2 * i) s s C ∧ ∀ x ∈ C, Reach adj i s x := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro s C hC hcard
    by_cases hi : i = 0
    · subst hi
      have : C = {s} := by
        have h1 : ({s} : Finset Λ) ⊆ C := by simp [hC.1]
        exact (Finset.eq_of_subset_of_card_le h1 (by simp [hcard])).symm
      subst this
      exact ⟨by simpa using Wk.nil s, fun x hx => by simpa [Reach] using hx⟩
    · obtain ⟨u, C₁, C₂, hsu, h1, h2, hd, hu⟩ := split hsym hirr hC (by omega)
      have hc12 : C₁.card + C₂.card = i + 1 := by
        rw [← hcard, ← hu]; exact (Finset.card_union_of_disjoint hd).symm
      have hp1 : 0 < C₁.card := Finset.card_pos.2 ⟨u, h1.1⟩
      have hp2 : 0 < C₂.card := Finset.card_pos.2 ⟨s, h2.1⟩
      obtain ⟨i₁, hi₁⟩ : ∃ i₁, C₁.card = i₁ + 1 := ⟨C₁.card - 1, by omega⟩
      obtain ⟨i₂, hi₂⟩ : ∃ i₂, C₂.card = i₂ + 1 := ⟨C₂.card - 1, by omega⟩
      obtain ⟨w1, r1⟩ := ih i₁ (by omega) u C₁ h1 hi₁
      obtain ⟨w2, r2⟩ := ih i₂ (by omega) s C₂ h2 hi₂
      refine ⟨?_, fun x hx => ?_⟩
      · have wb : Wk adj 1 u s {u, s} := Wk.cons (hsym _ _ hsu) (Wk.nil s)
        have wc := w1.append wb
        have wd := Wk.cons hsu wc
        have we := wd.append w2
        have e1 : (2 * i₁ + 1 + 1) + 2 * i₂ = 2 * i := by omega
        have e2 : insert s (C₁ ∪ {u, s}) ∪ C₂ = C := by
          rw [← hu]
          ext y
          simp only [mem_union, mem_insert, mem_singleton]
          constructor
          · rintro ((rfl | h | rfl | rfl) | h)
            · exact Or.inr h2.1
            · exact Or.inl h
            · exact Or.inl h1.1
            · exact Or.inr h2.1
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inr h
        rw [e2, e1] at we
        exact we
      · rw [← hu] at hx
        rcases mem_union.1 hx with hx | hx
        · have := Reach_step adj hsu i₁ (r1 x hx)
          exact Reach_mono adj (by omega) this
        · exact Reach_mono adj (by omega) (r2 x hx)

theorem card_conn_le (hsym : ∀ a b, adj a b → adj b a) (hirr : ∀ a b, adj a b → a ≠ b) (Δ : ℕ)
    (hΔ : ∀ s, (Nb adj s).card ≤ Δ) (s : Λ) (i : ℕ) :
    (Finset.univ.filter (fun C : Finset Λ => Conn adj s C ∧ C.card = i + 1)).card ≤ Δ ^ (2 * i) := by
  refine le_trans (Finset.card_le_card ?_) (card_V adj Δ hΔ (2 * i) s)
  intro C hC
  simp only [mem_filter, mem_univ, true_and] at hC
  exact Wk_mem_V adj (conn_walk hsym hirr i s C hC.1 hC.2).1

end

end Cluster
end UVLean
