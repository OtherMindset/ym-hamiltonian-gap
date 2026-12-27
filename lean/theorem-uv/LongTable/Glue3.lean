/- Reply 17, D4 (part 1): the transition data `δ_c`, the glued function `G_c` and the agreement
   of `G_c`, `G_{c'}` on common sites.  No `sorry`. -/
import LongTable.Glue2

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section
attribute [local instance] Classical.propDecidable

abbrev CS (n : Lat3.Tor) (N : ℕ) := Lat3.CSite N n

def nbP {n : Lat3.Tor} {N : ℕ} (c : CS n N) (i : Fin 3) : CS n N := Function.update c i (c i + 1)
def nbM {n : Lat3.Tor} {N : ℕ} (c : CS n N) (i : Fin 3) : CS n N := Function.update c i (c i - 1)

/-- the transition datum at the face direction `i` -/
def dlt {n : Lat3.Tor} (N : ℕ) (Y : Finset (CS n N)) (pr : CS n N → ℕ)
    (χc : CS n N → Site → ℝ) (c : CS n N) (i : Fin 3) (s : Site) : ℝ :=
  if s ∈ Vf N ∧ ¬ OnS N s then
    (if s i = N then
      (if nbP c i ∈ Y ∧ pr (nbP c i) < pr c then χc (nbP c i) (Function.update s i 0) - χc c s else 0)
     else if s i = 0 then
      (if nbM c i ∈ Y ∧ pr (nbM c i) < pr c then χc (nbM c i) (Function.update s i (N : ℤ)) - χc c s else 0)
     else 0)
  else 0

def dltc {n : Lat3.Tor} (N : ℕ) (Y : Finset (CS n N)) (pr : CS n N → ℕ)
    (χc : CS n N → Site → ℝ) (c : CS n N) (s : Site) : ℝ := ∑ i, dlt N Y pr χc c i s

def Gc {n : Lat3.Tor} (N : ℕ) (Y : Finset (CS n N)) (pr : CS n N → ℕ)
    (χc : CS n N → Site → ℝ) (c : CS n N) (s : Site) : ℝ :=
  χc c s + BB N (dltc N Y pr χc c) s

theorem onS_update {N : ℕ} {s : Site} (h : OnS N s) (i : Fin 3) {v : ℤ} (hv : v = 0 ∨ v = N) :
    OnS N (Function.update s i v) := by
  obtain ⟨hs, ν, h1, h2⟩ := h
  refine ⟨update_mem_vf hs i (by rcases hv with h | h <;> rw [h] <;> omega), ν, ?_, ?_⟩
  · by_cases e : ν + 1 = i
    · rw [e]; simpa using hv
    · rw [Function.update_of_ne e]; exact h1
  · by_cases e : ν + 2 = i
    · rw [e]; simpa using hv
    · rw [Function.update_of_ne e]; exact h2

theorem dltc_onS {n : Lat3.Tor} {N : ℕ} (Y : Finset (CS n N)) (pr : CS n N → ℕ)
    (χc : CS n N → Site → ℝ) (c : CS n N) {s : Site} (h : OnS N s) : dltc N Y pr χc c s = 0 := by
  unfold dltc dlt
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [if_neg]
  intro hh; exact hh.2 h

/-- the value of `δ_c` on a point of a face (`+` side) -/
theorem dltc_face_top {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (Y : Finset (CS n N)) (pr : CS n N → ℕ)
    (χc : CS n N → Site → ℝ) (hS : ∀ c ∈ Y, ∀ s, OnS N s → χc c s = 0) {c : CS n N} (hc : c ∈ Y)
    {y : Site} (hy : y ∈ Vf N) {α : Fin 3} (hα : y α = N) :
    dltc N Y pr χc c y =
      if nbP c α ∈ Y ∧ pr (nbP c α) < pr c then χc (nbP c α) (Function.update y α 0) - χc c y else 0 := by
  by_cases hO : OnS N y
  · rw [dltc_onS Y pr χc c hO]
    split_ifs with hf
    · rw [hS c hc y hO, hS _ hf.1 _ (onS_update hO α (Or.inl rfl))]; ring
    · rfl
  · unfold dltc
    rw [Finset.sum_eq_single α]
    · unfold dlt
      rw [if_pos ⟨hy, hO⟩, if_pos hα]
    · intro i _ hi
      unfold dlt
      rw [if_pos ⟨hy, hO⟩]
      have h1 : y i ≠ N := by
        intro h; exact hO (onS_two hy hi (Or.inr h) (Or.inr hα))
      have h2 : y i ≠ 0 := by
        intro h; exact hO (onS_two hy hi (Or.inl h) (Or.inr hα))
      rw [if_neg h1, if_neg h2]
    · intro h; exact absurd (Finset.mem_univ α) h

theorem dltc_face_bot {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (Y : Finset (CS n N)) (pr : CS n N → ℕ)
    (χc : CS n N → Site → ℝ) (hS : ∀ c ∈ Y, ∀ s, OnS N s → χc c s = 0) {c : CS n N} (hc : c ∈ Y)
    {y : Site} (hy : y ∈ Vf N) {α : Fin 3} (hα : y α = 0) :
    dltc N Y pr χc c y =
      if nbM c α ∈ Y ∧ pr (nbM c α) < pr c then χc (nbM c α) (Function.update y α (N : ℤ)) - χc c y else 0 := by
  have hNα : y α ≠ N := by rw [hα]; exact_mod_cast (by omega : (0 : ℕ) ≠ N) 
  by_cases hO : OnS N y
  · rw [dltc_onS Y pr χc c hO]
    split_ifs with hf
    · rw [hS c hc y hO, hS _ hf.1 _ (onS_update hO α (Or.inr rfl))]; ring
    · rfl
  · unfold dltc
    rw [Finset.sum_eq_single α]
    · unfold dlt
      rw [if_pos ⟨hy, hO⟩, if_neg hNα, if_pos hα]
    · intro i _ hi
      unfold dlt
      rw [if_pos ⟨hy, hO⟩]
      have h1 : y i ≠ N := by
        intro h; exact hO (onS_two hy hi (Or.inr h) (Or.inl hα))
      have h2 : y i ≠ 0 := by
        intro h; exact hO (onS_two hy hi (Or.inl h) (Or.inl hα))
      rw [if_neg h1, if_neg h2]
    · intro h; exact absurd (Finset.mem_univ α) h

theorem nbM_nbP {n : Lat3.Tor} {N : ℕ} (c : CS n N) (i : Fin 3) : nbM (nbP c i) i = c := by
  unfold nbM nbP
  simp

theorem nbP_nbM {n : Lat3.Tor} {N : ℕ} (c : CS n N) (i : Fin 3) : nbP (nbM c i) i = c := by
  unfold nbM nbP
  simp

theorem Gc_onS {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (Y : Finset (CS n N)) (pr : CS n N → ℕ)
    (χc : CS n N → Site → ℝ) (hS : ∀ c ∈ Y, ∀ s, OnS N s → χc c s = 0) {c : CS n N} (hc : c ∈ Y)
    {s : Site} (hO : OnS N s) : Gc N Y pr χc c s = 0 := by
  unfold Gc
  obtain ⟨i, hi⟩ : ∃ i, s i = 0 ∨ s i = N := by
    obtain ⟨_, ν, h1, _⟩ := hO; exact ⟨ν + 1, h1⟩
  rw [BB_bdry hN (fun t ht => dltc_onS Y pr χc c ht) hO.1 hi, dltc_onS Y pr χc c hO, hS c hc s hO]
  ring

theorem agree_plus {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (Y : Finset (CS n N)) (pr : CS n N → ℕ)
    (hpr : Set.InjOn pr (Y : Set (CS n N)))
    (χc : CS n N → Site → ℝ) (hS : ∀ c ∈ Y, ∀ s, OnS N s → χc c s = 0)
    {c c' : CS n N} (hc : c ∈ Y) (hc' : c' ∈ Y) (hne : c ≠ c') {s : Site} (hs : s ∈ Vf N)
    {i : Fin 3} (hci : c' = nbP c i) (hsi : s i = N) :
    Gc N Y pr χc c s = Gc N Y pr χc c' (Function.update s i 0) := by
  have hs' : Function.update s i 0 ∈ Vf N := update_mem_vf hs i ⟨le_refl _, by positivity⟩
  have hs'i : (Function.update s i 0) i = 0 := by simp
  by_cases hO : OnS N s
  · rw [Gc_onS hN Y pr χc hS hc hO, Gc_onS hN Y pr χc hS hc' (onS_update hO i (Or.inl rfl))]
  · have hO' : ¬ OnS N (Function.update s i 0) := by
      intro h
      apply hO
      have e : Function.update s i (N : ℤ) = s := by rw [← hsi]; exact Function.update_eq_self _ _
      have := onS_update h i (v := N) (Or.inr rfl)
      rwa [Function.update_idem, e] at this
    have hNe : ¬ (pr c' < pr c ∧ pr c < pr c') := fun h => lt_asymm h.1 h.2
    have hprne : pr c ≠ pr c' := fun h => hne (hpr hc hc' h)
    unfold Gc
    rw [BB_bdry hN (fun t ht => dltc_onS Y pr χc c ht) hs (Or.inr hsi),
      BB_bdry hN (fun t ht => dltc_onS Y pr χc c' ht) hs' (Or.inl hs'i),
      dltc_face_top hN Y pr χc hS hc hs hsi, dltc_face_bot hN Y pr χc hS hc' hs' hs'i]
    have e1 : nbM c' i = c := by rw [hci]; exact nbM_nbP c i
    have e2 : Function.update (Function.update s i 0) i (N : ℤ) = s := by
      rw [Function.update_idem, ← hsi]; exact Function.update_eq_self _ _
    rw [e1, e2, ← hci]
    rcases lt_or_gt_of_ne hprne with h | h
    · have h2 : ¬ pr c' < pr c := not_lt.mpr h.le
      simp only [hc, hc', true_and, h, h2, if_true, if_false]
      ring
    · have h2 : ¬ pr c < pr c' := not_lt.mpr h.le
      simp only [hc, hc', true_and, h, h2, if_true, if_false]
      ring

theorem eq_nbP {n : Lat3.Tor} {N : ℕ} {c c' : CS n N} {i : Fin 3} (h1 : ∀ j, j ≠ i → c' j = c j)
    (h2 : c' i = c i + 1) : c' = nbP c i := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [nbP, h2]
  · simp [nbP, Function.update_of_ne hj, h1 j hj]

theorem eq_update {s s' : Site} {i : Fin 3} {v : ℤ} (h1 : ∀ j, j ≠ i → s' j = s j)
    (h2 : s' i = v) : s' = Function.update s i v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [h2]
  · simp [Function.update_of_ne hj, h1 j hj]

theorem ne_of_succ {n : Lat3.Tor} {N : ℕ} (hge : ∀ j, 4 ≤ n j / N) {c c' : CS n N} {i : Fin 3}
    (h : c' i = c i + 1) : c ≠ c' := by
  intro hh
  rw [← hh] at h
  have h1 : (1 : ZMod (n i / N)) = 0 := by
    have : c i + 1 = c i + 0 := by rw [← h]; simp
    exact add_left_cancel this
  rw [ZMod.one_eq_zero_iff] at h1
  have := hge i; omega

theorem agree {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Y : Finset (CS n N)) (pr : CS n N → ℕ) (hpr : Set.InjOn pr (Y : Set (CS n N)))
    (χc : CS n N → Site → ℝ) (hS : ∀ c ∈ Y, ∀ s, OnS N s → χc c s = 0)
    {c c' : CS n N} (hc : c ∈ Y) (hc' : c' ∈ Y) {s s' : Site} (hs : s ∈ Vf N) (hs' : s' ∈ Vf N)
    (h : iota N c s = iota N c' s') : Gc N Y pr χc c s = Gc N Y pr χc c' s' := by
  rcases common_sites hN hd hge hs hs' h with ⟨rfl, rfl⟩ | ⟨h1, h2⟩ | ⟨i, hoth, h3 | h3⟩
  · rfl
  · rw [Gc_onS hN Y pr χc hS hc h1, Gc_onS hN Y pr χc hS hc' h2]
  · have hne := ne_of_succ hge h3.1
    have e1 := eq_nbP (fun j hj => (hoth j hj).1) h3.1
    have e2 := eq_update (fun j hj => (hoth j hj).2) h3.2.2
    rw [e2]
    exact agree_plus hN Y pr hpr χc hS hc hc' hne hs e1 h3.2.1
  · have hc'i : c i = c' i + 1 := by rw [h3.1]; ring
    have hne := ne_of_succ hge hc'i
    have e1 := eq_nbP (c := c') (c' := c) (fun j hj => ((hoth j hj).1).symm) hc'i
    have e2 := eq_update (s := s') (s' := s) (fun j hj => ((hoth j hj).2).symm) h3.2.1
    rw [e2]
    exact (agree_plus hN Y pr hpr χc hS hc' hc hne hs' e1 h3.2.2).symm

/-- the glued function on the torus -/
def chi1 {n : Lat3.Tor} (N : ℕ) (Y : Finset (CS n N)) (pr : CS n N → ℕ)
    (χc : CS n N → Site → ℝ) (z : Lat3.Site n) : ℝ :=
  if h : ∃ c ∈ Y, ∃ s ∈ Vf N, iota N c s = z then
    Gc N Y pr χc h.choose (h.choose_spec.2.choose) else 0

theorem chi1_spec {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Y : Finset (CS n N)) (pr : CS n N → ℕ) (hpr : Set.InjOn pr (Y : Set (CS n N)))
    (χc : CS n N → Site → ℝ) (hS : ∀ c ∈ Y, ∀ s, OnS N s → χc c s = 0)
    {c : CS n N} (hc : c ∈ Y) {s : Site} (hs : s ∈ Vf N) :
    chi1 N Y pr χc (iota N c s) = Gc N Y pr χc c s := by
  have hex : ∃ c' ∈ Y, ∃ s' ∈ Vf N, iota N c' s' = iota N c s := ⟨c, hc, s, hs, rfl⟩
  unfold chi1
  rw [dif_pos hex]
  obtain ⟨hs'm, he⟩ := hex.choose_spec.2.choose_spec
  exact (agree hN hd hge Y pr hpr χc hS hex.choose_spec.1 hc hs'm hs he)

end
end Cube
end UVLean
