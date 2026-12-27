/- Reply 18, job 1 (part 2): equivalence with `linkInClosedCell`/`plaqInClosedCell`, multiplicities.  No `sorry`. -/
import LongTable.Torus1

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section
attribute [local instance] Classical.propDecidable

theorem iota_cast {n : Lat3.Tor} (N : ℕ) (c : Lat3.CSite N n) (k : Fin 3 → ℕ) :
    iota N c (fun i => (k i : ℤ)) = fun i => ((N * (c i).val + k i : ℕ) : ZMod (n i)) := by
  funext i; unfold iota; push_cast; rfl

theorem mem_linksOf {n : Lat3.Tor} {N : ℕ} (c : Lat3.CSite N n) (l : Lat3.Link n) :
    l ∈ linksOf N c ↔ Lat3.linkInClosedCell N c l := by
  constructor
  · intro h
    obtain ⟨⟨s, μ⟩, hp, rfl⟩ := Finset.mem_image.mp h
    have hp := Finset.mem_filter.mp hp
    rw [Finset.mem_product] at hp
    dsimp only at hp ⊢
    have hv := mem_Vf.mp hp.1.1
    refine ⟨fun i => (s i).toNat, fun i => ?_, fun i => ?_⟩
    · have h1 := hv i
      have h2 : s μ < N := hp.2
      by_cases hi : i = μ
      · subst hi; simp; omega
      · simp [hi]; omega
    · have := (hv i).1
      show iota N c s i = _
      unfold iota
      have h2 : (((s i).toNat : ℤ) : ZMod (n i)) = ((s i : ℤ) : ZMod (n i)) := by
        rw [Int.toNat_of_nonneg this]
      push_cast at h2 ⊢
      rw [h2]
  · rintro ⟨k, hk, hz⟩
    refine Finset.mem_image.mpr ⟨(fun i => (k i : ℤ), l.2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · rw [mem_Vf]; intro i; have := hk i; dsimp only; constructor <;> split_ifs at this <;> omega
      · have := hk l.2; simp at this; show (k l.2 : ℤ) < N; omega
    · rw [iota_cast]
      exact Prod.ext (funext (fun i => (hz i).symm)) rfl

theorem mem_plaqsOf {n : Lat3.Tor} {N : ℕ} (c : Lat3.CSite N n) (u : Lat3.Site n × Fin 3) :
    u ∈ plaqsOf N c ↔ Lat3.plaqInClosedCell N c u.1 u.2 := by
  constructor
  · intro h
    obtain ⟨⟨s, I⟩, hp, rfl⟩ := Finset.mem_image.mp h
    have hp := Finset.mem_filter.mp hp
    rw [Finset.mem_product] at hp
    dsimp only at hp ⊢
    have hv := mem_Vf.mp hp.1.1
    refine ⟨fun i => (s i).toNat, fun i => ?_, fun i => ?_⟩
    · have h1 := hv i
      have h2 : s (Lat3.planeDirs I).1 < N := hp.2.1
      have h3 : s (Lat3.planeDirs I).2 < N := hp.2.2
      by_cases hi : i = (Lat3.planeDirs I).1 ∨ i = (Lat3.planeDirs I).2
      · rw [if_pos hi]; rcases hi with rfl | rfl <;> simp <;> omega
      · rw [if_neg hi]; simp; omega
    · have := (hv i).1
      show iota N c s i = _
      unfold iota
      have h2 : (((s i).toNat : ℤ) : ZMod (n i)) = ((s i : ℤ) : ZMod (n i)) := by
        rw [Int.toNat_of_nonneg this]
      push_cast at h2 ⊢
      rw [h2]
  · rintro ⟨k, hk, hz⟩
    refine Finset.mem_image.mpr ⟨(fun i => (k i : ℤ), u.2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · rw [mem_Vf]; intro i; have := hk i; dsimp only; constructor <;> split_ifs at this <;> omega
      · dsimp only
        have h1 := hk (Lat3.planeDirs u.2).1
        have h2 := hk (Lat3.planeDirs u.2).2
        have hne := Lat3.planeDirs_ne u.2
        simp [hne, hne.symm] at h1 h2
        exact ⟨by show (k _ : ℤ) < N; omega, by show (k _ : ℤ) < N; omega⟩
    · rw [iota_cast]
      exact Prod.ext (funext (fun i => (hz i).symm)) rfl

/-- all the cells through a point of the torus -/
theorem cells_through {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    {z : Lat3.Site n} {Fix : Finset (Fin 3)} {c0 : Lat3.CSite N n} {s0 : Site} (h0 : iota N c0 s0 = z)
    (hs0 : s0 ∈ Vf N) (hfix : ∀ i ∈ Fix, s0 i < N) (A : Finset (Lat3.CSite N n))
    (hA : ∀ c ∈ A, ∃ s ∈ Vf N, iota N c s = z ∧ ∀ i ∈ Fix, s i < N) :
    A.card ≤ 2 ^ (Finset.univ \ Fix).card := by
  classical
  let δ : Fin 3 → ZMod 1 := fun _ => 0
  let t : ∀ i, Finset (ZMod (n i / N)) := fun i =>
    if i ∈ Fix then {c0 i} else {c0 i, c0 i + (if s0 i = N then 1 else -1)}
  have hsub : A ⊆ Fintype.piFinset t := by
    intro c hc
    obtain ⟨s, hs, hz, hsf⟩ := hA c hc
    rw [Fintype.mem_piFinset]
    intro i
    have hcase : (c0 i = c i ∧ s0 i = s i) ∨ (c i = c0 i + 1 ∧ s0 i = N ∧ s i = 0) ∨
        (c i = c0 i - 1 ∧ s0 i = 0 ∧ s i = N) := by
      haveI : NeZero (n i / N) := ⟨by have := hge i; omega⟩
      have := coord_cases' (n := n i) (N := N) (M := n i / N) (Nat.mul_div_cancel' (hd i)).symm hN
        (c0 i) (c i) (s0 i) (s i) (mem_Vf.mp hs0 i) (mem_Vf.mp hs i)
        (congrFun (h0.trans hz.symm) i)
      rcases this with h | h | h
      · exact Or.inl ⟨h.1, h.2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    simp only [t]
    by_cases hi : i ∈ Fix
    · rw [if_pos hi]
      have a1 := hfix i hi
      have a2 := hsf i hi
      rcases hcase with h | h | h
      · simp [h.1]
      · omega
      · omega
    · rw [if_neg hi]
      rcases hcase with h | h | h
      · simp [h.1]
      · simp [h.1, h.2.1, h.2.2]
      · have : s0 i ≠ N := by omega
        simp [this, h.1, sub_eq_add_neg]
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  calc ∏ i, (t i).card ≤ ∏ i, (if i ∈ Fix then 1 else 2) := by
        apply Finset.prod_le_prod'
        intro i _
        by_cases hi : i ∈ Fix <;> simp [t, hi, Finset.card_le_two]
    _ = 2 ^ (Finset.univ \ Fix).card := by
        rw [Finset.prod_ite]
        have e1 : (Finset.univ.filter (fun i : Fin 3 => i ∈ Fix)) = Fix := by ext; simp
        have e2 : (Finset.univ.filter (fun i : Fin 3 => ¬ i ∈ Fix)) = Finset.univ \ Fix := by ext; simp
        rw [e1, e2]; simp

theorem plaq_mult {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Y : Finset (Lat3.CSite N n)) (u : Lat3.Site n × Fin 3) :
    (Y.filter (fun c => u ∈ plaqsOf N c)).card ≤ 2 := by
  by_cases hA : (Y.filter (fun c => u ∈ plaqsOf N c)) = ∅
  · rw [hA]; simp
  obtain ⟨c0, hc0⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  have hu0 := (Finset.mem_filter.mp hc0).2
  obtain ⟨⟨s0, I0⟩, hp0, hu0'⟩ := Finset.mem_image.mp hu0
  have hp0 := Finset.mem_filter.mp hp0
  rw [Finset.mem_product] at hp0
  dsimp only at hp0 hu0'
  have hne := Lat3.planeDirs_ne I0
  have key := cells_through hN hd hge (z := u.1) (Fix := {(Lat3.planeDirs I0).1, (Lat3.planeDirs I0).2})
    (c0 := c0) (s0 := s0) (by rw [← hu0']) hp0.1.1
    (by intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact hp0.2.1
        · exact hp0.2.2)
    (Y.filter (fun c => u ∈ plaqsOf N c))
    (by
      intro c hc
      obtain ⟨⟨s, I⟩, hp, hu'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).2
      have hp := Finset.mem_filter.mp hp
      rw [Finset.mem_product] at hp
      dsimp only at hp hu'
      have hI : I = I0 := by rw [← hu'] at hu0'; exact ((Prod.mk.inj hu0').2).symm
      subst hI
      refine ⟨s, hp.1.1, by rw [← hu'], ?_⟩
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hp.2.1
      · exact hp.2.2)
  have hc : (Finset.univ \ ({(Lat3.planeDirs I0).1, (Lat3.planeDirs I0).2} : Finset (Fin 3))).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hne]; simp
  rw [hc] at key
  simpa using key

theorem link_mult {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Y : Finset (Lat3.CSite N n)) (l : Lat3.Link n) :
    (Y.filter (fun c => l ∈ linksOf N c)).card ≤ 4 := by
  by_cases hA : (Y.filter (fun c => l ∈ linksOf N c)) = ∅
  · rw [hA]; simp
  obtain ⟨c0, hc0⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  have hu0 := (Finset.mem_filter.mp hc0).2
  obtain ⟨⟨s0, μ0⟩, hp0, hu0'⟩ := Finset.mem_image.mp hu0
  have hp0 := Finset.mem_filter.mp hp0
  rw [Finset.mem_product] at hp0
  dsimp only at hp0 hu0'
  have key := cells_through hN hd hge (z := l.1) (Fix := {μ0})
    (c0 := c0) (s0 := s0) (by rw [← hu0']) hp0.1.1
    (by intro i hi; simp only [Finset.mem_singleton] at hi; subst hi; exact hp0.2)
    (Y.filter (fun c => l ∈ linksOf N c))
    (by
      intro c hc
      obtain ⟨⟨s, μ⟩, hp, hu'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).2
      have hp := Finset.mem_filter.mp hp
      rw [Finset.mem_product] at hp
      dsimp only at hp hu'
      have hI : μ = μ0 := by rw [← hu'] at hu0'; exact ((Prod.mk.inj hu0').2).symm
      subst hI
      refine ⟨s, hp.1.1, by rw [← hu'], ?_⟩
      intro i hi; simp only [Finset.mem_singleton] at hi; subst hi; exact hp.2)
  have hc : (Finset.univ \ ({μ0} : Finset (Fin 3))).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
  rw [hc] at key
  simpa using key

/-- covering: the sum over the union is between the sum of the sums and `m` times it -/
theorem sum_cover {ι α : Type*} [DecidableEq α] (Y : Finset ι) (P : ι → Finset α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (m : ℕ) (hm : ∀ a, (Y.filter (fun c => a ∈ P c)).card ≤ m) :
    ∑ a ∈ Y.biUnion P, f a ≤ ∑ c ∈ Y, ∑ a ∈ P c, f a ∧
    ∑ c ∈ Y, ∑ a ∈ P c, f a ≤ m * ∑ a ∈ Y.biUnion P, f a := by
  have hid : ∑ c ∈ Y, ∑ a ∈ P c, f a = ∑ a ∈ Y.biUnion P, ((Y.filter (fun c => a ∈ P c)).card : ℝ) * f a := by
    have : ∀ c ∈ Y, ∑ a ∈ P c, f a = ∑ a ∈ Y.biUnion P, if a ∈ P c then f a else 0 := by
      intro c hc
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro h; exact ⟨⟨c, hc, h⟩, h⟩
      · intro h; exact h.2
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hid]
  constructor
  · apply Finset.sum_le_sum
    intro a ha
    obtain ⟨c, hc, hac⟩ := Finset.mem_biUnion.mp ha
    have : (1 : ℝ) ≤ ((Y.filter (fun c => a ∈ P c)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hac⟩⟩
    nlinarith [hf a]
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have : ((Y.filter (fun c => a ∈ P c)).card : ℝ) ≤ m := by exact_mod_cast hm a
    exact mul_le_mul_of_nonneg_right this (hf a)

theorem plaq_cover {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Y : Finset (Lat3.CSite N n)) (f : Lat3.Site n × Fin 3 → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ plaqsY N Y, f a ≤ ∑ c ∈ Y, ∑ a ∈ plaqsOf N c, f a ∧
    ∑ c ∈ Y, ∑ a ∈ plaqsOf N c, f a ≤ 2 * ∑ a ∈ plaqsY N Y, f a := by
  have := sum_cover Y (fun c => plaqsOf N c) f hf 2 (plaq_mult hN hd hge Y)
  simpa [plaqsY] using this

theorem link_cover {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (Y : Finset (Lat3.CSite N n)) (f : Lat3.Link n → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ linksY N Y, f a ≤ ∑ c ∈ Y, ∑ a ∈ linksOf N c, f a ∧
    ∑ c ∈ Y, ∑ a ∈ linksOf N c, f a ≤ 4 * ∑ a ∈ linksY N Y, f a := by
  have := sum_cover Y (fun c => linksOf N c) f hf 4 (link_mult hN hd hge Y)
  simpa [linksY] using this

end
end Cube
end UVLean
