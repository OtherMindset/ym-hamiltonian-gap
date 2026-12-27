/- Reply 18, job 1: links and plaquettes of a cell as finite sets of the torus.  No `sorry`. -/
import LongTable.Glue8

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section
attribute [local instance] Classical.propDecidable

/-- links of the box: `(s, μ)`, `s ∈ Vf`, `s μ < N` -/
def bl (N : ℕ) : Finset (Site × Fin 3) := (Vf N ×ˢ (Finset.univ : Finset (Fin 3))).filter (fun p => p.1 p.2 < N)

/-- plaquettes of the box: `(s, I)`, both plane directions of `I` have `s < N` -/
def bp (N : ℕ) : Finset (Site × Fin 3) :=
  (Vf N ×ˢ (Finset.univ : Finset (Fin 3))).filter
    (fun p => p.1 (Lat3.planeDirs p.2).1 < N ∧ p.1 (Lat3.planeDirs p.2).2 < N)

def linksOf {n : Lat3.Tor} (N : ℕ) (c : Lat3.CSite N n) : Finset (Lat3.Link n) :=
  (bl N).image (fun p => (iota N c p.1, p.2))

def plaqsOf {n : Lat3.Tor} (N : ℕ) (c : Lat3.CSite N n) : Finset (Lat3.Site n × Fin 3) :=
  (bp N).image (fun p => (iota N c p.1, p.2))

def linksY {n : Lat3.Tor} (N : ℕ) (Y : Finset (Lat3.CSite N n)) : Finset (Lat3.Link n) :=
  Y.biUnion (fun c => linksOf N c)

def plaqsY {n : Lat3.Tor} (N : ℕ) (Y : Finset (Lat3.CSite N n)) : Finset (Lat3.Site n × Fin 3) :=
  Y.biUnion (fun c => plaqsOf N c)

/-- the curl of a link field of the torus at the plaquette `(z, I)` -/
def dT {n : Lat3.Tor} (X : Lat3.Link n → ℝ) (u : Lat3.Site n × Fin 3) : ℝ :=
  X (u.1, (Lat3.planeDirs u.2).1) + X (Lat3.shift (Lat3.planeDirs u.2).1 u.1, (Lat3.planeDirs u.2).2)
    - X (Lat3.shift (Lat3.planeDirs u.2).2 u.1, (Lat3.planeDirs u.2).1) - X (u.1, (Lat3.planeDirs u.2).2)

theorem coord_same {n N : ℕ} (hd : N ∣ n) (hM : 4 ≤ n / N) (hN : 1 ≤ N) (a : ZMod (n / N)) (t t' : ℤ)
    (ht : 0 ≤ t ∧ t ≤ N) (ht' : 0 ≤ t' ∧ t' ≤ N)
    (h : ((((N * a.val : ℕ) : ℤ) + t : ℤ) : ZMod n) = ((((N * a.val : ℕ) : ℤ) + t' : ℤ) : ZMod n)) : t = t' := by
  haveI : NeZero (n / N) := ⟨by omega⟩
  have hc := coord_cases' (n := n) (N := N) (M := n / N) (Nat.mul_div_cancel' hd).symm hN a a t t' ht ht' h
  have h1 : (1 : ZMod (n / N)) ≠ 0 := by
    intro h; rw [ZMod.one_eq_zero_iff] at h; omega
  rcases hc with h | h | h
  · exact h.2
  · exfalso; apply h1; have := h.1; linear_combination -this
  · exfalso; apply h1; have := h.1; linear_combination this

theorem iota_inj {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : Lat3.CSite N n) {s s' : Site} (hs : s ∈ Vf N) (hs' : s' ∈ Vf N) (h : iota N c s = iota N c s') :
    s = s' := by
  funext j
  exact coord_same (hd j) (hge j) hN (c j) (s j) (s' j) (mem_Vf.mp hs j) (mem_Vf.mp hs' j) (congrFun h j)

theorem nsq_eq_sum {f : Site → ℝ} {T : Finset Site} (h : ∀ s, f s ≠ 0 → s ∈ T) :
    nsq f = ∑ s ∈ T, f s ^ 2 := by
  unfold nsq
  apply finsum_eq_sum_of_support_subset
  intro s hs
  simp only [Function.mem_support] at hs
  exact_mod_cast h s (fun h0 => hs (by rw [h0]; norm_num))

theorem link_norm {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : Lat3.CSite N n) (X : Lat3.Link n → ℝ) :
    ∑ μ, nsq (Xc N c X μ) = ∑ l ∈ linksOf N c, X l ^ 2 := by
  unfold linksOf
  rw [Finset.sum_image]
  · unfold bl
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    rw [nsq_eq_sum (T := Vf N) (fun s hs => (Xc_supL N c X μ s hs).1 |> fun h => by
      by_contra hh; exact hs (by simp [Xc, hh]))]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    simp only [Xc, hs, true_and]
    split_ifs <;> simp
  · rintro ⟨s, μ⟩ hp ⟨s', μ'⟩ hp' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have hs := (Finset.mem_filter.mp hp).1
    have hs' := (Finset.mem_filter.mp hp').1
    rw [Finset.mem_product] at hs hs'
    exact Prod.ext (iota_inj hN hd hge c hs.1 hs'.1 h1) rfl

theorem Xc_val {n : Lat3.Tor} {N : ℕ} (c : Lat3.CSite N n) (X : Lat3.Link n → ℝ) {μ : Fin 3} {s : Site}
    (hs : s ∈ Vf N) (h : s μ < N) : Xc N c X μ s = X (iota N c s, μ) := by
  simp [Xc, hs, h]

theorem Dw_supp {N : ℕ} {Z : Fld} (hZ : SupL N Z) {μ ν : Fin 3} (hne : μ ≠ ν) {s : Site}
    (h : Dw N μ (Z ν) s ≠ 0) : s ∈ Vf N ∧ s μ < N ∧ s ν < N := by
  unfold Dw at h
  by_cases w : 0 ≤ s μ ∧ s μ < N
  · rw [if_pos w] at h
    by_cases h1 : Z ν s = 0
    · have h2 : Z ν (s + e μ) ≠ 0 := by intro h2; apply h; rw [h1, h2]; ring
      obtain ⟨hv, hl⟩ := hZ ν _ h2
      rw [e_ne hne.symm] at hl
      refine ⟨?_, w.2, hl⟩
      rw [mem_Vf] at hv ⊢
      intro i
      by_cases hi : i = μ
      · subst hi; exact ⟨w.1, by omega⟩
      · have := hv i; rwa [e_ne hi] at this
    · obtain ⟨hv, hl⟩ := hZ ν _ h1
      exact ⟨hv, w.2, hl⟩
  · rw [if_neg w] at h; exact absurd rfl h

theorem dpl_eq {n : Lat3.Tor} {N : ℕ} (c : Lat3.CSite N n) (X : Lat3.Link n → ℝ) {μ ν : Fin 3} (hne : μ ≠ ν)
    (s : Site) :
    dpl N (Xc N c X) μ ν s =
      if s ∈ Vf N ∧ s μ < N ∧ s ν < N then
        X (iota N c s, μ) + X (Lat3.shift μ (iota N c s), ν) - X (Lat3.shift ν (iota N c s), μ) - X (iota N c s, ν)
      else 0 := by
  split_ifs with hc
  · obtain ⟨hs, hμ, hν⟩ := hc
    have h0μ := (mem_Vf.mp hs μ).1
    have h0ν := (mem_Vf.mp hs ν).1
    have hsμ : s + e μ ∈ Vf N := vf_add_e hs hμ
    have hsν : s + e ν ∈ Vf N := vf_add_e hs hν
    unfold dpl Dw
    rw [if_pos ⟨h0μ, hμ⟩, if_pos ⟨h0ν, hν⟩]
    rw [Xc_val c X hsμ (by rw [e_ne hne.symm]; exact hν), Xc_val c X hs hν,
      Xc_val c X hsν (by rw [e_ne hne]; exact hμ), Xc_val c X hs hμ, iota_add_e, iota_add_e]
    ring
  · by_contra hne0
    have : dpl N (Xc N c X) μ ν s ≠ 0 := hne0
    unfold dpl at this
    by_cases h1 : Dw N μ (Xc N c X ν) s = 0
    · have h2 : Dw N ν (Xc N c X μ) s ≠ 0 := by intro h2; apply this; rw [h1, h2]; ring
      obtain ⟨a, b, d⟩ := Dw_supp (Xc_supL N c X) hne.symm h2
      exact hc ⟨a, d, b⟩
    · exact hc (by obtain ⟨a, b, d⟩ := Dw_supp (Xc_supL N c X) hne h1; exact ⟨a, b, d⟩)

theorem Ener_planes (N : ℕ) (W : Fld) :
    Ener N W = ∑ I : Fin 3, nsq (dpl N W (Lat3.planeDirs I).1 (Lat3.planeDirs I).2) := by
  simp [Ener, Fin.sum_univ_three, Lat3.planeDirs]

theorem plaq_norm {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    (c : Lat3.CSite N n) (X : Lat3.Link n → ℝ) :
    Ener N (Xc N c X) = ∑ u ∈ plaqsOf N c, dT X u ^ 2 := by
  unfold plaqsOf
  rw [Finset.sum_image]
  · unfold bp
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm, Ener_planes]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    have hne := Lat3.planeDirs_ne I
    rw [nsq_eq_sum (T := Vf N) (fun s hs => by
      by_contra hh; apply hs; rw [dpl_eq c X hne s, if_neg]; intro hc; exact hh hc.1)]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [dpl_eq c X hne s]
    simp only [dT]
    by_cases h : s ∈ Vf N ∧ s (Lat3.planeDirs I).1 < N ∧ s (Lat3.planeDirs I).2 < N
    · rw [if_pos h, if_pos h.2]
    · rw [if_neg h, if_neg (fun h' => h ⟨hs, h'⟩)]; simp
  · rintro ⟨s, I⟩ hp ⟨s', I'⟩ hp' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have hs := (Finset.mem_filter.mp hp).1
    have hs' := (Finset.mem_filter.mp hp').1
    rw [Finset.mem_product] at hs hs'
    exact Prod.ext (iota_inj hN hd hge c hs.1 hs'.1 h1) rfl

end
end Cube
end UVLean
