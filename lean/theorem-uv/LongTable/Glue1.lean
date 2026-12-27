/- Reply 17, D2: from the torus to boxes.  `ι_c`, the common-sites lemma.  No `sorry`. -/
import LongTable.Cube5
import LongTable.Lattice3

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section
attribute [local instance] Classical.propDecidable

/-- one coordinate of the common-sites lemma -/
theorem coord_cases {N M : ℕ} (hN : 1 ≤ N) [NeZero M] (a a' : ZMod M) (t t' : ℤ)
    (ht : 0 ≤ t ∧ t ≤ N) (ht' : 0 ≤ t' ∧ t' ≤ N)
    (h : ((((N * a.val : ℕ) : ℤ) + t : ℤ) : ZMod (N * M)) = ((((N * a'.val : ℕ) : ℤ) + t' : ℤ) : ZMod (N * M))) :
    (a = a' ∧ t = t') ∨ (a' = a + 1 ∧ t = N ∧ t' = 0) ∨ (a' = a - 1 ∧ t = 0 ∧ t' = N) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨q, hq⟩ := h
  push_cast at hq
  -- N ∣ t' - t
  have hNd : (N : ℤ) ∣ t' - t := by
    refine ⟨(M : ℤ) * q - (a'.val : ℤ) + a.val, ?_⟩
    have : (t' - t) = (N : ℤ) * (M * q) - N * a'.val + N * a.val := by linarith
    rw [this]; ring
  obtain ⟨k, hk⟩ := hNd
  have hNr : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have hk1 : k ≤ 1 := by
    by_contra hc; push Not at hc
    nlinarith [ht.1, ht.2, ht'.1, ht'.2]
  have hk2 : -1 ≤ k := by
    by_contra hc; push Not at hc
    nlinarith [ht.1, ht.2, ht'.1, ht'.2]
  -- M ∣ A - A' + k  (up to sign)
  have hM : (M : ℤ) * q = (a'.val : ℤ) - a.val + k := by
    have : (N : ℤ) * (M * q) = N * ((a'.val : ℤ) - a.val + k) := by
      nlinarith [hk, hq]
    exact mul_left_cancel₀ (by positivity) this
  have hz : (((a'.val : ℤ) - a.val + k : ℤ) : ZMod M) = 0 := by
    rw [← hM]; push_cast; simp
  push_cast at hz
  have e1 : ((a'.val : ℕ) : ZMod M) = a' := ZMod.natCast_zmod_val a'
  have e2 : ((a.val : ℕ) : ZMod M) = a := ZMod.natCast_zmod_val a
  rw [e1, e2] at hz
  have hak : a' = a - k := by linear_combination hz
  interval_cases k
  · right; left
    refine ⟨by simp at hak; exact hak, by linarith, by linarith⟩
  · left
    refine ⟨by simpa using hak.symm, by linarith⟩
  · right; right
    refine ⟨by simpa using hak, by linarith, by linarith⟩

theorem coord_cases' {n N M : ℕ} (hn : n = N * M) (hN : 1 ≤ N) [NeZero M] (a a' : ZMod M) (t t' : ℤ)
    (ht : 0 ≤ t ∧ t ≤ N) (ht' : 0 ≤ t' ∧ t' ≤ N)
    (h : ((((N * a.val : ℕ) : ℤ) + t : ℤ) : ZMod n) = ((((N * a'.val : ℕ) : ℤ) + t' : ℤ) : ZMod n)) :
    (a = a' ∧ t = t') ∨ (a' = a + 1 ∧ t = N ∧ t' = 0) ∨ (a' = a - 1 ∧ t = 0 ∧ t' = N) := by
  subst hn
  exact coord_cases hN a a' t t' ht ht' h

/-- the embedding of the box of the cell `c` into the torus -/
def iota {n : Lat3.Tor} (N : ℕ) (c : Lat3.CSite N n) (s : Site) : Lat3.Site n :=
  fun j => ((((N * (c j).val : ℕ) : ℤ) + s j : ℤ) : ZMod (n j))

theorem common_sites {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N)
    {c c' : Lat3.CSite N n} {s s' : Site} (hs : s ∈ Vf N) (hs' : s' ∈ Vf N)
    (h : iota N c s = iota N c' s') :
    (c = c' ∧ s = s') ∨ (OnS N s ∧ OnS N s') ∨
      ∃ i, (∀ j, j ≠ i → c' j = c j ∧ s' j = s j) ∧
        ((c' i = c i + 1 ∧ s i = N ∧ s' i = 0) ∨ (c' i = c i - 1 ∧ s i = 0 ∧ s' i = N)) := by
  have hcase : ∀ j, (c j = c' j ∧ s j = s' j) ∨ (c' j = c j + 1 ∧ s j = N ∧ s' j = 0) ∨
      (c' j = c j - 1 ∧ s j = 0 ∧ s' j = N) := by
    intro j
    haveI : NeZero (n j / N) := ⟨by have := hge j; omega⟩
    exact coord_cases' (n := n j) (N := N) (M := n j / N) (Nat.mul_div_cancel' (hd j)).symm hN
      (c j) (c' j) (s j) (s' j) (by have := mem_Vf.mp hs j; exact this)
      (by have := mem_Vf.mp hs' j; exact this) (congrFun h j)
  by_cases hall : ∀ j, (c j = c' j ∧ s j = s' j)
  · left
    exact ⟨funext (fun j => (hall j).1), funext (fun j => (hall j).2)⟩
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hci : (c' i = c i + 1 ∧ s i = N ∧ s' i = 0) ∨ (c' i = c i - 1 ∧ s i = 0 ∧ s' i = N) := by
      rcases hcase i with h1 | h1 | h1
      · exact absurd h1 (by intro hh; exact hi hh.1 |> fun x => (by exact absurd hh.2 (hi hh.1)))
      · exact Or.inl h1
      · exact Or.inr h1
    by_cases hoth : ∀ j, j ≠ i → (c j = c' j ∧ s j = s' j)
    · right; right
      refine ⟨i, fun j hj => ⟨(hoth j hj).1.symm, (hoth j hj).2.symm⟩, hci⟩
    · push Not at hoth
      obtain ⟨k, hk, hk'⟩ := hoth
      right; left
      have hik : i ≠ k := Ne.symm hk
      have hk2 : (s k = 0 ∨ s k = N) ∧ (s' k = 0 ∨ s' k = N) := by
        rcases hcase k with h1 | h1 | h1
        · exact absurd h1.2 (hk' h1.1)
        · exact ⟨Or.inr h1.2.1, Or.inl h1.2.2⟩
        · exact ⟨Or.inl h1.2.1, Or.inr h1.2.2⟩
      have hi2 : (s i = 0 ∨ s i = N) ∧ (s' i = 0 ∨ s' i = N) := by
        rcases hci with h1 | h1
        · exact ⟨Or.inr h1.2.1, Or.inl h1.2.2⟩
        · exact ⟨Or.inl h1.2.1, Or.inr h1.2.2⟩
      exact ⟨onS_two hs hik hi2.1 hk2.1, onS_two hs' hik hi2.2 hk2.2⟩

/-- the restriction of a link field of the torus to the box of the cell `c` -/
def Xc {n : Lat3.Tor} (N : ℕ) (c : Lat3.CSite N n) (X : Lat3.Link n → ℝ) : Fld :=
  fun μ s => if s ∈ Vf N ∧ s μ < N then X (iota N c s, μ) else 0

theorem Xc_supL {n : Lat3.Tor} (N : ℕ) (c : Lat3.CSite N n) (X : Lat3.Link n → ℝ) :
    SupL N (Xc N c X) := by
  intro μ s hs
  unfold Xc at hs
  by_contra hc
  apply hs
  rw [if_neg]
  intro h; exact hc ⟨h.1, h.2⟩

/-- the gauge transformation `X + dχ` of a torus link field -/
def addGradT {n : Lat3.Tor} (X : Lat3.Link n → ℝ) (χ : Lat3.Site n → ℝ) : Lat3.Link n → ℝ :=
  fun l => X l + (χ (Lat3.shift l.2 l.1) - χ l.1)

theorem iota_add_e {n : Lat3.Tor} (N : ℕ) (c : Lat3.CSite N n) (s : Site) (μ : Fin 3) :
    iota N c (s + e μ) = Lat3.shift μ (iota N c s) := by
  funext j
  unfold iota Lat3.shift Lat3.ee
  by_cases hj : j = μ
  · subst hj; simp [e]; ring
  · simp [e, hj]

/-- a function of the torus, restricted to the box of the cell `c` (zero outside the box) -/
def chiBox {n : Lat3.Tor} (N : ℕ) (c : Lat3.CSite N n) (χ : Lat3.Site n → ℝ) : Site → ℝ :=
  fun s => if s ∈ Vf N then χ (iota N c s) else 0

theorem Xc_addGradT {n : Lat3.Tor} (N : ℕ) (c : Lat3.CSite N n) (X : Lat3.Link n → ℝ)
    (χ : Lat3.Site n → ℝ) :
    Xc N c (addGradT X χ) = addG N (Xc N c X) (chiBox N c χ) := by
  funext μ s
  simp only [Xc, addG, addGradT, Dw, chiBox]
  by_cases w : 0 ≤ s μ ∧ s μ < N
  · by_cases hv : s ∈ Vf N
    · have hv' := vf_add_e hv w.2
      simp only [w, hv, hv', and_self, if_true, iota_add_e]
    · have hv' : s + e μ ∉ Vf N := fun h => hv (vf_of_add_e h w)
      simp only [w, hv, hv', and_self, if_false, false_and, if_true]; ring
  · have h2 : ¬ (s ∈ Vf N ∧ s μ < N) := fun h => w ⟨(mem_Vf.mp h.1 μ).1, h.2⟩
    simp only [w, h2, if_false]; ring

end
end Cube
end UVLean
