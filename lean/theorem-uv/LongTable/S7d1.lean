/- Section 7, job D (part 1): sharp cubes `Q_x` on a torus and the counting of pairs.  No `sorry`. -/
import LongTable.S7c11
import LongTable.S7c3

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cov

/-- the integer cube `{0,…,W-1}³` -/
def Bw (W : ℕ) : Finset ZP := Fintype.piFinset (fun _ : Fin 3 => Finset.Ico (0 : ℤ) W)

theorem mem_Bw (W : ℕ) (y : ZP) : y ∈ Bw W ↔ ∀ k, 0 ≤ y k ∧ y k < W := by
  unfold Bw; simp [Fintype.mem_piFinset]

theorem card_Bw (W : ℕ) : (Bw W).card = W ^ 3 := by
  unfold Bw; rw [Fintype.card_piFinset]
  simp [Finset.prod_const, Int.card_Ico]

/-- `z ∈ Q_x = x + {0,…,W-1}³` on the torus -/
def inQ (n : Tor) (W : ℕ) (x z : Site n) : Prop := ∃ y ∈ Bw W, z = x + dsp n y

theorem dsp_inj_of_lt (n : Tor) [∀ i, NeZero (n i)] (a b : ZP) (h : dsp n a = dsp n b)
    (hab : ∀ k, |a k - b k| < n k) : a = b := by
  funext k
  have h1 := congrFun h k
  simp only [dsp] at h1
  have h2 : (n k : ℤ) ∣ b k - a k := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have h3 : b k - a k = 0 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_sub_comm]; exact hab k)
  omega

theorem inj_dsp_Bw (n : Tor) [∀ i, NeZero (n i)] (W : ℕ) (hn : ∀ i, W ≤ n i) (a b : ZP)
    (ha : a ∈ Bw W) (hb : b ∈ Bw W) (h : dsp n a = dsp n b) : a = b := by
  refine dsp_inj_of_lt n a b h (fun k => ?_)
  have := (mem_Bw W a).1 ha k
  have := (mem_Bw W b).1 hb k
  have := hn k
  rw [abs_lt]; constructor <;> omega

open Classical in
theorem sum_Qx (n : Tor) [∀ i, NeZero (n i)] (W : ℕ) (hn : ∀ i, W ≤ n i) (z : Site n)
    (f : Site n → ℝ) :
    ∑ x : Site n, (if inQ n W x z then f x else 0) = ∑ y ∈ Bw W, f (z - dsp n y) := by
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun x : Site n => inQ n W x z) = (Bw W).image (fun y => z - dsp n y) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, y, hy, rfl⟩
      exact ⟨y, hy, by abel⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Finset.mem_univ _, y, hy, by abel⟩
  rw [this, Finset.sum_image]
  intro a ha b hb h
  have : dsp n a = dsp n b := by
    have := congrArg (fun t => z - t) h
    simpa using this
  exact inj_dsp_Bw n W hn a b ha hb this

open Classical in
/-- the pair `(z, z+d)` lies in `Q_x` for as many `x` as there are `y ∈ Bw` with `y + d ∈ Bw` -/
theorem count_pair (n : Tor) [∀ i, NeZero (n i)] (W R : ℕ) (hn : ∀ i, W + R + 1 ≤ n i)
    (z : Site n) (d : ZP) (hd : d ∈ Bx R) :
    ∑ x : Site n, (if inQ n W x z ∧ inQ n W x (z + dsp n d) then (1 : ℝ) else 0) =
      (((Bw W).filter fun y => y + d ∈ Bw W).card : ℝ) := by
  have hn' : ∀ i, W ≤ n i := fun i => by have := hn i; omega
  have e : ∀ x : Site n, (if inQ n W x z ∧ inQ n W x (z + dsp n d) then (1 : ℝ) else 0) =
      if inQ n W x z then (if inQ n W x (z + dsp n d) then (1 : ℝ) else 0) else 0 := by
    intro x; by_cases h1 : inQ n W x z <;> by_cases h2 : inQ n W x (z + dsp n d) <;> simp [h1, h2]
  simp only [e]
  rw [sum_Qx n W hn' z (fun x => if inQ n W x (z + dsp n d) then (1 : ℝ) else 0)]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun y hy => ?_)
  have key : inQ n W (z - dsp n y) (z + dsp n d) ↔ y + d ∈ Bw W := by
    constructor
    · rintro ⟨y', hy', h⟩
      have h1 : dsp n (y + d) = dsp n y' := by
        rw [dsp_add']
        have : z + dsp n d = z - dsp n y + dsp n y' := h
        have := congrArg (fun t => t - z + dsp n y) this
        rw [add_sub_cancel_left] at this
        have e2 : z - dsp n y + dsp n y' - z + dsp n y = dsp n y' := by abel
        rw [e2] at this
        rw [add_comm]; exact this
      have hyk := (mem_Bw W y).1 hy
      have hyk' := (mem_Bw W y').1 hy'
      have hdk := (mem_Bx R d).1 hd
      have : y + d = y' := by
        refine dsp_inj_of_lt n _ _ h1 (fun k => ?_)
        have := hyk k; have := hyk' k; have := hdk k; have := hn k
        simp only [Pi.add_apply]
        rw [abs_lt]; constructor <;> omega
      rw [this]; exact hy'
    · intro h
      refine ⟨y + d, h, ?_⟩
      rw [dsp_add']
      show z + dsp n d = z - dsp n y + (dsp n y + dsp n d)
      abel
  by_cases h : y + d ∈ Bw W
  · rw [if_pos (key.2 h), if_pos h]
  · rw [if_neg (fun h' => h (key.1 h')), if_neg h]

/-- the layers: `#{y ∈ Bw : y k ∈ S} = #S · W²` -/
theorem card_layer (W : ℕ) (k : Fin 3) (S : Finset ℤ) (hS : S ⊆ Finset.Ico (0 : ℤ) W) :
    ((Bw W).filter fun y => y k ∈ S).card = S.card * W ^ 2 := by
  have : ((Bw W).filter fun y => y k ∈ S) =
      Fintype.piFinset (fun j : Fin 3 => if j = k then S else Finset.Ico (0 : ℤ) W) := by
    ext y
    simp only [Finset.mem_filter, mem_Bw, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = k
      · subst hj; simpa using h2
      · simp only [hj, if_false, Finset.mem_Ico]; exact h1 j
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · have := h j
        by_cases hj : j = k
        · subst hj; simp only [if_true] at this; have := hS this; simpa using this
        · simpa [hj] using this
      · have := h k; simpa using this
  rw [this, Fintype.card_piFinset]
  fin_cases k <;> simp [Fin.prod_univ_three, Int.card_Ico] <;> ring

theorem card_bad (W R : ℕ) (d : ZP) (hd : d ∈ Bx R) :
    (((Bw W).filter fun y => ¬ (y + d ∈ Bw W)).card : ℝ) ≤ 3 * R * (W : ℝ) ^ 2 := by
  classical
  set S : Fin 3 → Finset ℤ := fun k =>
    (Finset.Ico (0 : ℤ) W).filter (fun t => ¬ (0 ≤ t + d k ∧ t + d k < W)) with hSdef
  have hsub : ((Bw W).filter fun y => ¬ (y + d ∈ Bw W)) ⊆
      Finset.univ.biUnion (fun k => (Bw W).filter fun y => y k ∈ S k) := by
    intro y hy
    simp only [Finset.mem_filter] at hy
    obtain ⟨hy1, hy2⟩ := hy
    rw [mem_Bw] at hy2
    push Not at hy2
    obtain ⟨k, hk⟩ := hy2
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨k, hy1, ?_⟩
    have := (mem_Bw W y).1 hy1 k
    simp only [hSdef, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨this, ?_⟩
    simp only [Pi.add_apply] at hk
    intro h; have := hk h.1; omega
  have hS : ∀ k, (S k).card ≤ R := by
    intro k
    have hdk := (mem_Bx R d).1 hd k
    by_cases h0 : 0 ≤ d k
    · have : S k ⊆ Finset.Ico ((W : ℤ) - d k) W := by
        intro t ht
        simp only [hSdef, Finset.mem_filter, Finset.mem_Ico] at ht ⊢
        omega
      refine (Finset.card_le_card this).trans ?_
      simp only [Int.card_Ico]; omega
    · have : S k ⊆ Finset.Ico (0 : ℤ) (-d k) := by
        intro t ht
        simp only [hSdef, Finset.mem_filter, Finset.mem_Ico] at ht ⊢
        omega
      refine (Finset.card_le_card this).trans ?_
      simp only [Int.card_Ico]; omega
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∀ k, (((Bw W).filter fun y => y k ∈ S k).card : ℝ) ≤ R * (W : ℝ) ^ 2 := by
    intro k
    have hSk : S k ⊆ Finset.Ico (0 : ℤ) W := Finset.filter_subset _ _
    rw [card_layer W k (S k) hSk]
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS k) (by positivity)
  calc (((Bw W).filter fun y => ¬ (y + d ∈ Bw W)).card : ℝ)
      ≤ ((∑ k : Fin 3, ((Bw W).filter fun y => y k ∈ S k).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ∑ k : Fin 3, (((Bw W).filter fun y => y k ∈ S k).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ k : Fin 3, (R * (W : ℝ) ^ 2) := Finset.sum_le_sum (fun k _ => h2 k)
    _ = 3 * R * (W : ℝ) ^ 2 := by simp; ring

end Cov
end Lat3
end UVLean
