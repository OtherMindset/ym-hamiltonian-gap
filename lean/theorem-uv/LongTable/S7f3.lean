/- Section 7, job F (part 3): the plane projection `E_i`, the partial-sum inverse, injectivity.
   No `sorry`. -/
import LongTable.S7f2

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `(E_i f)(x) = 1(x_i = 0) ∑_t f(x + t e_i)` -/
noncomputable def Ei (i : Fin 3) (f : ZP → ℝ) : ZP → ℝ :=
  fun x => if x i = 0 then lsum i f x else 0

theorem Ei_sp {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (i : Fin 3) : Sp R (Ei i f) := by
  intro x hx
  unfold Ei
  split_ifs with h
  · unfold lsum
    apply finsum_eq_zero_of_forall_eq_zero
    intro t
    apply hf
    intro hm
    apply hx
    rw [mem_Bx] at hm ⊢
    intro k
    have := hm k
    rw [coord] at this
    by_cases hk : k = i
    · subst hk; rw [h]; simp
    · simpa [hk] using this
  · rfl

theorem Ei_bd {R : ℕ} {B : ℝ} {f : ZP → ℝ} (hf : Sp R f) (hb : Bd B f) (i : Fin 3) :
    Bd ((2 * R + 1) * B) (Ei i f) := by
  intro x
  unfold Ei
  split_ifs
  · exact lsum_bd hf hb i x
  · have : 0 ≤ (2 * (R : ℝ) + 1) * B := by
      have := (abs_nonneg _).trans (hb 0)
      positivity
    simpa using this

theorem Ei_add {R : ℕ} {f g : ZP → ℝ} (hf : Sp R f) (hg : Sp R g) (i : Fin 3) :
    Ei i (f + g) = Ei i f + Ei i g := by
  funext x; by_cases h : x i = 0 <;> simp [Ei, h, lsum_add hf hg]

theorem Ei_sub {R : ℕ} {f g : ZP → ℝ} (hf : Sp R f) (hg : Sp R g) (i : Fin 3) :
    Ei i (f - g) = Ei i f - Ei i g := by
  funext x; by_cases h : x i = 0 <;> simp [Ei, h, lsum_sub hf hg]

theorem Ei_smul {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (c : ℝ) (i : Fin 3) :
    Ei i (c • f) = c • Ei i f := by
  funext x; by_cases h : x i = 0 <;> simp [Ei, h, lsum_smul hf]

theorem Ei_dl_self {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (i : Fin 3) (ε : ℤ) :
    Ei i (dl (ε • eZ i) f) = 0 := by
  funext x
  by_cases h : x i = 0
  · show (if x i = 0 then lsum i (dl (ε • eZ i) f) x else 0) = 0
    rw [if_pos h]; exact lsum_dl_self hf i ε x
  · show (if x i = 0 then lsum i (dl (ε • eZ i) f) x else 0) = 0
    rw [if_neg h]

theorem Ei_dl_other {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (i j : Fin 3) (hij : j ≠ i) (ε : ℤ) :
    Ei i (dl (ε • eZ j) f) = dl (ε • eZ j) (Ei i f) := by
  funext x
  have hc : (x + ε • eZ j) i = x i := by
    rw [coord]; simp [hij.symm]
  show (if x i = 0 then lsum i (dl (ε • eZ j) f) x else 0) =
    (if (x + ε • eZ j) i = 0 then lsum i f (x + ε • eZ j) else 0) -
      (if x i = 0 then lsum i f x else 0)
  rw [hc]
  by_cases h : x i = 0
  · rw [if_pos h, if_pos h, if_pos h, lsum_dl hf]
  · rw [if_neg h, if_neg h, if_neg h]; ring

theorem Ei_idem (i : Fin 3) (f : ZP → ℝ) : Ei i (Ei i f) = Ei i f := by
  funext x
  by_cases h : x i = 0
  · show (if x i = 0 then lsum i (Ei i f) x else 0) = Ei i f x
    rw [if_pos h]
    unfold lsum
    rw [finsum_eq_single _ (0 : ℤ)]
    · rw [zero_smul, add_zero]
    · intro t ht
      have : (x + t • eZ i) i ≠ 0 := by
        rw [coord]; simp [h, ht]
      show Ei i f (x + t • eZ i) = 0
      unfold Ei; rw [if_neg this]
  · show (if x i = 0 then lsum i (Ei i f) x else 0) = Ei i f x
    rw [if_neg h]
    show _ = (if x i = 0 then lsum i f x else 0)
    rw [if_neg h]

/-- vanishing of `E_i g` means that all the line sums vanish -/
theorem lsum_zero_of_Ei {g : ZP → ℝ} {i : Fin 3} (h : Ei i g = 0) (x : ZP) : lsum i g x = 0 := by
  have h1 := lsum_shift i g (x - x i • eZ i) (x i)
  have h2 : x - x i • eZ i + x i • eZ i = x := by abel
  rw [h2] at h1
  rw [h1]
  have := congrFun h (x - x i • eZ i)
  have hz : (x - x i • eZ i) i = 0 := by simp [eZ]
  have h3 : Ei i g (x - x i • eZ i) = lsum i g (x - x i • eZ i) := by
    show (if (x - x i • eZ i) i = 0 then _ else _) = _
    rw [if_pos hz]
  rw [← h3]; exact this

theorem Ei_zero_of_lsum {g : ZP → ℝ} {i : Fin 3} (h : ∀ x, lsum i g x = 0) : Ei i g = 0 := by
  funext x; unfold Ei; split_ifs <;> simp [h x]

/-- the partial-sum inverse of the difference in direction `ε e_i` -/
noncomputable def iv (i : Fin 3) (ε : ℤ) (g : ZP → ℝ) : ZP → ℝ :=
  fun x => ∑ᶠ t : ℤ, if ε * t < 0 then g (x + t • eZ i) else 0

theorem iv_fin {R : ℕ} {g : ZP → ℝ} (hg : Sp R g) (i : Fin 3) (ε : ℤ) (x : ZP) :
    (Function.support fun t : ℤ => if ε * t < 0 then g (x + t • eZ i) else 0).Finite := by
  apply (line_fin hg i x).subset
  intro t ht
  simp only [Function.mem_support] at ht ⊢
  intro h
  apply ht
  rw [h, ite_self]

theorem iv_bd {R : ℕ} {B : ℝ} {g : ZP → ℝ} (hg : Sp R g) (hb : Bd B g) (i : Fin 3) (ε : ℤ) :
    Bd ((2 * R + 1) * B) (iv i ε g) := by
  intro x
  unfold iv
  rw [finsum_eq_sum_of_support_subset _ (s := lineI R i x)]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ B (fun t _ => ?_)).trans ?_
    · split_ifs
      · exact hb _
      · simpa using (abs_nonneg _).trans (hb 0)
    · rw [card_lineI]; simp
  · intro t ht
    by_contra h
    apply ht
    show (if ε * t < 0 then g (x + t • eZ i) else 0) = 0
    rw [line_supp hg i x t h, ite_self]

theorem iv_add {R : ℕ} {f g : ZP → ℝ} (hf : Sp R f) (hg : Sp R g) (i : Fin 3) (ε : ℤ) :
    iv i ε (f + g) = iv i ε f + iv i ε g := by
  funext x
  unfold iv
  simp only [Pi.add_apply]
  rw [← finsum_add_distrib (iv_fin hf i ε x) (iv_fin hg i ε x)]
  congr 1; funext t; split_ifs <;> simp

theorem iv_sub {R : ℕ} {f g : ZP → ℝ} (hf : Sp R f) (hg : Sp R g) (i : Fin 3) (ε : ℤ) :
    iv i ε (f - g) = iv i ε f - iv i ε g := by
  funext x
  unfold iv
  simp only [Pi.sub_apply]
  rw [← finsum_sub_distrib (iv_fin hf i ε x) (iv_fin hg i ε x)]
  congr 1; funext t; split_ifs <;> simp

theorem iv_smul {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) (c : ℝ) (i : Fin 3) (ε : ℤ) :
    iv i ε (c • f) = c • iv i ε f := by
  funext x
  unfold iv
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_finsum' _ c (iv_fin hf i ε x)]
  congr 1; funext t; split_ifs <;> simp

theorem dl_iv {R : ℕ} {g : ZP → ℝ} (hg : Sp R g) (i : Fin 3) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    dl (ε • eZ i) (iv i ε g) = g := by
  funext x
  show iv i ε g (x + ε • eZ i) - iv i ε g x = g x
  unfold iv
  have e1 : (∑ᶠ t : ℤ, if ε * t < 0 then g (x + ε • eZ i + t • eZ i) else 0) =
      ∑ᶠ s : ℤ, if ε * (s - ε) < 0 then g (x + s • eZ i) else 0 := by
    have := finsum_comp_equiv (Equiv.addRight ε)
      (f := fun s : ℤ => if ε * (s - ε) < 0 then g (x + s • eZ i) else 0)
    simp only [Equiv.coe_addRight] at this
    rw [← this]
    congr 1; funext t
    have hpt : x + ε • eZ i + t • eZ i = x + (t + ε) • eZ i := by rw [add_smul]; abel
    have hc : ε * (t + ε - ε) = ε * t := by ring
    simp only [Equiv.coe_addRight, hpt, hc]
  have hGfin : (Function.support fun s : ℤ => if ε * (s - ε) < 0 then g (x + s • eZ i) else 0).Finite := by
    apply (line_fin hg i x).subset
    intro t ht
    simp only [Function.mem_support] at ht ⊢
    intro h; apply ht; rw [h, ite_self]
  rw [e1, ← finsum_sub_distrib hGfin (iv_fin hg i ε x)]
  have e2 : (fun s : ℤ => (if ε * (s - ε) < 0 then g (x + s • eZ i) else 0) -
      (if ε * s < 0 then g (x + s • eZ i) else 0)) = fun s => if s = 0 then g x else 0 := by
    funext s
    rcases hε with rfl | rfl
    · by_cases h0 : s = 0
      · subst h0; simp
      · by_cases h1 : s < 0
        · have : (1 : ℤ) * (s - 1) < 0 := by omega
          have h2 : (1 : ℤ) * s < 0 := by omega
          rw [if_pos this, if_pos h2, if_neg h0]; simp
        · have : ¬ (1 : ℤ) * (s - 1) < 0 := by omega
          have h2 : ¬ (1 : ℤ) * s < 0 := by omega
          rw [if_neg this, if_neg h2, if_neg h0]; simp
    · by_cases h0 : s = 0
      · subst h0; simp
      · by_cases h1 : 0 < s
        · have : (-1 : ℤ) * (s - -1) < 0 := by omega
          have h2 : (-1 : ℤ) * s < 0 := by omega
          rw [if_pos this, if_pos h2, if_neg h0]; simp
        · have : ¬ (-1 : ℤ) * (s - -1) < 0 := by omega
          have h2 : ¬ (-1 : ℤ) * s < 0 := by omega
          rw [if_neg this, if_neg h2, if_neg h0]; simp
  rw [e2, finsum_eq_single _ (0 : ℤ)]
  · simp
  · intro s hs; simp [hs]

end SymF
end Lat3
end UVLean
