/- Section 7, job D (part 2): the flat form on a sharp cube is bounded by `KernelOK`, colour by colour.
   No `sorry`. -/
import LongTable.S7d1
import LongTable.ActionClass

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cov

theorem bx_of_supNorm (R : ℕ) (d : ZP) (h : supNorm d ≤ R) : d ∈ Bx R := by
  rw [mem_Bx]
  intro k
  have : (d k).natAbs ≤ R := le_trans (Finset.le_sup (f := fun i => (d i).natAbs) (Finset.mem_univ k)) h
  omega

theorem supNorm_of_bx (R : ℕ) (d : ZP) (h : d ∈ Bx R) : supNorm d ≤ R := by
  rw [mem_Bx] at h
  unfold supNorm
  refine Finset.sup_le (fun k _ => ?_)
  have := h k
  omega

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open Classical in
theorem sum_Qz (n : Tor) [∀ i, NeZero (n i)] (W : ℕ) (hn : ∀ i, W ≤ n i) (x : Site n)
    (f : Site n → ℝ) :
    ∑ z : Site n, (if inQ n W x z then f z else 0) = ∑ y ∈ Bw W, f (x + dsp n y) := by
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun z : Site n => inQ n W x z) = (Bw W).image (fun y => x + dsp n y) := by
    ext z
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Finset.mem_univ _, y, hy, rfl⟩
  rw [this, Finset.sum_image]
  intro a ha b hb h
  have : dsp n a = dsp n b := by simpa using h
  exact inj_dsp_Bw n W hn a b ha hb this

/-- squared norm of a plaquette field -/
noncomputable def sq {n : Tor} [∀ i, NeZero (n i)] (ψ : Site n → Fin 3 → V) : ℝ := ∑ z : Site n, ∑ I : Fin 3, ‖ψ z I‖ ^ 2

/-- the flat form -/
noncomputable def qflat {n : Tor} [∀ i, NeZero (n i)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (ψ : Site n → Fin 3 → V) : ℝ :=
  ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, m I J d * inner ℝ (ψ z I) (ψ (z + dsp n d) J)

theorem not_inQ_of (n : Tor) [∀ i, NeZero (n i)] (W R : ℕ) (hn : ∀ i, W + R + 1 ≤ n i) (x : Site n)
    (w d : ZP) (hw : w ∈ Bw W) (hd : d ∈ Bx R) (hwd : w + d ∉ Bw W) :
    ¬ inQ n W x (x + dsp n w + dsp n d) := by
  rintro ⟨y', hy', h⟩
  have h1 : dsp n (w + d) = dsp n y' := by
    rw [dsp_add']
    have h' : x + (dsp n w + dsp n d) = x + dsp n y' := by rw [← add_assoc]; exact h
    exact add_left_cancel h'
  have hwk := (mem_Bw W w).1 hw
  have hyk := (mem_Bw W y').1 hy'
  have hdk := (mem_Bx R d).1 hd
  have : w + d = y' := by
    refine dsp_inj_of_lt n _ _ h1 (fun k => ?_)
    have := hwk k; have := hyk k; have := hdk k; have := hn k
    simp only [Pi.add_apply]
    rw [abs_lt]; constructor <;> omega
  exact hwd (this ▸ hy')

theorem kernel_support_bx {κ : ℝ} {R : ℕ} {m : Fin 3 → Fin 3 → ZP → ℝ} (hm : KernelOK κ R m)
    (I J : Fin 3) (d : ZP) (hd : d ∉ Bx R) : m I J d = 0 := by
  apply hm.range
  by_contra h
  exact hd (bx_of_supNorm R d (not_lt.1 h))

theorem flat_bounds (n : Tor) [∀ i, NeZero (n i)] (κ : ℝ) (R W : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (hm : KernelOK κ R m) (hn : ∀ i, W + R + 1 ≤ n i) (x : Site n) (ψ : Site n → Fin 3 → V)
    (hψ : ∀ z I, ¬ inQ n W x z → ψ z I = 0) :
    κ⁻¹ * sq ψ ≤ qflat R m ψ ∧ qflat R m ψ ≤ κ * sq ψ := by
  classical
  have hn' : ∀ i, W ≤ n i := fun i => by have := hn i; omega
  set b := stdOrthonormalBasis ℝ V with hb
  -- the colour components
  let Ψ : Fin (Module.finrank ℝ V) → ((ZP × Fin 3) →₀ ℝ) := fun a =>
    Finsupp.onFinset ((Bw W) ×ˢ (Finset.univ : Finset (Fin 3)))
      (fun p => if p.1 ∈ Bw W then inner ℝ (b a) (ψ (x + dsp n p.1) p.2) else 0)
      (by
        intro p hp
        simp only [Finset.mem_product, Finset.mem_univ, and_true]
        by_contra h
        exact hp (if_neg h))
  have hΨ : ∀ a (w : ZP) (I : Fin 3), Ψ a (w, I) =
      if w ∈ Bw W then inner ℝ (b a) (ψ (x + dsp n w) I) else 0 := fun a w I => rfl
  have hΨsupp : ∀ a, (Ψ a).support ⊆ (Bw W) ×ˢ (Finset.univ : Finset (Fin 3)) :=
    fun a => Finsupp.support_onFinset_subset
  -- (E1)
  have E1 : sq ψ = ∑ a, sqNorm (Ψ a) := by
    have h1 : ∀ a, sqNorm (Ψ a) = ∑ w ∈ Bw W, ∑ I : Fin 3, (inner ℝ (b a) (ψ (x + dsp n w) I)) ^ 2 := by
      intro a
      unfold sqNorm
      rw [Finsupp.sum_of_support_subset (Ψ a) (hΨsupp a) _ (fun i _ => by simp), Finset.sum_product]
      refine Finset.sum_congr rfl (fun w hw => Finset.sum_congr rfl (fun I _ => ?_))
      rw [hΨ, if_pos hw]
    simp only [h1]
    have h2 : sq ψ = ∑ z : Site n, (if inQ n W x z then ∑ I : Fin 3, ‖ψ z I‖ ^ 2 else 0) := by
      unfold sq
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases h : inQ n W x z
      · rw [if_pos h]
      · rw [if_neg h]; simp [hψ z _ h]
    rw [h2, sum_Qz n W hn' x (fun z => ∑ I : Fin 3, ‖ψ z I‖ ^ 2)]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [← b.sum_sq_norm_inner_right (ψ (x + dsp n w) I)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  -- claim C
  have hC : ∀ w ∈ Bw W, ∀ d ∈ Bx R, ∀ I J, ∑ a, Ψ a (w, I) * Ψ a (w + d, J) =
      inner ℝ (ψ (x + dsp n w) I) (ψ (x + dsp n w + dsp n d) J) := by
    intro w hw d hd I J
    by_cases hwd : w + d ∈ Bw W
    · simp only [hΨ, if_pos hw, if_pos hwd]
      have : x + dsp n (w + d) = x + dsp n w + dsp n d := by rw [dsp_add', add_assoc]
      rw [this]
      rw [← b.sum_inner_mul_inner (ψ (x + dsp n w) I) (ψ (x + dsp n w + dsp n d) J)]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [real_inner_comm (b a)]
    · have h0 := hψ (x + dsp n w + dsp n d) J (not_inQ_of n W R hn x w d hw hd hwd)
      simp only [hΨ, if_neg hwd, mul_zero, Finset.sum_const_zero, h0, inner_zero_right]
  -- (E2)
  have swap4 : ∀ (S : Finset ZP) (F : Fin (Module.finrank ℝ V) → Fin 3 → Fin 3 → ZP → ℝ),
      ∑ a, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ S, F a I J d =
        ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ S, ∑ a, F a I J d := by
    intro S F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [Finset.sum_comm]
  have E2 : qflat R m ψ = ∑ a, kernelForm m (Ψ a) := by
    have h1 : ∀ a, kernelForm m (Ψ a) = ∑ w ∈ Bw W, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
        m I J d * Ψ a (w, I) * Ψ a (w + d, J) := by
      intro a
      unfold kernelForm
      rw [finsum_eq_sum_of_support_subset _ (s := Bw W)]
      · refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl
          (fun J _ => ?_)))
        rw [finsum_eq_sum_of_support_subset _ (s := Bx R)]
        intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        by_contra h
        exact hd (by rw [kernel_support_bx hm I J d h]; simp)
      · intro w hw
        simp only [Function.mem_support, ne_eq] at hw
        by_contra h
        have h : w ∉ Bw W := by simpa using h
        apply hw
        refine Finset.sum_eq_zero (fun I _ => Finset.sum_eq_zero (fun J _ => ?_))
        have : Ψ a (w, I) = 0 := by rw [hΨ, if_neg h]
        simp [this]
    have h2 : qflat R m ψ = ∑ z : Site n, (if inQ n W x z then
        ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, m I J d * inner ℝ (ψ z I) (ψ (z + dsp n d) J) else 0) := by
      unfold qflat
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases h : inQ n W x z
      · rw [if_pos h]
      · rw [if_neg h]; simp [hψ z _ h]
    rw [h2, sum_Qz n W hn' x (fun z => ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
      m I J d * inner ℝ (ψ z I) (ψ (z + dsp n d) J))]
    simp only [h1]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [swap4]
    refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => Finset.sum_congr rfl
      (fun d hd => ?_)))
    rw [← hC w hw d hd I J, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  have hell := fun a => (hm.elliptic (Ψ a))
  constructor
  · rw [E1, E2, Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => (hell a).1)
  · rw [E1, E2, Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => (hell a).2)

end Cov
end Lat3
end UVLean
