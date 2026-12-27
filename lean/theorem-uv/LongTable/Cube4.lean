/- Reply 16, Step C (part 1): the interpolation operators `Aop`, the extension `Ext`,
   `Ext ψ = ψ` on the 1-skeleton, and the difference formulas. No `sorry`. -/
import LongTable.Cube3

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section

/-- linear interpolation weights: `σ = true` is the corner `N`, `σ = false` the corner `0` -/
def ell (N : ℕ) (σ : Bool) (t : ℤ) : ℝ := if σ then (t : ℝ) / N else 1 - (t : ℝ) / N
def crn (N : ℕ) (σ : Bool) : ℤ := if σ then (N : ℤ) else 0

/-- interpolation in the coordinate `i` between the two faces `x_i = 0` and `x_i = N` -/
def Aop (N : ℕ) (i : Fin 3) (f : Site → ℝ) : Site → ℝ :=
  fun x => ∑ σ : Bool, ell N σ (x i) * f (Function.update x i (crn N σ))

theorem ell_corner {N : ℕ} (hN : 1 ≤ N) (σ σ0 : Bool) :
    ell N σ (crn N σ0) = if σ = σ0 then 1 else 0 := by
  have : (N : ℝ) ≠ 0 := by positivity
  cases σ <;> cases σ0 <;> simp [ell, crn, this]

theorem Aop_corner {N : ℕ} (hN : 1 ≤ N) (i : Fin 3) (f : Site → ℝ) (x : Site) {σ0 : Bool}
    (hx : x i = crn N σ0) : Aop N i f x = f x := by
  have h : Function.update x i (crn N σ0) = x := by rw [← hx]; exact Function.update_eq_self _ _
  unfold Aop
  rw [hx]
  cases σ0 <;> simp [ell_corner hN, h]

theorem update_comm' {i j : Fin 3} (h : i ≠ j) (x : Site) (a b : ℤ) :
    Function.update (Function.update x i a) j b = Function.update (Function.update x j b) i a :=
  Function.update_comm h _ _ _

theorem Aop_comm {N : ℕ} {i j : Fin 3} (h : i ≠ j) (f : Site → ℝ) :
    Aop N i (Aop N j f) = Aop N j (Aop N i f) := by
  funext x
  unfold Aop
  have h1 : ∀ σ : Bool, (Function.update x i (crn N σ)) j = x j := fun σ => Function.update_of_ne h.symm _ _
  have h2 : ∀ σ : Bool, (Function.update x j (crn N σ)) i = x i := fun σ => Function.update_of_ne h _ _
  simp only [h1, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun σ' _ => ?_))
  rw [update_comm' h]; ring

theorem update_add_e {i ν : Fin 3} (h : i ≠ ν) (s : Site) (c : ℤ) :
    Function.update (s + e ν) i c = Function.update s i c + e ν := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [e, Pi.single_apply, h]
  · simp [Function.update_of_ne hj, e, Pi.single_apply]

theorem Dw_Aop_ne {N : ℕ} {i ν : Fin 3} (h : i ≠ ν) (f : Site → ℝ) :
    Dw N ν (Aop N i f) = Aop N i (Dw N ν f) := by
  funext s
  have hs : (s + e ν) i = s i := e_ne h s
  have hu : ∀ σ : Bool, (Function.update s i (crn N σ)) ν = s ν := fun σ => Function.update_of_ne h.symm _ _
  by_cases w : (0 ≤ s ν ∧ s ν < N)
  · simp only [Dw, if_pos w, Aop, hs, hu, update_add_e h, Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    ring
  · simp [Dw, w, Aop, hu]

/-- the difference quotient across the cell in direction `ν` -/
def Dl (N : ℕ) (ν : Fin 3) (f : Site → ℝ) : Site → ℝ :=
  fun s => ((f (Function.update s ν (N : ℤ)) - f (Function.update s ν 0)) / N)

theorem Dw_Aop_self {N : ℕ} (hN : 1 ≤ N) (ν : Fin 3) (f : Site → ℝ) (s : Site)
    (w : 0 ≤ s ν ∧ s ν < N) : Dw N ν (Aop N ν f) s = Dl N ν f s := by
  have hu : ∀ c : ℤ, Function.update (s + e ν) ν c = Function.update s ν c := by
    intro c; funext j
    by_cases hj : j = ν
    · subst hj; simp
    · simp [Function.update_of_ne hj, e, Pi.single_apply, hj]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [Dw, if_pos w, Aop, hu, e_self, Dl, Fintype.sum_bool, ell, crn]
  simp only [if_true, if_false, Bool.false_eq_true]
  push_cast
  field_simp
  ring


theorem sum_le_fsum_inj {ι : Type*} (I : Finset ι) (φ : ι → Site) (hinj : Set.InjOn φ I)
    (h : Site → ℝ) (hnn : ∀ s, 0 ≤ h s) (hfs : FS h) : ∑ i ∈ I, h (φ i) ≤ ∑ᶠ s, h s := by
  classical
  rw [← Finset.sum_image (f := h) (g := φ) (s := I) (fun x hx y hy hxy => hinj hx hy hxy)]
  rw [finsum_eq_sum_of_support_subset h (s := I.image φ ∪ hfs.toFinset) (fun s hs => by
      rw [Finset.mem_coe, Finset.mem_union]; right; exact (Set.Finite.mem_toFinset hfs).mpr hs)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun s _ _ => hnn s)

theorem Dl_Aop {N : ℕ} {i ν : Fin 3} (h : i ≠ ν) (f : Site → ℝ) :
    Dl N ν (Aop N i f) = Aop N i (Dl N ν f) := by
  funext s
  have hs1 : (Function.update s ν (N : ℤ)) i = s i := Function.update_of_ne h _ _
  have hs2 : (Function.update s ν (0 : ℤ)) i = s i := Function.update_of_ne h _ _
  have hu : ∀ σ : Bool, (Function.update s i (crn N σ)) ν = s ν := fun σ => Function.update_of_ne h.symm _ _
  have c1 : ∀ σ : Bool, Function.update (Function.update s ν (N : ℤ)) i (crn N σ) =
      Function.update (Function.update s i (crn N σ)) ν (N : ℤ) := fun σ => Function.update_comm h.symm _ _ _
  have c2 : ∀ σ : Bool, Function.update (Function.update s ν (0 : ℤ)) i (crn N σ) =
      Function.update (Function.update s i (crn N σ)) ν (0 : ℤ) := fun σ => Function.update_comm h.symm _ _ _
  simp only [Dl, Aop, hs1, hs2, c1, c2]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  ring

theorem Aop_congr_win {N : ℕ} {i ν : Fin 3} (h : i ≠ ν) {f g : Site → ℝ} {s : Site}
    (w : 0 ≤ s ν ∧ s ν < (N : ℤ)) (hfg : ∀ y : Site, (0 ≤ y ν ∧ y ν < (N : ℤ)) → f y = g y) :
    Aop N i f s = Aop N i g s := by
  unfold Aop
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [hfg]
  rw [Function.update_of_ne h.symm]; exact w

/-- the extension, in the cyclic form attached to the direction `ν` -/
def ExtC (N : ℕ) (ν : Fin 3) (ψ : Site → ℝ) : Site → ℝ := fun x =>
  Aop N (ν + 1) (Aop N (ν + 2) ψ) x + Aop N (ν + 2) (Aop N ν ψ) x + Aop N ν (Aop N (ν + 1) ψ) x
    - 2 * Aop N ν (Aop N (ν + 1) (Aop N (ν + 2) ψ)) x

theorem f3a : ∀ ν : Fin 3, ν ≠ ν + 1 := by decide
theorem f3b : ∀ ν : Fin 3, ν ≠ ν + 2 := by decide
theorem f3c : ∀ ν : Fin 3, ν + 1 ≠ ν + 2 := by decide
theorem f3d : ∀ ν : Fin 3, ν + 1 + 1 = ν + 2 := by decide
theorem f3e : ∀ ν : Fin 3, ν + 1 + 2 = ν := by decide

theorem ExtC_succ {N : ℕ} (ν : Fin 3) (ψ : Site → ℝ) : ExtC N (ν + 1) ψ = ExtC N ν ψ := by
  funext x
  have hc1 : Aop N (ν + 2) (Aop N ν ψ) = Aop N ν (Aop N (ν + 2) ψ) := Aop_comm (f3b ν).symm ψ
  have hc2 : Aop N (ν + 1) (Aop N ν (Aop N (ν + 2) ψ)) = Aop N ν (Aop N (ν + 1) (Aop N (ν + 2) ψ)) :=
    Aop_comm (f3a ν).symm _
  unfold ExtC
  rw [f3d, f3e, hc1, hc2]
  ring

theorem ExtC_indep {N : ℕ} (ν : Fin 3) (ψ : Site → ℝ) : ExtC N ν ψ = ExtC N 0 ψ := by
  have h1 : ExtC N 1 ψ = ExtC N 0 ψ := ExtC_succ 0 ψ
  have h2 : ExtC N 2 ψ = ExtC N 1 ψ := ExtC_succ 1 ψ
  fin_cases ν
  · rfl
  · exact h1
  · exact h2.trans h1

theorem ExtC_S {N : ℕ} (hN : 1 ≤ N) (ν : Fin 3) (ψ : Site → ℝ) (x : Site) {σ1 σ2 : Bool}
    (h1 : x (ν + 1) = crn N σ1) (h2 : x (ν + 2) = crn N σ2) : ExtC N ν ψ x = ψ x := by
  unfold ExtC
  have e1 : Aop N (ν + 1) (Aop N (ν + 2) ψ) x = ψ x := by
    rw [Aop_corner hN _ _ x h1, Aop_corner hN _ _ x h2]
  have e2 : Aop N (ν + 2) (Aop N ν ψ) x = Aop N ν ψ x := Aop_corner hN _ _ x h2
  have e3 : Aop N ν (Aop N (ν + 1) ψ) x = Aop N ν ψ x := by
    rw [Aop_comm (f3a ν), Aop_corner hN _ _ x h1]
  have e4 : Aop N ν (Aop N (ν + 1) (Aop N (ν + 2) ψ)) x = Aop N ν ψ x := by
    rw [Aop_comm (f3a ν), Aop_corner hN _ _ x h1, Aop_comm (f3b ν), Aop_corner hN _ _ x h2]
  rw [e1, e2, e3, e4]; ring

theorem Dw_ExtC {N : ℕ} (hN : 1 ≤ N) (ν : Fin 3) (ψ : Site → ℝ) (s : Site) (w : 0 ≤ s ν ∧ s ν < N) :
    Dw N ν (ExtC N ν ψ) s =
      Aop N (ν + 1) (Aop N (ν + 2) (Dw N ν ψ)) s + Aop N (ν + 2) (Dl N ν ψ) s
        + Aop N (ν + 1) (Dl N ν ψ) s - 2 * Aop N (ν + 1) (Aop N (ν + 2) (Dl N ν ψ)) s := by
  have t1 : Dw N ν (Aop N (ν + 1) (Aop N (ν + 2) ψ)) s = Aop N (ν + 1) (Aop N (ν + 2) (Dw N ν ψ)) s := by
    rw [Dw_Aop_ne (f3a ν).symm, Dw_Aop_ne (f3b ν).symm]
  have t2 : Dw N ν (Aop N (ν + 2) (Aop N ν ψ)) s = Aop N (ν + 2) (Dl N ν ψ) s := by
    rw [Dw_Aop_ne (f3b ν).symm]
    exact Aop_congr_win (f3b ν).symm w (fun y hy => Dw_Aop_self hN ν ψ y hy)
  have t3 : Dw N ν (Aop N ν (Aop N (ν + 1) ψ)) s = Aop N (ν + 1) (Dl N ν ψ) s := by
    rw [Dw_Aop_self hN ν _ s w, Dl_Aop (f3a ν).symm]
  have t4 : Dw N ν (Aop N ν (Aop N (ν + 1) (Aop N (ν + 2) ψ))) s =
      Aop N (ν + 1) (Aop N (ν + 2) (Dl N ν ψ)) s := by
    rw [Dw_Aop_self hN ν _ s w, Dl_Aop (f3a ν).symm, Dl_Aop (f3b ν).symm]
  have key : Dw N ν (ExtC N ν ψ) s =
      Dw N ν (Aop N (ν + 1) (Aop N (ν + 2) ψ)) s + Dw N ν (Aop N (ν + 2) (Aop N ν ψ)) s
      + Dw N ν (Aop N ν (Aop N (ν + 1) ψ)) s
      - 2 * Dw N ν (Aop N ν (Aop N (ν + 1) (Aop N (ν + 2) ψ))) s := by
    simp only [Dw, if_pos w, ExtC]; ring
  rw [key, t1, t2, t3, t4]


/-! ### weights, Jensen -/

theorem ell_nn {N : ℕ} {t : ℤ} (ht : 0 ≤ t ∧ t ≤ N) (σ : Bool) : 0 ≤ ell N σ t := by
  have h0 : (0 : ℝ) ≤ t := by exact_mod_cast ht.1
  have h1 : (t : ℝ) ≤ N := by exact_mod_cast ht.2
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  cases σ
  · simp only [ell, Bool.false_eq_true, ite_false]
    rcases eq_or_lt_of_le hN with h | h
    · rw [← h] at h1 ⊢; simp
    · rw [sub_nonneg, div_le_one h]; exact h1
  · simp only [ell, ite_true]; positivity

theorem ell_sum {N : ℕ} (hN : 1 ≤ N) (t : ℤ) : ell N true t + ell N false t = 1 := by
  simp [ell]

theorem ell_le {N : ℕ} (hN : 1 ≤ N) {t : ℤ} (ht : 0 ≤ t ∧ t ≤ N) (σ : Bool) : ell N σ t ≤ 1 := by
  have h1 := ell_sum hN t
  have h2 := ell_nn ht true
  have h3 := ell_nn ht false
  cases σ <;> linarith

theorem Aop_sq_le {N : ℕ} (hN : 1 ≤ N) (i : Fin 3) (f : Site → ℝ) (x : Site)
    (hx : 0 ≤ x i ∧ x i ≤ N) : (Aop N i f x) ^ 2 ≤ Aop N i (fun y => f y ^ 2) x := by
  unfold Aop
  simp only [Fintype.sum_bool]
  have h1 := ell_sum hN (x i)
  have h2 := ell_nn hx true
  have h3 := ell_nn hx false
  set a := f (Function.update x i (crn N true))
  set b := f (Function.update x i (crn N false))
  set w := ell N true (x i)
  set v := ell N false (x i)
  have hv : v = 1 - w := by linarith
  rw [hv] at h3 ⊢
  nlinarith [mul_nonneg (mul_nonneg h2 h3) (sq_nonneg (a - b))]

theorem Aop_mono {N : ℕ} (i : Fin 3) {f g : Site → ℝ} (x : Site) (hx : 0 ≤ x i ∧ x i ≤ N)
    (h : ∀ σ : Bool, f (Function.update x i (crn N σ)) ≤ g (Function.update x i (crn N σ))) :
    Aop N i f x ≤ Aop N i g x := by
  unfold Aop
  exact Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (h σ) (ell_nn hx σ))

theorem Aop_le_const {N : ℕ} (hN : 1 ≤ N) (i : Fin 3) {f : Site → ℝ} (x : Site) (hx : 0 ≤ x i ∧ x i ≤ N)
    {B : ℝ} (h : ∀ σ : Bool, f (Function.update x i (crn N σ)) ≤ B) : Aop N i f x ≤ B := by
  unfold Aop
  simp only [Fintype.sum_bool]
  have h1 := ell_sum hN (x i)
  have h2 := ell_nn hx true
  have h3 := ell_nn hx false
  have a1 := h true
  have a2 := h false
  have hB : ell N true (x i) * B + ell N false (x i) * B = B := by rw [← add_mul, h1, one_mul]
  linarith [mul_le_mul_of_nonneg_left a1 h2, mul_le_mul_of_nonneg_left a2 h3]

theorem Aop_le_sum {N : ℕ} (hN : 1 ≤ N) (i : Fin 3) {f : Site → ℝ} (hf : ∀ y, 0 ≤ f y) (x : Site)
    (hx : 0 ≤ x i ∧ x i ≤ N) :
    Aop N i f x ≤ ∑ σ : Bool, f (Function.update x i (crn N σ)) := by
  unfold Aop
  refine Finset.sum_le_sum (fun σ _ => ?_)
  calc _ ≤ 1 * f (Function.update x i (crn N σ)) :=
        mul_le_mul_of_nonneg_right (ell_le hN hx σ) (hf _)
    _ = _ := one_mul _

/-! ### the 1-skeleton -/

attribute [local instance] Classical.propDecidable

/-- the links of the 12 edges: base site `s`, direction `μ` -/
def OnEL (N : ℕ) (μ : Fin 3) (s : Site) : Prop :=
  0 ≤ s μ ∧ s μ < (N : ℤ) ∧ ∀ i, i ≠ μ → (s i = 0 ∨ s i = (N : ℤ))

theorem OnEL.vf {N : ℕ} {μ : Fin 3} {s : Site} (h : OnEL N μ s) : s ∈ Vf N := by
  rw [mem_Vf]
  intro i
  by_cases hi : i = μ
  · subst hi; exact ⟨h.1, h.2.1.le⟩
  · rcases h.2.2 i hi with h' | h' <;> rw [h'] <;> constructor <;> omega

/-- the sum of `Y_μ²` over the links of the edges in direction `μ` -/
def Es (N : ℕ) (Y : Fld) (μ : Fin 3) : ℝ := ∑ᶠ s, if OnEL N μ s then Y μ s ^ 2 else 0

theorem Es_fs (N : ℕ) (Y : Fld) (μ : Fin 3) : FS (fun s => if OnEL N μ s then Y μ s ^ 2 else 0) := by
  refine FS.of_sub (Vf N).finite_toSet (fun s hs => ?_)
  by_cases h : OnEL N μ s
  · exact_mod_cast h.vf
  · simp [h] at hs

theorem Es_nonneg (N : ℕ) (Y : Fld) (μ : Fin 3) : 0 ≤ Es N Y μ :=
  finsum_nonneg (fun s => by split_ifs <;> positivity)

def edgeF (N : ℕ) (Y : Fld) : ℝ := ∑ μ, Es N Y μ

theorem Es_add_le {N : ℕ} (Y : Fld) {a b : Fin 3} (h : a ≠ b) : Es N Y a + Es N Y b ≤ edgeF N Y := by
  unfold edgeF
  rw [← Finset.sum_pair h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun μ _ _ => Es_nonneg N Y μ)

/-- telescoping along one edge direction -/
theorem edge_tele {N : ℕ} {ψ : Site → ℝ} {Y : Fld} {μ : Fin 3}
    (hE : ∀ s, OnEL N μ s → ψ (s + e μ) - ψ s = Y μ s) (p : Site)
    (hp : ∀ i, i ≠ μ → (p i = 0 ∨ p i = (N : ℤ))) :
    ∀ L : ℕ, L ≤ N → ψ (Function.update p μ (L : ℤ)) - ψ (Function.update p μ 0) =
      ∑ j ∈ range L, Y μ (Function.update p μ (j : ℤ)) := by
  intro L
  induction L with
  | zero => intro _; simp
  | succ L ih =>
    intro hL
    have hon : OnEL N μ (Function.update p μ (L : ℤ)) := by
      refine ⟨by simp, by simp; omega, fun i hi => ?_⟩
      rw [Function.update_of_ne hi]; exact hp i hi
    have h1 := hE _ hon
    have h2 : Function.update p μ (L : ℤ) + e μ = Function.update p μ ((L + 1 : ℕ) : ℤ) := by
      funext i
      by_cases hi : i = μ
      · subst hi; simp [e]
      · simp [Function.update_of_ne hi, e, Pi.single_apply, hi]
    rw [h2] at h1
    rw [Finset.sum_range_succ, ← ih (by omega), ← h1]; ring

theorem seg_sq {N : ℕ} {ψ : Site → ℝ} {Y : Fld} {μ : Fin 3}
    (hE : ∀ s, OnEL N μ s → ψ (s + e μ) - ψ s = Y μ s) (p : Site)
    (hp : ∀ i, i ≠ μ → (p i = 0 ∨ p i = (N : ℤ))) {L : ℕ} (hL : L ≤ N) :
    (ψ (Function.update p μ (L : ℤ)) - ψ (Function.update p μ 0)) ^ 2 ≤ N * Es N Y μ := by
  rw [edge_tele hE p hp L hL]
  have hcs := sq_sum_le_card_mul_sum_sq (s := range L) (f := fun j => Y μ (Function.update p μ (j : ℤ)))
  rw [Finset.card_range] at hcs
  have hsum : ∑ j ∈ range L, Y μ (Function.update p μ (j : ℤ)) ^ 2 ≤ Es N Y μ := by
    have h1 : ∑ j ∈ range L, Y μ (Function.update p μ (j : ℤ)) ^ 2 =
        ∑ j ∈ range L, (fun s => if OnEL N μ s then Y μ s ^ 2 else 0) (Function.update p μ (j : ℤ)) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hon : OnEL N μ (Function.update p μ (j : ℤ)) := by
        have := Finset.mem_range.mp hj
        refine ⟨by simp, by simp; omega, fun i hi => ?_⟩
        rw [Function.update_of_ne hi]; exact hp i hi
      simp [hon]
    rw [h1]
    refine (sum_le_fsum_inj (range L) (fun j : ℕ => Function.update p μ (j : ℤ)) ?_ _
      (fun s => by split_ifs <;> positivity) (Es_fs N Y μ))
    intro a _ b _ hab
    have := congrFun hab μ
    simpa using this
  have hLN : (L : ℝ) ≤ N := by exact_mod_cast hL
  have hE0 := Es_nonneg N Y μ
  calc _ ≤ (L : ℝ) * ∑ j ∈ range L, Y μ (Function.update p μ (j : ℤ)) ^ 2 := hcs
    _ ≤ (L : ℝ) * Es N Y μ := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ ≤ N * Es N Y μ := mul_le_mul_of_nonneg_right hLN hE0


theorem fin3_cover : ∀ a b c i : Fin 3, a ≠ b → a ≠ c → b ≠ c → i ≠ b → i = a ∨ i = c := by decide

theorem pair_sq {N : ℕ} {ψ : Site → ℝ} {Y : Fld}
    (hE : ∀ μ s, OnEL N μ s → ψ (s + e μ) - ψ s = Y μ s) {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (y : Site)
    (hyc : y c = 0 ∨ y c = (N : ℤ)) (hyb : 0 ≤ y b ∧ y b ≤ N) :
    (ψ (Function.update y a (N : ℤ)) - ψ (Function.update y a 0)) ^ 2 ≤ 6 * N * edgeF N Y := by
  set z := Function.update y a (N : ℤ) with hz
  set q := Function.update y a (0 : ℤ) with hq
  set r1 := Function.update z b (0 : ℤ) with hr1
  set r2 := Function.update q b (0 : ℤ) with hr2
  have hzb : z b = y b := Function.update_of_ne hab.symm _ _
  have hqb : q b = y b := Function.update_of_ne hab.symm _ _
  have hzc : z c = y c := Function.update_of_ne hac.symm _ _
  have hqc : q c = y c := Function.update_of_ne hac.symm _ _
  have hL : (y b).toNat ≤ N := by omega
  have hLz : Function.update z b (((y b).toNat : ℕ) : ℤ) = z := by
    have : (((y b).toNat : ℕ) : ℤ) = y b := Int.toNat_of_nonneg hyb.1
    rw [this, ← hzb]; exact Function.update_eq_self _ _
  have hLq : Function.update q b (((y b).toNat : ℕ) : ℤ) = q := by
    have : (((y b).toNat : ℕ) : ℤ) = y b := Int.toNat_of_nonneg hyb.1
    rw [this, ← hqb]; exact Function.update_eq_self _ _
  -- segment 1: along `b` at `a = N`
  have s1 := seg_sq (fun s h => hE b s h) z (fun i hi => by
    rcases fin3_cover a b c i hab hac hbc hi with h | h
    · right; rw [h]; simp [hz]
    · rw [h, hzc]; exact hyc) hL
  rw [hLz] at s1
  -- segment 2: along `a` at `b = 0`
  have hr1a : r1 a = N := by rw [hr1, Function.update_of_ne hab]; simp [hz]
  have hr1c : r1 c = y c := by rw [hr1, Function.update_of_ne hbc.symm]; exact hzc
  have hu2 : Function.update r1 a (N : ℤ) = r1 := by
    funext i
    by_cases h : i = a
    · subst h; simp [hr1a]
    · simp [Function.update_of_ne h]
  have s2 := seg_sq (fun s h => hE a s h) r1 (fun i hi => by
    rcases fin3_cover b a c i hab.symm hbc (hac) hi with h | h
    · left; rw [h]; simp [hr1]
    · rw [h, hr1c]; exact hyc) (le_refl N)
  rw [hu2] at s2
  -- segment 3: along `b` at `a = 0`
  have s3 := seg_sq (fun s h => hE b s h) q (fun i hi => by
    rcases fin3_cover a b c i hab hac hbc hi with h | h
    · left; rw [h]; simp [hq]
    · rw [h, hqc]; exact hyc) hL
  rw [hLq] at s3
  have hr : Function.update r1 a (0 : ℤ) = r2 := by
    rw [hr1, hr2, hz, hq]
    funext i
    by_cases h1 : i = a
    · subst h1; simp [Function.update_of_ne hab]
    · by_cases h2 : i = b
      · subst h2; simp [Function.update_of_ne hab.symm]
      · simp [Function.update_of_ne h1, Function.update_of_ne h2]
  rw [hr] at s2
  have hEa := Es_nonneg N Y a
  have hEb := Es_nonneg N Y b
  have hab' := Es_add_le (N := N) Y hab
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hsplit : ψ z - ψ q = (ψ z - ψ r1) + (ψ r1 - ψ r2) + (ψ r2 - ψ q) := by ring
  have hcs : (ψ z - ψ q) ^ 2 ≤ 3 * ((ψ z - ψ r1) ^ 2 + (ψ r1 - ψ r2) ^ 2 + (ψ r2 - ψ q) ^ 2) := by
    rw [hsplit]
    nlinarith [sq_nonneg ((ψ z - ψ r1) - (ψ r1 - ψ r2)), sq_nonneg ((ψ r1 - ψ r2) - (ψ r2 - ψ q)),
      sq_nonneg ((ψ z - ψ r1) - (ψ r2 - ψ q))]
  have s1' : (ψ z - ψ r1) ^ 2 ≤ N * Es N Y b := s1
  have s3' : (ψ r2 - ψ q) ^ 2 ≤ N * Es N Y b := by
    have := s3; rw [← hr2] at this; nlinarith [this]
  nlinarith [mul_nonneg hN0 hEa, mul_nonneg hN0 hEb, mul_le_mul_of_nonneg_left hab' hN0]


/-- the four edge links over a window site `s` (direction `ν`) -/
def M1 (N : ℕ) (Y : Fld) (ν : Fin 3) (s : Site) : ℝ :=
  ∑ σ : Bool, ∑ σ' : Bool,
    Y ν (Function.update (Function.update s (ν + 1) (crn N σ)) (ν + 2) (crn N σ')) ^ 2

theorem f3f : ∀ ν i : Fin 3, i ≠ ν → i ≠ ν + 2 → i = ν + 1 := by decide
theorem f3g : ∀ ν i : Fin 3, i ≠ ν → i ≠ ν + 1 → i = ν + 2 := by decide

theorem crn_corner (N : ℕ) (σ : Bool) : crn N σ = 0 ∨ crn N σ = (N : ℤ) := by
  cases σ <;> simp [crn]

theorem crn_range (N : ℕ) (σ : Bool) : 0 ≤ crn N σ ∧ crn N σ ≤ (N : ℤ) := by
  cases σ <;> simp [crn]

theorem Dl_sq {N : ℕ} (hN : 1 ≤ N) {ψ : Site → ℝ} {Y : Fld}
    (hE : ∀ μ s, OnEL N μ s → ψ (s + e μ) - ψ s = Y μ s) {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (y : Site)
    (hyc : y c = 0 ∨ y c = (N : ℤ)) (hyb : 0 ≤ y b ∧ y b ≤ N) :
    (Dl N a ψ y) ^ 2 ≤ 6 * edgeF N Y / N := by
  have h := pair_sq hE hab hac hbc y hyc hyb
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold Dl
  rw [div_pow, div_le_div_iff₀ (by positivity) hN0]
  have : (0 : ℝ) ≤ (N : ℝ) := hN0.le
  nlinarith [h, mul_le_mul_of_nonneg_right h this]

theorem pw_bound {N : ℕ} (hN : 1 ≤ N) {ψ : Site → ℝ} {Y : Fld}
    (hE : ∀ μ s, OnEL N μ s → ψ (s + e μ) - ψ s = Y μ s) (ν : Fin 3) (s : Site)
    (hs : s ∈ Vf N) (w : 0 ≤ s ν ∧ s ν < N) :
    (Dw N ν (ExtC N ν ψ) s) ^ 2 ≤ 4 * M1 N Y ν s + 24 * (6 * edgeF N Y / N) := by
  rw [Dw_ExtC hN ν ψ s w]
  have hs' := mem_Vf.mp hs
  have c1 := hs' (ν + 1)
  have c2 := hs' (ν + 2)
  set B := 6 * edgeF N Y / N with hB
  have u1 : ∀ y : Site, y ∈ Vf N → ∀ σ : Bool, ∀ i : Fin 3, i ≠ ν + 1 →
      Function.update y (ν + 1) (crn N σ) i = y i := fun y _ σ i hi => Function.update_of_ne hi _ _
  -- the term T1
  have hd : ∀ y : Site, OnEL N ν y → (Dw N ν ψ y) ^ 2 = Y ν y ^ 2 := by
    intro y hy
    have : Dw N ν ψ y = Y ν y := by
      simp only [Dw, if_pos (And.intro hy.1 hy.2.1)]; exact hE ν y hy
    rw [this]
  have hT1 : (Aop N (ν + 1) (Aop N (ν + 2) (Dw N ν ψ)) s) ^ 2 ≤ M1 N Y ν s := by
    have j1 := Aop_sq_le hN (ν + 1) (Aop N (ν + 2) (Dw N ν ψ)) s c1
    have j2 : Aop N (ν + 1) (fun y => (Aop N (ν + 2) (Dw N ν ψ) y) ^ 2) s ≤
        Aop N (ν + 1) (Aop N (ν + 2) (fun y => (Dw N ν ψ y) ^ 2)) s := by
      refine Aop_mono (ν + 1) s c1 (fun σ => ?_)
      refine Aop_sq_le hN (ν + 2) _ _ ?_
      rw [Function.update_of_ne (f3c ν).symm]; exact c2
    have j3 : Aop N (ν + 1) (Aop N (ν + 2) (fun y => (Dw N ν ψ y) ^ 2)) s ≤
        Aop N (ν + 1) (fun y => ∑ σ' : Bool, (Dw N ν ψ (Function.update y (ν + 2) (crn N σ'))) ^ 2) s := by
      refine Aop_mono (ν + 1) s c1 (fun σ => ?_)
      refine Aop_le_sum hN (ν + 2) (fun y => sq_nonneg _) _ ?_
      rw [Function.update_of_ne (f3c ν).symm]; exact c2
    have j4 : Aop N (ν + 1) (fun y => ∑ σ' : Bool, (Dw N ν ψ (Function.update y (ν + 2) (crn N σ'))) ^ 2) s ≤
        ∑ σ : Bool, ∑ σ' : Bool, (Dw N ν ψ (Function.update (Function.update s (ν + 1) (crn N σ)) (ν + 2) (crn N σ'))) ^ 2 :=
      Aop_le_sum hN (ν + 1) (fun y => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) s c1
    have j5 : ∑ σ : Bool, ∑ σ' : Bool, (Dw N ν ψ (Function.update (Function.update s (ν + 1) (crn N σ)) (ν + 2) (crn N σ'))) ^ 2 = M1 N Y ν s := by
      unfold M1
      refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun σ' _ => ?_))
      apply hd
      refine ⟨?_, ?_, fun i hi => ?_⟩
      · rw [Function.update_of_ne (f3b ν), Function.update_of_ne (f3a ν)]; exact w.1
      · rw [Function.update_of_ne (f3b ν), Function.update_of_ne (f3a ν)]; exact w.2
      · by_cases h1 : i = ν + 2
        · subst h1; simp [crn_corner]
        · rw [Function.update_of_ne h1]
          have h2 : i = ν + 1 := f3f ν i hi h1
          subst h2; simp [crn_corner]
    linarith
  -- the terms T2, T3, T4
  have hDl2 : ∀ y : Site, y (ν + 2) = 0 ∨ y (ν + 2) = (N : ℤ) → 0 ≤ y (ν + 1) ∧ y (ν + 1) ≤ N →
      (Dl N ν ψ y) ^ 2 ≤ B := fun y h1 h2 => Dl_sq hN hE (f3a ν) (f3b ν) (f3c ν) y h1 h2
  have hDl3 : ∀ y : Site, y (ν + 1) = 0 ∨ y (ν + 1) = (N : ℤ) → 0 ≤ y (ν + 2) ∧ y (ν + 2) ≤ N →
      (Dl N ν ψ y) ^ 2 ≤ B := fun y h1 h2 => Dl_sq hN hE (f3b ν) (f3a ν) (f3c ν).symm y h1 h2
  have hT2 : (Aop N (ν + 2) (Dl N ν ψ) s) ^ 2 ≤ B := by
    refine le_trans (Aop_sq_le hN (ν + 2) _ s c2) (Aop_le_const hN (ν + 2) s c2 (fun σ => ?_))
    refine hDl2 _ ?_ ?_
    · simp [crn_corner]
    · rw [Function.update_of_ne (f3c ν)]; exact c1
  have hT3 : (Aop N (ν + 1) (Dl N ν ψ) s) ^ 2 ≤ B := by
    refine le_trans (Aop_sq_le hN (ν + 1) _ s c1) (Aop_le_const hN (ν + 1) s c1 (fun σ => ?_))
    refine hDl3 _ ?_ ?_
    · simp [crn_corner]
    · rw [Function.update_of_ne (f3c ν).symm]; exact c2
  have hT4 : (Aop N (ν + 1) (Aop N (ν + 2) (Dl N ν ψ)) s) ^ 2 ≤ B := by
    have j1 := Aop_sq_le hN (ν + 1) (Aop N (ν + 2) (Dl N ν ψ)) s c1
    have j2 : Aop N (ν + 1) (fun y => (Aop N (ν + 2) (Dl N ν ψ) y) ^ 2) s ≤ B := by
      refine Aop_le_const hN (ν + 1) s c1 (fun σ => ?_)
      have c2' : 0 ≤ (Function.update s (ν + 1) (crn N σ)) (ν + 2) ∧
          (Function.update s (ν + 1) (crn N σ)) (ν + 2) ≤ N := by
        rw [Function.update_of_ne (f3c ν).symm]; exact c2
      refine le_trans (Aop_sq_le hN (ν + 2) _ _ c2') (Aop_le_const hN (ν + 2) _ c2' (fun σ' => ?_))
      refine hDl3 _ ?_ ?_
      · rw [Function.update_of_ne (f3c ν)]; simp [crn_corner]
      · simp [crn_range]
    linarith
  have hM1 : 0 ≤ M1 N Y ν s := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  set T1 := Aop N (ν + 1) (Aop N (ν + 2) (Dw N ν ψ)) s
  set T2 := Aop N (ν + 2) (Dl N ν ψ) s
  set T3 := Aop N (ν + 1) (Dl N ν ψ) s
  set T4 := Aop N (ν + 1) (Aop N (ν + 2) (Dl N ν ψ)) s
  nlinarith [sq_nonneg (T1 - T2), sq_nonneg (T1 - T3), sq_nonneg (T2 - T3), sq_nonneg (T1 + 2 * T4),
    sq_nonneg (T2 + 2 * T4), sq_nonneg (T3 + 2 * T4), sq_nonneg (T1 + T2 + T3 + 2 * T4)]


/-! ### sums over the cell -/

theorem fin3_all : ∀ γ α β i : Fin 3, γ ≠ α → γ ≠ β → α ≠ β → i = γ ∨ i = α ∨ i = β := by decide

theorem pt_eq_of {N : ℕ} {γ α β : Fin 3} (hγα : γ ≠ α) (hγβ : γ ≠ β) (hαβ : α ≠ β) (s : Site)
    (hk : 0 ≤ s γ) (ha : 0 ≤ s α) (hb : 0 ≤ s β) :
    pt N γ α β true true (s γ).toNat (s α).toNat (s β).toNat = s := by
  funext i
  rcases fin3_all γ α β i hγα hγβ hαβ with h | h | h
  · subst h; rw [pt_γ hγα hγβ]; simpa using hk
  · subst h; rw [pt_α hγα hαβ]; simpa [cc] using ha
  · subst h; rw [pt_β hγβ hαβ]; simpa [cc] using hb

theorem fsum_pt {N : ℕ} {γ α β : Fin 3} (hγα : γ ≠ α) (hγβ : γ ≠ β) (hαβ : α ≠ β)
    (F : Site → ℝ) (hF : ∀ s, F s ≠ 0 → s ∈ Vf N ∧ s γ < N) :
    ∑ᶠ s, F s = ∑ k ∈ range N, ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1),
      F (pt N γ α β true true k a b) := by
  classical
  set φ : ℕ × ℕ × ℕ → Site := fun x => pt N γ α β true true x.1 x.2.1 x.2.2 with hφ
  have hinj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨h1, h2, h3⟩ := pt_inj hγα hγβ hαβ true true hxy
    ext <;> simp [h1, h2, h3]
  set I : Finset (ℕ × ℕ × ℕ) := range N ×ˢ (range (N + 1) ×ˢ range (N + 1)) with hI
  have e1 : ∑ k ∈ range N, ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1),
      F (pt N γ α β true true k a b) = ∑ x ∈ I, F (φ x) := by
    rw [hI, Finset.sum_product]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_product]
  rw [e1, ← Finset.sum_image (f := F) (g := φ) (s := I) (fun x _ y _ hxy => hinj hxy)]
  refine finsum_eq_sum_of_support_subset F (fun s hs => ?_)
  obtain ⟨hv, hk⟩ := hF s hs
  have hv' := mem_Vf.mp hv
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨((s γ).toNat, (s α).toNat, (s β).toNat), ?_, pt_eq_of hγα hγβ hαβ s (hv' γ).1 (hv' α).1 (hv' β).1⟩
  rw [hI, Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_range]
  dsimp only
  have := hv' γ; have := hv' α; have := hv' β; omega

theorem fsum_face {N : ℕ} {γ α β : Fin 3} (hγα : γ ≠ α) (hγβ : γ ≠ β) (hαβ : α ≠ β) (σ : Bool)
    (F : Site → ℝ) (hF : ∀ s, F s ≠ 0 → s ∈ Vf N ∧ s γ < N ∧ s α = crn N σ) :
    ∑ᶠ s, F s = ∑ k ∈ range N, ∑ b ∈ range (N + 1), F (pt N γ α β (!σ) true k 0 b) := by
  classical
  set φ : ℕ × ℕ → Site := fun x => pt N γ α β (!σ) true x.1 0 x.2 with hφ
  have hinj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨h1, h2, h3⟩ := pt_inj hγα hγβ hαβ (!σ) true hxy
    ext <;> simp [h1, h3]
  set I : Finset (ℕ × ℕ) := range N ×ˢ range (N + 1) with hI
  have e1 : ∑ k ∈ range N, ∑ b ∈ range (N + 1), F (pt N γ α β (!σ) true k 0 b) = ∑ x ∈ I, F (φ x) := by
    rw [hI, Finset.sum_product]
  rw [e1, ← Finset.sum_image (f := F) (g := φ) (s := I) (fun x _ y _ hxy => hinj hxy)]
  refine finsum_eq_sum_of_support_subset F (fun s hs => ?_)
  obtain ⟨hv, hk, hα⟩ := hF s hs
  have hv' := mem_Vf.mp hv
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨((s γ).toNat, (s β).toNat), ?_, ?_⟩
  · rw [hI, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have := hv' γ; have := hv' β; omega
  · have hs0 : pt N γ α β (!σ) true (s γ).toNat 0 (s β).toNat = s := by
      funext i
      rcases fin3_all γ α β i hγα hγβ hαβ with h | h | h
      · rw [h, pt_γ hγα hγβ]; simpa using (hv' γ).1
      · rw [h, pt_α hγα hαβ, hα]; cases σ <;> simp [cc, crn]
      · rw [h, pt_β hγβ hαβ]; simpa [cc] using (hv' β).1
    exact hs0


theorem pt_edge_onEL {N : ℕ} (ν : Fin 3) (σ σ' : Bool) {k : ℕ} (hk : k < N) :
    OnEL N ν (pt N ν (ν + 1) (ν + 2) σ σ' k 0 0) := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [pt_γ (f3a ν) (f3b ν)]; simp
  · rw [pt_γ (f3a ν) (f3b ν)]; exact_mod_cast hk
  · rcases fin3_all ν (ν + 1) (ν + 2) i (f3a ν) (f3b ν) (f3c ν) with h | h | h
    · exact absurd h hi
    · rw [h, pt_α (f3a ν) (f3c ν)]; cases σ <;> simp [cc]
    · rw [h, pt_β (f3b ν) (f3c ν)]; cases σ' <;> simp [cc]

theorem edge_pts_sum {N : ℕ} (Y : Fld) (ν : Fin 3) :
    ∑ k ∈ range N, ∑ σ : Bool, ∑ σ' : Bool, Y ν (pt N ν (ν + 1) (ν + 2) σ σ' k 0 0) ^ 2 ≤ Es N Y ν := by
  set φ : ℕ × Bool × Bool → Site := fun x => pt N ν (ν + 1) (ν + 2) x.2.1 x.2.2 x.1 0 0 with hφ
  set I : Finset (ℕ × Bool × Bool) := range N ×ˢ (Finset.univ ×ˢ Finset.univ) with hI
  have e1 : ∑ k ∈ range N, ∑ σ : Bool, ∑ σ' : Bool, Y ν (pt N ν (ν + 1) (ν + 2) σ σ' k 0 0) ^ 2 =
      ∑ x ∈ I, (fun s => if OnEL N ν s then Y ν s ^ 2 else 0) (φ x) := by
    rw [hI, Finset.sum_product]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun σ' _ => ?_))
    have := pt_edge_onEL ν σ σ' (Finset.mem_range.mp hk)
    simp only [hφ, this, if_true]
  rw [e1]
  refine sum_le_fsum_inj I φ ?_ _ (fun s => by split_ifs <;> positivity) (Es_fs N Y ν)
  intro x hx y hy hxy
  have hxN : x.1 < N := Finset.mem_range.mp (Finset.mem_product.mp hx).1
  have h1 := congrFun hxy ν
  have h2 := congrFun hxy (ν + 1)
  have h3 := congrFun hxy (ν + 2)
  simp only [hφ] at h1 h2 h3
  rw [pt_γ (f3a ν) (f3b ν), pt_γ (f3a ν) (f3b ν)] at h1
  rw [pt_α (f3a ν) (f3c ν), pt_α (f3a ν) (f3c ν)] at h2
  rw [pt_β (f3b ν) (f3c ν), pt_β (f3b ν) (f3c ν)] at h3
  have hk : x.1 = y.1 := by exact_mod_cast h1
  have hb1 : x.2.1 = y.2.1 := by
    rcases x with ⟨k, a, b⟩; rcases y with ⟨k', a', b'⟩
    simp only [cc] at h2
    cases a <;> cases a' <;> simp at h2 ⊢ <;> omega
  have hb2 : x.2.2 = y.2.2 := by
    rcases x with ⟨k, a, b⟩; rcases y with ⟨k', a', b'⟩
    simp only [cc] at h3
    cases b <;> cases b' <;> simp at h3 ⊢ <;> omega
  exact Prod.ext hk (Prod.ext hb1 hb2)

theorem M1_pt {N : ℕ} (Y : Fld) (ν : Fin 3) (s : Site) (hs : 0 ≤ s ν) :
    M1 N Y ν s = ∑ σ : Bool, ∑ σ' : Bool,
      Y ν (pt N ν (ν + 1) (ν + 2) (!σ) (!σ') (s ν).toNat 0 0) ^ 2 := by
  unfold M1
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun σ' _ => ?_))
  have hpt : Function.update (Function.update s (ν + 1) (crn N σ)) (ν + 2) (crn N σ') =
      pt N ν (ν + 1) (ν + 2) (!σ) (!σ') (s ν).toNat 0 0 := by
    funext i
    rcases fin3_all ν (ν + 1) (ν + 2) i (f3a ν) (f3b ν) (f3c ν) with h | h | h
    · rw [h, Function.update_of_ne (f3b ν), Function.update_of_ne (f3a ν), pt_γ (f3a ν) (f3b ν)]
      exact (Int.toNat_of_nonneg hs).symm
    · rw [h, Function.update_of_ne (f3c ν), Function.update_self, pt_α (f3a ν) (f3c ν)]
      cases σ <;> simp [cc, crn]
    · rw [h, Function.update_self, pt_β (f3b ν) (f3c ν)]
      cases σ' <;> simp [cc, crn]
  rw [hpt]

theorem M1_sum {N : ℕ} (Y : Fld) (ν : Fin 3) :
    ∑ k ∈ range N, M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) ≤ Es N Y ν := by
  refine le_trans (le_of_eq ?_) (edge_pts_sum (N := N) Y ν)
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [M1_pt Y ν _ (by rw [pt_γ (f3a ν) (f3b ν)]; simp), pt_γ (f3a ν) (f3b ν)]
  simp only [Nat.cast_id, Int.toNat_natCast, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  ring


/-- the extension, cut off outside the cell -/
def ExtB (N : ℕ) (ψ : Site → ℝ) : Site → ℝ := fun x => if x ∈ Vf N then ExtC N 0 ψ x else 0

theorem vf_add_e {N : ℕ} {ν : Fin 3} {s : Site} (hs : s ∈ Vf N) (h : s ν < N) : s + e ν ∈ Vf N := by
  rw [mem_Vf] at hs ⊢
  intro i
  by_cases hi : i = ν
  · subst hi; rw [e_self]; have := hs i; constructor <;> omega
  · rw [e_ne hi]; exact hs i

theorem vf_of_add_e {N : ℕ} {ν : Fin 3} {s : Site} (hs : s + e ν ∈ Vf N) (w : 0 ≤ s ν ∧ s ν < N) :
    s ∈ Vf N := by
  rw [mem_Vf] at hs ⊢
  intro i
  by_cases hi : i = ν
  · subst hi; constructor <;> omega
  · have := hs i; rw [e_ne hi] at this; exact this

theorem Dw_ExtB {N : ℕ} (ν : Fin 3) (ψ : Site → ℝ) (s : Site) :
    Dw N ν (ExtB N ψ) s = if s ∈ Vf N then Dw N ν (ExtC N ν ψ) s else 0 := by
  by_cases w : (0 ≤ s ν ∧ s ν < (N : ℤ))
  · by_cases hs : s ∈ Vf N
    · have hs' := vf_add_e hs w.2
      simp only [Dw, if_pos w, if_pos hs, ExtB, if_pos hs', ExtC_indep ν ψ]
    · have hs' : s + e ν ∉ Vf N := fun h => hs (vf_of_add_e h w)
      simp only [Dw, if_pos w, if_neg hs, ExtB, if_neg hs']; ring
  · simp only [Dw, if_neg w]; split_ifs <;> rfl

theorem pt_vf {N : ℕ} {γ α β : Fin 3} (hγα : γ ≠ α) (hγβ : γ ≠ β) (hαβ : α ≠ β) {k a b : ℕ}
    (hk : k ≤ N) (ha : a ≤ N) (hb : b ≤ N) : pt N γ α β true true k a b ∈ Vf N := by
  rw [mem_Vf]
  intro i
  rcases fin3_all γ α β i hγα hγβ hαβ with h | h | h
  · rw [h, pt_γ hγα hγβ]; exact ⟨by positivity, by exact_mod_cast hk⟩
  · rw [h, pt_α hγα hαβ]; simp [cc]; exact_mod_cast ha
  · rw [h, pt_β hγβ hαβ]; simp [cc]; exact_mod_cast hb

/-- the norm bound for the extension, direction `ν` -/
theorem ext_norm {N : ℕ} (hN : 1 ≤ N) {ψ : Site → ℝ} {Y : Fld}
    (hE : ∀ μ s, OnEL N μ s → ψ (s + e μ) - ψ s = Y μ s) (ν : Fin 3) :
    ∑ᶠ s, (Dw N ν (ExtB N ψ) s) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 * (4 * Es N Y ν + 144 * edgeF N Y) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [fsum_pt (f3a ν) (f3b ν) (f3c ν) _ (fun s hs => by
    by_contra hcon
    apply hs
    rw [Dw_ExtB]
    by_cases h1 : s ∈ Vf N
    · rw [if_pos h1]
      have : ¬(0 ≤ s ν ∧ s ν < (N : ℤ)) := fun hw => hcon ⟨h1, hw.2⟩
      simp [Dw, this]
    · rw [if_neg h1]; ring)]
  have hpt : ∀ k ∈ range N, ∀ a ∈ range (N + 1), ∀ b ∈ range (N + 1),
      (Dw N ν (ExtB N ψ) (pt N ν (ν + 1) (ν + 2) true true k a b)) ^ 2 ≤
        4 * M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) + 24 * (6 * edgeF N Y / N) := by
    intro k hk a ha b hb
    have hk' := Finset.mem_range.mp hk
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have hv := pt_vf (N := N) (f3a ν) (f3b ν) (f3c ν) (k := k) (a := a) (b := b) (by omega) (by omega) (by omega)
    rw [Dw_ExtB, if_pos hv]
    have hγ : pt N ν (ν + 1) (ν + 2) true true k a b ν = k := pt_γ (f3a ν) (f3b ν) true true k a b
    have := pw_bound hN hE ν _ hv (by rw [hγ]; exact ⟨by positivity, by exact_mod_cast hk'⟩)
    have hM : M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k a b) =
        M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) := by
      have g0 : pt N ν (ν + 1) (ν + 2) true true k 0 0 ν = k := pt_γ (f3a ν) (f3b ν) true true k 0 0
      rw [M1_pt Y ν _ (by rw [hγ]; positivity), M1_pt Y ν _ (by rw [g0]; positivity), hγ, g0]
    rw [hM] at this
    exact this
  have e : ∀ k : ℕ, ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1),
      (4 * M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) + 24 * (6 * edgeF N Y / N)) =
      ((N : ℝ) + 1) ^ 2 * (4 * M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) + 24 * (6 * edgeF N Y / N)) := by
    intro k
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  calc _ ≤ ∑ k ∈ range N, ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1),
        (4 * M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) + 24 * (6 * edgeF N Y / N)) :=
        Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => hpt k hk a ha b hb)))
    _ = ∑ k ∈ range N, ((N : ℝ) + 1) ^ 2 *
        (4 * M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) + 24 * (6 * edgeF N Y / N)) :=
        Finset.sum_congr rfl (fun k _ => e k)
    _ = ((N : ℝ) + 1) ^ 2 * (4 * ∑ k ∈ range N, M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) +
          N * (24 * (6 * edgeF N Y / N))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        have h1 := M1_sum (N := N) Y ν
        have h2 : (N : ℝ) * (24 * (6 * edgeF N Y / N)) = 144 * edgeF N Y := by field_simp; ring
        rw [h2]
        have h3 : 0 ≤ ((N : ℝ) + 1) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 h3]


theorem pt_vf_gen {N : ℕ} {γ α β : Fin 3} (hγα : γ ≠ α) (hγβ : γ ≠ β) (hαβ : α ≠ β) (σα σβ : Bool)
    {k a b : ℕ} (hk : k ≤ N) (ha : a ≤ N) (hb : b ≤ N) : pt N γ α β σα σβ k a b ∈ Vf N := by
  rw [mem_Vf]
  intro i
  rcases fin3_all γ α β i hγα hγβ hαβ with h | h | h
  · rw [h, pt_γ hγα hγβ]; exact ⟨by positivity, by exact_mod_cast hk⟩
  · rw [h, pt_α hγα hαβ]; cases σα <;> simp [cc] <;> omega
  · rw [h, pt_β hγβ hαβ]; cases σβ <;> simp [cc] <;> omega

/-- the face bound for the extension: tangent direction `ν`, face `{s_α = crn σ}` -/
theorem ext_face {N : ℕ} (hN : 1 ≤ N) {ψ : Site → ℝ} {Y : Fld}
    (hE : ∀ μ s, OnEL N μ s → ψ (s + e μ) - ψ s = Y μ s) {ν α β : Fin 3}
    (hνα : ν ≠ α) (hνβ : ν ≠ β) (hαβ : α ≠ β) (σ : Bool) :
    ∑ᶠ s, (if s α = crn N σ then (Dw N ν (ExtB N ψ) s) ^ 2 else 0) ≤
      ((N : ℝ) + 1) * (4 * Es N Y ν + 144 * edgeF N Y) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [fsum_face hνα hνβ hαβ σ _ (fun s hs => by
    by_contra hcon
    apply hs
    by_cases h0 : s α = crn N σ
    · rw [if_pos h0, Dw_ExtB]
      by_cases h1 : s ∈ Vf N
      · rw [if_pos h1]
        have : ¬(0 ≤ s ν ∧ s ν < (N : ℤ)) := fun hw => hcon ⟨h1, hw.2, h0⟩
        simp [Dw, this]
      · rw [if_neg h1]; ring
    · rw [if_neg h0])]
  have hpt : ∀ k ∈ range N, ∀ b ∈ range (N + 1),
      (if (pt N ν α β (!σ) true k 0 b) α = crn N σ then
        (Dw N ν (ExtB N ψ) (pt N ν α β (!σ) true k 0 b)) ^ 2 else 0) ≤
        4 * M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) + 24 * (6 * edgeF N Y / N) := by
    intro k hk b hb
    have hk' := Finset.mem_range.mp hk
    have hb' := Finset.mem_range.mp hb
    have hα : (pt N ν α β (!σ) true k 0 b) α = crn N σ := by
      rw [pt_α hνα hαβ]; cases σ <;> simp [cc, crn]
    rw [if_pos hα]
    have hv := pt_vf_gen (N := N) hνα hνβ hαβ (!σ) true (k := k) (a := 0) (b := b) (by omega) (by omega) (by omega)
    rw [Dw_ExtB, if_pos hv]
    have hγ : pt N ν α β (!σ) true k 0 b ν = k := pt_γ hνα hνβ (!σ) true k 0 b
    have := pw_bound hN hE ν _ hv (by rw [hγ]; exact ⟨by positivity, by exact_mod_cast hk'⟩)
    have hM : M1 N Y ν (pt N ν α β (!σ) true k 0 b) =
        M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) := by
      have g0 : pt N ν (ν + 1) (ν + 2) true true k 0 0 ν = k := pt_γ (f3a ν) (f3b ν) true true k 0 0
      rw [M1_pt Y ν _ (by rw [hγ]; positivity), M1_pt Y ν _ (by rw [g0]; positivity), hγ, g0]
    rw [hM] at this
    exact this
  have e : ∀ k : ℕ, ∑ b ∈ range (N + 1),
      (4 * M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) + 24 * (6 * edgeF N Y / N)) =
      ((N : ℝ) + 1) * (4 * M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) + 24 * (6 * edgeF N Y / N)) := by
    intro k
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  calc _ ≤ ∑ k ∈ range N, ∑ b ∈ range (N + 1),
        (4 * M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) + 24 * (6 * edgeF N Y / N)) :=
        Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun b hb => hpt k hk b hb))
    _ = ∑ k ∈ range N, ((N : ℝ) + 1) *
        (4 * M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) + 24 * (6 * edgeF N Y / N)) :=
        Finset.sum_congr rfl (fun k _ => e k)
    _ = ((N : ℝ) + 1) * (4 * ∑ k ∈ range N, M1 N Y ν (pt N ν (ν + 1) (ν + 2) true true k 0 0) +
          N * (24 * (6 * edgeF N Y / N))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        have h1 := M1_sum (N := N) Y ν
        have h2 : (N : ℝ) * (24 * (6 * edgeF N Y / N)) = 144 * edgeF N Y := by field_simp; ring
        rw [h2]
        have h3 : 0 ≤ ((N : ℝ) + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 h3]


/-! ### assembly of Lemma 6.3' -/

theorem Dw_sub (N : ℕ) (μ : Fin 3) (f g : Site → ℝ) :
    Dw N μ (fun s => f s - g s) = fun s => Dw N μ f s - Dw N μ g s := by
  funext s; simp only [Dw]; split_ifs <;> ring

theorem fsum_le_comb {F G H : Site → ℝ} (hF : FS F) (hG : FS G) (hH : FS H)
    (h : ∀ s, F s ≤ 2 * G s + 2 * H s) : ∑ᶠ s, F s ≤ 2 * ∑ᶠ s, G s + 2 * ∑ᶠ s, H s := by
  have h1 := finsum_le_finsum hF ((hG.const_mul 2).add (hH.const_mul 2)) h
  rw [finsum_add_distrib (hG.const_mul 2) (hH.const_mul 2)] at h1
  rw [← mul_finsum, ← mul_finsum] at h1
  exact h1

theorem nsq_sub_le {f g : Site → ℝ} (hf : FS f) (hg : FS g) :
    nsq (fun s => f s - g s) ≤ 2 * nsq f + 2 * nsq g := by
  unfold nsq
  refine fsum_le_comb ((hf.sub hg).sq) hf.sq hg.sq (fun s => ?_)
  nlinarith [sq_nonneg (f s + g s)]

theorem Es_le_pt {N : ℕ} (Y : Fld) (μ : Fin 3) :
    Es N Y μ ≤ ∑ σ : Bool, ∑ σ' : Bool, ∑ k ∈ range N, Y μ (pt N μ (μ + 1) (μ + 2) σ σ' k 0 0) ^ 2 := by
  set φ : ℕ × Bool × Bool → Site := fun x => pt N μ (μ + 1) (μ + 2) x.2.1 x.2.2 x.1 0 0 with hφ
  set I : Finset (ℕ × Bool × Bool) := range N ×ˢ (Finset.univ ×ˢ Finset.univ) with hI
  have hinj : Set.InjOn φ I := by
    intro x hx y hy hxy
    have hxN : x.1 < N := Finset.mem_range.mp (Finset.mem_product.mp hx).1
    have h1 := congrFun hxy μ
    have h2 := congrFun hxy (μ + 1)
    have h3 := congrFun hxy (μ + 2)
    simp only [hφ] at h1 h2 h3
    rw [pt_γ (f3a μ) (f3b μ), pt_γ (f3a μ) (f3b μ)] at h1
    rw [pt_α (f3a μ) (f3c μ), pt_α (f3a μ) (f3c μ)] at h2
    rw [pt_β (f3b μ) (f3c μ), pt_β (f3b μ) (f3c μ)] at h3
    have hk : x.1 = y.1 := by exact_mod_cast h1
    have hb1 : x.2.1 = y.2.1 := by
      rcases x with ⟨k, a, b⟩; rcases y with ⟨k', a', b'⟩
      simp only [cc] at h2
      cases a <;> cases a' <;> simp at h2 ⊢ <;> omega
    have hb2 : x.2.2 = y.2.2 := by
      rcases x with ⟨k, a, b⟩; rcases y with ⟨k', a', b'⟩
      simp only [cc] at h3
      cases b <;> cases b' <;> simp at h3 ⊢ <;> omega
    exact Prod.ext hk (Prod.ext hb1 hb2)
  set h : Site → ℝ := fun s => if OnEL N μ s then Y μ s ^ 2 else 0 with hh
  have e0 : Es N Y μ = ∑ x ∈ I, h (φ x) := by
    unfold Es
    rw [← Finset.sum_image (f := h) (g := φ) (s := I) (fun x hx y hy hxy => hinj hx hy hxy)]
    refine finsum_eq_sum_of_support_subset h (fun s hs => ?_)
    have hon : OnEL N μ s := by
      by_contra hc; apply hs; simp [hh, hc]
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨((s μ).toNat, decide (s (μ + 1) = 0), decide (s (μ + 2) = 0)), ?_, ?_⟩
    · rw [hI, Finset.mem_product, Finset.mem_range]
      refine ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      have := hon.1; have := hon.2.1; omega
    · funext i
      rcases fin3_all μ (μ + 1) (μ + 2) i (f3a μ) (f3b μ) (f3c μ) with h' | h' | h'
      · rw [h']; simp only [hφ]; rw [pt_γ (f3a μ) (f3b μ)]; exact Int.toNat_of_nonneg hon.1
      · rw [h']; simp only [hφ]; rw [pt_α (f3a μ) (f3c μ)]
        rcases hon.2.2 (μ + 1) (f3a μ).symm with h0 | h0 <;> simp [cc, h0] <;> omega
      · rw [h']; simp only [hφ]; rw [pt_β (f3b μ) (f3c μ)]
        rcases hon.2.2 (μ + 2) (f3b μ).symm with h0 | h0 <;> simp [cc, h0] <;> omega
  rw [e0]
  have e1 : ∑ x ∈ I, h (φ x) = ∑ k ∈ range N, ∑ σ : Bool, ∑ σ' : Bool,
      Y μ (pt N μ (μ + 1) (μ + 2) σ σ' k 0 0) ^ 2 := by
    rw [hI, Finset.sum_product]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun σ' _ => ?_))
    have := pt_edge_onEL μ σ σ' (Finset.mem_range.mp hk)
    simp only [hφ, hh, this, if_true]
  rw [e1, Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl (fun σ _ => ?_))
  rw [Finset.sum_comm]

theorem edgeF_le_edgeSum (N : ℕ) (Y : Fld) : edgeF N Y ≤ edgeSum N Y := by
  unfold edgeF edgeSum
  exact Finset.sum_le_sum (fun μ _ => Es_le_pt Y μ)

/-- the sum of `X_γ²` over the links of the face `{s_α = crn σ}` -/
def faceF (N : ℕ) (X : Fld) (α : Fin 3) (σ : Bool) : ℝ :=
  ∑ γ : Fin 3, if γ ≠ α then ∑ᶠ s, (if s α = crn N σ then X γ s ^ 2 else 0) else 0

theorem faceF_eq {N : ℕ} {X : Fld} (hX : SupL N X) (α : Fin 3) (σ : Bool) :
    faceF N X α σ = faceSum N X α (!σ) := by
  unfold faceF faceSum
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  by_cases h : γ ≠ α
  · rw [if_pos h, if_pos h]
    obtain ⟨h1, h2⟩ := fin3_third γ α h
    rw [fsum_face h h1 h2 σ _ (fun s hs => by
      by_contra hc
      apply hs
      by_cases h0 : s α = crn N σ
      · rw [if_pos h0]
        by_contra hz
        have hz' : X γ s ≠ 0 := fun h => hz (by rw [h]; ring)
        exact hc ⟨(hX γ s hz').1, (hX γ s hz').2, h0⟩
      · rw [if_neg h0])]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun b _ => ?_))
    have hα : (pt N γ α (-(γ + α)) (!σ) true k 0 b) α = crn N σ := by
      rw [pt_α h h2]; cases σ <;> simp [cc, crn]
    rw [if_pos hα]
  · rw [if_neg h, if_neg h]

theorem ExtB_S {N : ℕ} (hN : 1 ≤ N) (ψ : Site → ℝ) (x : Site) (hx : x ∈ Vf N) (ν : Fin 3)
    (h1 : x (ν + 1) = 0 ∨ x (ν + 1) = (N : ℤ)) (h2 : x (ν + 2) = 0 ∨ x (ν + 2) = (N : ℤ)) :
    ExtB N ψ x = ψ x := by
  have c1 : ∃ σ : Bool, x (ν + 1) = crn N σ := by
    rcases h1 with h | h
    · exact ⟨false, by simp [crn, h]⟩
    · exact ⟨true, by simp [crn, h]⟩
  have c2 : ∃ σ : Bool, x (ν + 2) = crn N σ := by
    rcases h2 with h | h
    · exact ⟨false, by simp [crn, h]⟩
    · exact ⟨true, by simp [crn, h]⟩
  obtain ⟨σ1, e1⟩ := c1
  obtain ⟨σ2, e2⟩ := c2
  simp only [ExtB, if_pos hx]
  rw [← ExtC_indep ν ψ]
  exact ExtC_S hN ν ψ x e1 e2


theorem FS.ite_sq {g : Site → ℝ} (hg : FS g) (P : Site → Prop) [DecidablePred P] :
    FS (fun s => if P s then g s ^ 2 else 0) :=
  FS.of_sub hg (fun s hs => by
    by_contra h
    apply hs
    have : g s = 0 := by simpa using h
    simp [this])

/-- the sites of the 1-skeleton of the cell -/
def OnS (N : ℕ) (s : Site) : Prop :=
  s ∈ Vf N ∧ ∃ ν : Fin 3, (s (ν + 1) = 0 ∨ s (ν + 1) = (N : ℤ)) ∧ (s (ν + 2) = 0 ∨ s (ν + 2) = (N : ℤ))

theorem OnEL.onS {N : ℕ} {μ : Fin 3} {s : Site} (h : OnEL N μ s) : OnS N s :=
  ⟨h.vf, μ, h.2.2 _ (f3a μ).symm, h.2.2 _ (f3b μ).symm⟩

theorem OnEL.onS' {N : ℕ} {μ : Fin 3} {s : Site} (h : OnEL N μ s) : OnS N (s + e μ) :=
  ⟨vf_add_e h.vf h.2.1, μ, by rw [e_ne (f3a μ).symm]; exact h.2.2 _ (f3a μ).symm,
    by rw [e_ne (f3b μ).symm]; exact h.2.2 _ (f3b μ).symm⟩

theorem FS_Dw_ExtB (N : ℕ) (ψ : Site → ℝ) (μ : Fin 3) : FS (Dw N μ (ExtB N ψ)) := by
  refine FS.of_sub (Vf N).finite_toSet (fun s hs => ?_)
  by_contra hc
  apply hs
  rw [Dw_ExtB, if_neg]
  exact_mod_cast hc

theorem FS.ite_sq' : True := trivial

theorem lemma63 {N : ℕ} (hN : 2 ≤ N) {X : Fld} (hX : SupL N X)
    (hS0 : ∀ μ s, OnEL N μ s → X μ s = 0) :
    ∃ χ : Site → ℝ, (∀ s, χ s ≠ 0 → s ∈ Vf N) ∧ (∀ s, OnS N s → χ s = 0) ∧
      SupL N (addG N X χ) ∧ Ener N (addG N X χ) = Ener N X ∧
      (∀ μ s, OnEL N μ s → addG N X χ μ s = 0) ∧
      ∑ μ, nsq (addG N X χ μ) ≤ 200000 * Real.log (2 * N) * (N : ℝ) ^ 2 * Ener N X ∧
      ∀ (α : Fin 3) (σ : Bool),
        faceF N (addG N X χ) α σ ≤ 100000 * Real.log (2 * N) * N * Ener N X := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨ψ, hψ, hS1, hdiv, hE, hn, hedge, hface⟩ := stepB hN hX
  set X1 := addG N X ψ with hX1
  set χ : Site → ℝ := fun s => ψ s - ExtB N ψ s with hχ
  have hχs : ∀ s, χ s ≠ 0 → s ∈ Vf N := by
    intro s hs
    by_contra hc
    apply hs
    have h1 : ψ s = 0 := by by_contra h; exact hc (hψ s h)
    have h2 : ExtB N ψ s = 0 := by simp [ExtB, hc]
    simp [hχ, h1, h2]
  have hχS : ∀ s, OnS N s → χ s = 0 := by
    rintro s ⟨hv, ν, h1, h2⟩
    simp only [hχ, ExtB_S hN1 ψ s hv ν h1 h2]; ring
  have hSc : SupL N (addG N X χ) := SupL_addG hX hχs
  have hEc : Ener N (addG N X χ) = Ener N X := Ener_addG χ
  have hlink : ∀ μ s, OnEL N μ s → addG N X χ μ s = 0 := by
    intro μ s hs
    have w : 0 ≤ s μ ∧ s μ < (N : ℤ) := ⟨hs.1, hs.2.1⟩
    simp only [addG, Dw, if_pos w, hS0 μ s hs, hχS _ hs.onS, hχS _ hs.onS']; ring
  have hXc : ∀ μ, addG N X χ μ = fun s => X1 μ s - Dw N μ (ExtB N ψ) s := by
    intro μ
    funext s
    have := congrFun (Dw_sub N μ ψ (ExtB N ψ)) s
    simp only [addG, hX1, hχ, this]; ring
  have hEψ : ∀ μ s, OnEL N μ s → ψ (s + e μ) - ψ s = X1 μ s := by
    intro μ s hs
    have w : 0 ≤ s μ ∧ s μ < (N : ℤ) := ⟨hs.1, hs.2.1⟩
    simp only [hX1, addG, Dw, if_pos w, hS0 μ s hs]; ring
  have hE0 : 0 ≤ Ener N X := Ener_nonneg N X
  have hlog : (1 : ℝ) < Real.log (2 * N) := by
    refine lt_of_lt_of_le log4_gt (Real.log_le_log (by norm_num) ?_)
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hedge0 : 0 ≤ edgeF N X1 := Finset.sum_nonneg (fun μ _ => Es_nonneg N X1 μ)
  have hedge' : edgeF N X1 ≤ 64 * Real.log (2 * N) * Ener N X := by
    have := edgeF_le_edgeSum N X1
    linarith
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : ((N : ℝ) + 1) ^ 2 ≤ 9 / 4 * (N : ℝ) ^ 2 := by nlinarith
  have hlin : ((N : ℝ) + 1) ≤ 3 / 2 * N := by linarith
  have hEs3 : ∑ μ : Fin 3, Es N X1 μ = edgeF N X1 := rfl
  refine ⟨χ, hχs, hχS, hSc, hEc, hlink, ?_, ?_⟩
  · -- the norm
    have hμ : ∀ μ : Fin 3, nsq (addG N X χ μ) ≤
        2 * nsq (X1 μ) + 2 * (((N : ℝ) + 1) ^ 2 * (4 * Es N X1 μ + 144 * edgeF N X1)) := by
      intro μ
      rw [hXc μ]
      refine le_trans (nsq_sub_le (hS1.fs μ) (FS_Dw_ExtB N ψ μ)) ?_
      have := ext_norm hN1 hEψ μ
      unfold nsq at this ⊢
      linarith
    have hsum := Finset.sum_le_sum (fun μ (_ : μ ∈ (Finset.univ : Finset (Fin 3))) => hμ μ)
    have hsum2 : ∑ μ : Fin 3, (2 * nsq (X1 μ) + 2 * (((N : ℝ) + 1) ^ 2 * (4 * Es N X1 μ + 144 * edgeF N X1))) =
        2 * ∑ μ, nsq (X1 μ) + 872 * ((N : ℝ) + 1) ^ 2 * edgeF N X1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [Fin.sum_univ_three, mul_add]
      rw [← hEs3]; simp only [Fin.sum_univ_three]; ring
    rw [hsum2] at hsum
    have hn' : ∑ μ, nsq (X1 μ) ≤ (N : ℝ) ^ 2 * Ener N X := hn
    have h1 : ((N : ℝ) + 1) ^ 2 * edgeF N X1 ≤ 9 / 4 * (N : ℝ) ^ 2 * edgeF N X1 :=
      mul_le_mul_of_nonneg_right hsq hedge0
    have h2 : (N : ℝ) ^ 2 * edgeF N X1 ≤ (N : ℝ) ^ 2 * (64 * Real.log (2 * N) * Ener N X) :=
      mul_le_mul_of_nonneg_left hedge' (sq_nonneg _)
    have h3 : (N : ℝ) ^ 2 * Ener N X ≤ (N : ℝ) ^ 2 * (Real.log (2 * N) * Ener N X) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith
    have h4 : 0 ≤ (N : ℝ) ^ 2 * (Real.log (2 * N) * Ener N X) := by
      have : 0 ≤ Real.log (2 * N) := by linarith
      positivity
    nlinarith [h1, h2, h3, h4]
  · -- the faces
    intro α σ
    have hγ : ∀ γ : Fin 3, (if γ ≠ α then ∑ᶠ s, (if s α = crn N σ then addG N X χ γ s ^ 2 else 0) else 0) ≤
        2 * (if γ ≠ α then ∑ᶠ s, (if s α = crn N σ then X1 γ s ^ 2 else 0) else 0) +
        2 * (((N : ℝ) + 1) * (4 * Es N X1 γ + 144 * edgeF N X1)) := by
      intro γ
      have hEs0 := Es_nonneg N X1 γ
      by_cases h : γ ≠ α
      · simp only [if_pos h]
        obtain ⟨h1, h2⟩ := fin3_third γ α h
        have hfa := ext_face hN1 hEψ h h1 h2 σ
        have hG := (hS1.fs γ).ite_sq (fun s => s α = crn N σ)
        have hH := (FS_Dw_ExtB N ψ γ).ite_sq (fun s => s α = crn N σ)
        have hF := (hSc.fs γ).ite_sq (fun s => s α = crn N σ)
        have hcomb := fsum_le_comb hF hG hH (fun s => by
          rw [hXc γ]
          by_cases hp : s α = crn N σ
          · simp only [if_pos hp]; nlinarith [sq_nonneg (X1 γ s + Dw N γ (ExtB N ψ) s)]
          · simp only [if_neg hp]; norm_num)
        linarith
      · simp only [if_neg h]
        have : 0 ≤ ((N : ℝ) + 1) * (4 * Es N X1 γ + 144 * edgeF N X1) := by positivity
        linarith
    have hsum : faceF N (addG N X χ) α σ ≤ ∑ γ : Fin 3, (2 * (if γ ≠ α then ∑ᶠ s, (if s α = crn N σ then X1 γ s ^ 2 else 0) else 0) +
        2 * (((N : ℝ) + 1) * (4 * Es N X1 γ + 144 * edgeF N X1))) :=
      Finset.sum_le_sum (fun γ _ => hγ γ)
    have hsum2 : ∑ γ : Fin 3, (2 * (if γ ≠ α then ∑ᶠ s, (if s α = crn N σ then X1 γ s ^ 2 else 0) else 0) +
        2 * (((N : ℝ) + 1) * (4 * Es N X1 γ + 144 * edgeF N X1))) =
        2 * faceF N X1 α σ + 872 * ((N : ℝ) + 1) * edgeF N X1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      unfold faceF
      simp only [Fin.sum_univ_three, mul_add]
      rw [← hEs3]; simp only [Fin.sum_univ_three]; ring
    have hf1 : faceF N X1 α σ ≤ 4 * N * Ener N X := by
      rw [faceF_eq hS1]; exact hface α (!σ)
    have h1 : ((N : ℝ) + 1) * edgeF N X1 ≤ 3 / 2 * N * edgeF N X1 :=
      mul_le_mul_of_nonneg_right hlin hedge0
    have h2 : (N : ℝ) * edgeF N X1 ≤ (N : ℝ) * (64 * Real.log (2 * N) * Ener N X) :=
      mul_le_mul_of_nonneg_left hedge' (Nat.cast_nonneg _)
    have h3 : (N : ℝ) * Ener N X ≤ (N : ℝ) * (Real.log (2 * N) * Ener N X) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      nlinarith
    have h4 : 0 ≤ (N : ℝ) * (Real.log (2 * N) * Ener N X) := by
      have : 0 ≤ Real.log (2 * N) := by linarith
      positivity
    have hsum3 : faceF N (addG N X χ) α σ ≤ 2 * faceF N X1 α σ + 872 * ((N : ℝ) + 1) * edgeF N X1 := by
      rw [← hsum2]
      exact hsum
    nlinarith [h1, h2, h3, h4, hsum3, hf1]

end
end Cube
end UVLean
