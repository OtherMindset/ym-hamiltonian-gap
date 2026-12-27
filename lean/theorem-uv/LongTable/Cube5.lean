/- Reply 17, D1: the extension `B = Σ_i Aop_i δ` of boundary data δ (zero on the 1-skeleton).
   (a) B = δ on the boundary of the box; (b) the energy bound. No `sorry`. -/
import LongTable.Cube4

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section
attribute [local instance] Classical.propDecidable

theorem fin3_pair : ∀ i j : Fin 3, i ≠ j →
    ∃ ν : Fin 3, (ν + 1 = i ∧ ν + 2 = j) ∨ (ν + 1 = j ∧ ν + 2 = i) := by decide

theorem update_mem_vf {N : ℕ} {x : Site} (hx : x ∈ Vf N) (i : Fin 3) {c : ℤ}
    (hc : 0 ≤ c ∧ c ≤ N) : Function.update x i c ∈ Vf N := by
  rw [mem_Vf] at hx ⊢
  intro j
  by_cases h : j = i
  · subst h; simpa using hc
  · rw [Function.update_of_ne h]; exact hx j

/-- the extension of boundary data: `Σ_i Aop_i δ` on the box, `0` outside -/
def BB (N : ℕ) (δ : Site → ℝ) : Site → ℝ :=
  fun x => if x ∈ Vf N then ∑ i, Aop N i δ x else 0

theorem BB_bdry {N : ℕ} (hN : 1 ≤ N) {δ : Site → ℝ} (hδ : ∀ s, OnS N s → δ s = 0)
    {x : Site} (hx : x ∈ Vf N) {i : Fin 3} (hi : x i = 0 ∨ x i = N) : BB N δ x = δ x := by
  unfold BB; rw [if_pos hx]
  have hσ : ∃ σ0, x i = crn N σ0 := by
    rcases hi with h | h
    · exact ⟨false, by simp [crn, h]⟩
    · exact ⟨true, by simp [crn, h]⟩
  obtain ⟨σ0, h0⟩ := hσ
  rw [Finset.sum_eq_single i]
  · exact Aop_corner hN i δ x h0
  · intro j _ hj
    unfold Aop
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    have : δ (Function.update x j (crn N σ)) = 0 := by
      apply hδ
      refine ⟨update_mem_vf hx j (crn_range N σ), ?_⟩
      obtain ⟨ν, hν⟩ := fin3_pair i j (Ne.symm hj)
      refine ⟨ν, ?_⟩
      have hi' : (Function.update x j (crn N σ)) i = x i := Function.update_of_ne (Ne.symm hj) _ _
      have hj' : (Function.update x j (crn N σ)) j = crn N σ := by simp
      rcases hν with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hi', hj']; exact ⟨hi, crn_corner N σ⟩
      · rw [h1, h2, hi', hj']; exact ⟨crn_corner N σ, hi⟩
    rw [this]; ring
  · intro h; exact absurd (Finset.mem_univ i) h

theorem sumU {N : ℕ} {S T : Finset Site} (hS : S ⊆ Vf N) (ν : Fin 3) (c : ℤ)
    (hT : ∀ y ∈ S, Function.update y ν c ∈ T) {F : Site → ℝ} (hF : ∀ y, 0 ≤ F y) :
    ∑ y ∈ S, F (Function.update y ν c) ≤ ((N : ℝ) + 1) * ∑ y ∈ T, F y := by
  rw [← Finset.sum_fiberwise_of_maps_to hT, Finset.mul_sum]
  refine Finset.sum_le_sum (fun y' _ => ?_)
  have h1 : ∑ y ∈ S with Function.update y ν c = y', F (Function.update y ν c)
      = ((S.filter (fun y => Function.update y ν c = y')).card : ℝ) * F y' := by
    rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2])]
    simp
  rw [h1]
  have hcard : ((S.filter (fun y => Function.update y ν c = y')).card : ℝ) ≤ (N : ℝ) + 1 := by
    have : (S.filter (fun y => Function.update y ν c = y')).card ≤ (Finset.Icc (0 : ℤ) N).card := by
      refine Finset.card_le_card_of_injOn (fun y => y ν) (fun y hy => ?_) (fun y hy z hz hyz => ?_)
      · have := mem_Vf.mp (hS (Finset.mem_filter.mp hy).1) ν
        simpa using this
      · have e1 := (Finset.mem_filter.mp hy).2
        have e2 := (Finset.mem_filter.mp hz).2
        funext j
        by_cases hj : j = ν
        · subst hj; exact hyz
        · have a1 := congrFun e1 j
          have a2 := congrFun e2 j
          rw [Function.update_of_ne hj] at a1 a2
          rw [a1, a2]
    have h2 : (Finset.Icc (0 : ℤ) N).card = N + 1 := by simp
    rw [h2] at this
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right hcard (hF y')

/-- the face `{y_i = crn σ}` of the box -/
def Fc (N : ℕ) (i : Fin 3) (σ : Bool) : Finset Site := (Vf N).filter (fun y => y i = crn N σ)

theorem sumUK {N : ℕ} {S T : Finset Site} (hS : S ⊆ Vf N) (ν : Fin 3) (K : Finset ℤ)
    (hT : ∀ y ∈ S, ∀ c ∈ K, Function.update y ν c ∈ T) {F : Site → ℝ} (hF : ∀ y, 0 ≤ F y) :
    ∑ y ∈ S, ∑ c ∈ K, F (Function.update y ν c) ≤ ((N : ℝ) + 1) * ∑ y ∈ T, F y := by
  rw [← Finset.sum_product']
  have hm : ∀ p ∈ S ×ˢ K, Function.update p.1 ν p.2 ∈ T := fun p hp => by
    rw [Finset.mem_product] at hp; exact hT p.1 hp.1 p.2 hp.2
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Site × ℤ => Function.update p.1 ν p.2) hm,
    Finset.mul_sum]
  refine Finset.sum_le_sum (fun y' _ => ?_)
  have h1 : ∑ p ∈ (S ×ˢ K) with Function.update p.1 ν p.2 = y', F (Function.update p.1 ν p.2)
      = (((S ×ˢ K).filter (fun p => Function.update p.1 ν p.2 = y')).card : ℝ) * F y' := by
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
    simp
  rw [h1]
  have hcard : (((S ×ˢ K).filter (fun p => Function.update p.1 ν p.2 = y')).card : ℝ) ≤ (N : ℝ) + 1 := by
    have : ((S ×ˢ K).filter (fun p => Function.update p.1 ν p.2 = y')).card
        ≤ (Finset.Icc (0 : ℤ) N).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.1 ν) (fun p hp => ?_) (fun p hp q hq hpq => ?_)
      · have hp' := Finset.mem_filter.mp hp
        have := mem_Vf.mp (hS (Finset.mem_product.mp hp'.1).1) ν
        simpa using this
      · have e1 := (Finset.mem_filter.mp hp).2
        have e2 := (Finset.mem_filter.mp hq).2
        have hc : p.2 = q.2 := by
          have a1 := congrFun e1 ν
          have a2 := congrFun e2 ν
          simp at a1 a2
          rw [a1, a2]
        have h1 : p.1 = q.1 := by
          funext j
          by_cases hj : j = ν
          · subst hj; exact hpq
          · have a1 := congrFun e1 j
            have a2 := congrFun e2 j
            rw [Function.update_of_ne hj] at a1 a2
            rw [a1, a2]
        exact Prod.ext h1 hc
    have h2 : (Finset.Icc (0 : ℤ) N).card = N + 1 := by simp
    rw [h2] at this
    exact_mod_cast this
  exact mul_le_mul_of_nonneg_right hcard (hF y')

theorem update_add_e_self {ν : Fin 3} (y : Site) (k : ℤ) :
    Function.update y ν k + e ν = Function.update y ν (k + 1) := by
  funext j
  by_cases hj : j = ν
  · subst hj; simp [e]
  · simp [Function.update_of_ne hj, e, Pi.single_apply, hj]

theorem poinc_pt {N : ℕ} {δ : Site → ℝ} {y : Site} {ν : Fin 3} (hy : 0 ≤ y ν ∧ y ν ≤ N)
    (h0 : δ (Function.update y ν 0) = 0) :
    δ y ^ 2 ≤ N * ∑ k ∈ Finset.range N, (Dw N ν δ (Function.update y ν (k : ℤ))) ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, y ν = t := ⟨(y ν).toNat, by omega⟩
  have htN : t ≤ N := by omega
  have hy' : Function.update y ν (t : ℤ) = y := by rw [← ht]; exact Function.update_eq_self _ _
  have tele : δ y = ∑ k ∈ Finset.range t, Dw N ν δ (Function.update y ν (k : ℤ)) := by
    have := Finset.sum_range_sub (fun k : ℕ => δ (Function.update y ν (k : ℤ))) t
    rw [hy'] at this
    simp only [Nat.cast_zero] at this
    rw [h0] at this
    rw [sub_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k < N := lt_of_lt_of_le (Finset.mem_range.mp hk) htN
    have w : 0 ≤ (Function.update y ν (k : ℤ)) ν ∧ (Function.update y ν (k : ℤ)) ν < N := by
      simp; exact_mod_cast hk'
    simp only [Dw, if_pos w, update_add_e_self]
    push_cast; rfl
  rw [tele]
  calc (∑ k ∈ Finset.range t, Dw N ν δ (Function.update y ν (k : ℤ))) ^ 2
      ≤ (Finset.range t).card * ∑ k ∈ Finset.range t, (Dw N ν δ (Function.update y ν (k : ℤ))) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ N * ∑ k ∈ Finset.range N, (Dw N ν δ (Function.update y ν (k : ℤ))) ^ 2 := by
        rw [Finset.card_range]
        have hs : ∑ k ∈ Finset.range t, (Dw N ν δ (Function.update y ν (k : ℤ))) ^ 2
            ≤ ∑ k ∈ Finset.range N, (Dw N ν δ (Function.update y ν (k : ℤ))) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htN) (fun _ _ _ => sq_nonneg _)
        have h1 : (t : ℝ) ≤ N := by exact_mod_cast htN
        have h2 : 0 ≤ ∑ k ∈ Finset.range t, (Dw N ν δ (Function.update y ν (k : ℤ))) ^ 2 :=
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        nlinarith [Nat.cast_nonneg (α := ℝ) N]

theorem onS_two {N : ℕ} {x : Site} (hx : x ∈ Vf N) {i j : Fin 3} (hij : i ≠ j)
    (hi : x i = 0 ∨ x i = N) (hj : x j = 0 ∨ x j = N) : OnS N x := by
  refine ⟨hx, ?_⟩
  obtain ⟨ν, hν⟩ := fin3_pair i j hij
  refine ⟨ν, ?_⟩
  rcases hν with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact ⟨hi, hj⟩
  · rw [h1, h2]; exact ⟨hj, hi⟩

theorem mem_Fc {N : ℕ} {i : Fin 3} {σ : Bool} {y : Site} : y ∈ Fc N i σ ↔ y ∈ Vf N ∧ y i = crn N σ := by
  simp [Fc]

theorem facePoinc {N : ℕ} (hN : 1 ≤ N) {δ : Site → ℝ} (hδ : ∀ s, OnS N s → δ s = 0)
    {i ν : Fin 3} (hν : ν ≠ i) (σ : Bool) :
    ∑ y ∈ Fc N i σ, δ y ^ 2 ≤ N * (N + 1) * ∑ y ∈ Fc N i σ, (Dw N ν δ y) ^ 2 := by
  have step : ∀ y ∈ Fc N i σ, δ y ^ 2 ≤
      N * ∑ k ∈ Finset.range N, (Dw N ν δ (Function.update y ν (k : ℤ))) ^ 2 := by
    intro y hy
    obtain ⟨hyV, hyi⟩ := mem_Fc.mp hy
    apply poinc_pt (mem_Vf.mp hyV ν)
    apply hδ
    refine onS_two (update_mem_vf hyV ν ⟨le_refl _, by positivity⟩) (i := i) (j := ν) (Ne.symm hν) ?_ ?_
    · rw [Function.update_of_ne (Ne.symm hν)]; rw [hyi]; exact crn_corner N σ
    · simp
  have h1 : ∑ y ∈ Fc N i σ, δ y ^ 2 ≤
      ∑ y ∈ Fc N i σ, (N : ℝ) * ∑ k ∈ Finset.range N, (Dw N ν δ (Function.update y ν (k : ℤ))) ^ 2 :=
    Finset.sum_le_sum step
  have hK : ∀ y : Site, ∑ k ∈ Finset.range N, (Dw N ν δ (Function.update y ν (k : ℤ))) ^ 2
      = ∑ c ∈ (Finset.range N).image (fun k : ℕ => (k : ℤ)), (Dw N ν δ (Function.update y ν c)) ^ 2 := by
    intro y
    rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
  have h2 : ∑ y ∈ Fc N i σ, ∑ c ∈ (Finset.range N).image (fun k : ℕ => (k : ℤ)),
      (Dw N ν δ (Function.update y ν c)) ^ 2 ≤ ((N : ℝ) + 1) * ∑ y ∈ Fc N i σ, (Dw N ν δ y) ^ 2 := by
    refine sumUK (F := fun y => (Dw N ν δ y) ^ 2) (fun y hy => (mem_Fc.mp hy).1 |> fun h => ?_ ) ν _ ?_
      (fun y => sq_nonneg _) |> fun h => h
    · simpa using (Finset.mem_filter.mp hy).1
    · intro y hy c hc
      obtain ⟨hyV, hyi⟩ := mem_Fc.mp hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
      have hk' : k < N := Finset.mem_range.mp hk
      refine mem_Fc.mpr ⟨update_mem_vf hyV ν ⟨by positivity, by exact_mod_cast hk'.le⟩, ?_⟩
      rw [Function.update_of_ne (Ne.symm hν)]; exact hyi
  calc ∑ y ∈ Fc N i σ, δ y ^ 2
      ≤ ∑ y ∈ Fc N i σ, (N : ℝ) * ∑ k ∈ Finset.range N, (Dw N ν δ (Function.update y ν (k : ℤ))) ^ 2 := h1
    _ = (N : ℝ) * ∑ y ∈ Fc N i σ, ∑ c ∈ (Finset.range N).image (fun k : ℕ => (k : ℤ)),
          (Dw N ν δ (Function.update y ν c)) ^ 2 := by
        rw [← Finset.mul_sum]; simp only [hK]
    _ ≤ (N : ℝ) * (((N : ℝ) + 1) * ∑ y ∈ Fc N i σ, (Dw N ν δ y) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = _ := by ring

theorem two_sq_le {u v a b : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (u * a + v * b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h1 : (u * a + v * b) ^ 2 ≤ 2 * (u * a) ^ 2 + 2 * (v * b) ^ 2 := by
    nlinarith [sq_nonneg (u * a - v * b)]
  have h2 : (u * a) ^ 2 ≤ a ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg a) (by nlinarith)
  have h3 : (v * b) ^ 2 ≤ b ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg b) (by nlinarith)
  linarith

theorem update_crn_mem {N : ℕ} {s : Site} (hs : s ∈ Vf N) (i : Fin 3) (σ : Bool) :
    Function.update s i (crn N σ) ∈ Fc N i σ :=
  mem_Fc.mpr ⟨update_mem_vf hs i (crn_range N σ), by simp⟩

theorem dirNe {N : ℕ} (hN : 1 ≤ N) (δ : Site → ℝ) {i μ : Fin 3} (h : μ ≠ i) :
    ∑ s ∈ Vf N, (Dw N μ (Aop N i δ) s) ^ 2 ≤
      2 * ((N : ℝ) + 1) * ∑ σ : Bool, ∑ y ∈ Fc N i σ, (Dw N μ δ y) ^ 2 := by
  have pt : ∀ s ∈ Vf N, (Dw N μ (Aop N i δ) s) ^ 2 ≤
      2 * ∑ σ : Bool, (Dw N μ δ (Function.update s i (crn N σ))) ^ 2 := by
    intro s hs
    have hsi := mem_Vf.mp hs i
    rw [Dw_Aop_ne (Ne.symm h)]
    unfold Aop
    rw [Fintype.sum_bool, Fintype.sum_bool]
    exact two_sq_le (ell_nn hsi true) (ell_le hN hsi true) (ell_nn hsi false) (ell_le hN hsi false)
  calc ∑ s ∈ Vf N, (Dw N μ (Aop N i δ) s) ^ 2
      ≤ ∑ s ∈ Vf N, 2 * ∑ σ : Bool, (Dw N μ δ (Function.update s i (crn N σ))) ^ 2 :=
        Finset.sum_le_sum pt
    _ = 2 * ∑ σ : Bool, ∑ s ∈ Vf N, (Dw N μ δ (Function.update s i (crn N σ))) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ σ : Bool, ((N : ℝ) + 1) * ∑ y ∈ Fc N i σ, (Dw N μ δ y) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => ?_)) (by norm_num)
        exact sumU (Finset.Subset.refl _) i (crn N σ) (fun y hy => update_crn_mem hy i σ)
          (F := fun y => (Dw N μ δ y) ^ 2) (fun y => sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem dirSelf {N : ℕ} (hN : 1 ≤ N) (δ : Site → ℝ) (i : Fin 3) :
    ∑ s ∈ Vf N, (Dw N i (Aop N i δ) s) ^ 2 ≤
      2 / (N : ℝ) ^ 2 * ((N : ℝ) + 1) * ∑ σ : Bool, ∑ y ∈ Fc N i σ, δ y ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have pt : ∀ s ∈ Vf N, (Dw N i (Aop N i δ) s) ^ 2 ≤
      2 / (N : ℝ) ^ 2 * ∑ σ : Bool, δ (Function.update s i (crn N σ)) ^ 2 := by
    intro s hs
    have hsi := mem_Vf.mp hs i
    by_cases w : 0 ≤ s i ∧ s i < N
    · rw [Dw_Aop_self hN i δ s w]
      unfold Dl
      rw [Fintype.sum_bool]
      have hc1 : crn N true = (N : ℤ) := by simp [crn]
      have hc0 : crn N false = 0 := by simp [crn]
      rw [hc1, hc0, div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      nlinarith [sq_nonneg (δ (Function.update s i (N : ℤ)) + δ (Function.update s i 0))]
    · have : Dw N i (Aop N i δ) s = 0 := by simp [Dw, w]
      rw [this, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  calc ∑ s ∈ Vf N, (Dw N i (Aop N i δ) s) ^ 2
      ≤ ∑ s ∈ Vf N, 2 / (N : ℝ) ^ 2 * ∑ σ : Bool, δ (Function.update s i (crn N σ)) ^ 2 :=
        Finset.sum_le_sum pt
    _ = 2 / (N : ℝ) ^ 2 * ∑ σ : Bool, ∑ s ∈ Vf N, δ (Function.update s i (crn N σ)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 / (N : ℝ) ^ 2 * ∑ σ : Bool, ((N : ℝ) + 1) * ∑ y ∈ Fc N i σ, δ y ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => ?_)) (by positivity)
        exact sumU (Finset.Subset.refl _) i (crn N σ) (fun y hy => update_crn_mem hy i σ)
          (F := fun y => δ y ^ 2) (fun y => sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- the face norm: sum of `X_γ²` over the links of the face `{y_α = crn σ}` lying in the box -/
def faceV (N : ℕ) (X : Fld) (α : Fin 3) (σ : Bool) : ℝ :=
  ∑ γ : Fin 3, if γ ≠ α then ∑ y ∈ Fc N α σ, X γ y ^ 2 else 0

theorem faceV_nonneg (N : ℕ) (X : Fld) (α : Fin 3) (σ : Bool) : 0 ≤ faceV N X α σ :=
  Finset.sum_nonneg (fun γ _ => by
    split_ifs
    · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    · exact le_refl _)

theorem faceV_ge {N : ℕ} (X : Fld) {α γ : Fin 3} (h : γ ≠ α) (σ : Bool) :
    ∑ y ∈ Fc N α σ, X γ y ^ 2 ≤ faceV N X α σ := by
  unfold faceV
  have := Finset.single_le_sum (f := fun γ : Fin 3 => if γ ≠ α then ∑ y ∈ Fc N α σ, X γ y ^ 2 else 0)
    (fun γ _ => by
      split_ifs
      · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      · exact le_refl _) (Finset.mem_univ γ)
  simpa [h] using this

theorem faceV_eq {N : ℕ} (X : Fld) (α : Fin 3) (σ : Bool) :
    faceV N X α σ = ∑ γ ∈ Finset.univ.erase α, ∑ y ∈ Fc N α σ, X γ y ^ 2 := by
  unfold faceV
  rw [← Finset.sum_filter, Finset.filter_ne']

theorem perI {N : ℕ} (hN : 2 ≤ N) {δ : Site → ℝ} (hδ : ∀ s, OnS N s → δ s = 0) (i : Fin 3) :
    ∑ μ : Fin 3, ∑ s ∈ Vf N, (Dw N μ (Aop N i δ) s) ^ 2 ≤
      8 * N * ∑ σ : Bool, faceV N (fun γ => Dw N γ δ) i σ := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set X : Fld := fun γ => Dw N γ δ with hX
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  -- the directions μ ≠ i
  have hne : ∑ μ ∈ Finset.univ.erase i, ∑ s ∈ Vf N, (Dw N μ (Aop N i δ) s) ^ 2 ≤
      2 * ((N : ℝ) + 1) * ∑ σ : Bool, faceV N X i σ := by
    calc ∑ μ ∈ Finset.univ.erase i, ∑ s ∈ Vf N, (Dw N μ (Aop N i δ) s) ^ 2
        ≤ ∑ μ ∈ Finset.univ.erase i, 2 * ((N : ℝ) + 1) * ∑ σ : Bool, ∑ y ∈ Fc N i σ, (Dw N μ δ y) ^ 2 :=
          Finset.sum_le_sum (fun μ hμ => dirNe hN1 δ (Finset.ne_of_mem_erase hμ))
      _ = 2 * ((N : ℝ) + 1) * ∑ σ : Bool, ∑ μ ∈ Finset.univ.erase i, ∑ y ∈ Fc N i σ, (Dw N μ δ y) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          rw [faceV_eq]
  -- the direction i
  have hself : ∑ s ∈ Vf N, (Dw N i (Aop N i δ) s) ^ 2 ≤
      2 * (((N : ℝ) + 1) ^ 2 / N) * ∑ σ : Bool, faceV N X i σ := by
    have hν : i + 1 ≠ i := (f3a i).symm
    have hNp : (0 : ℝ) < N := by linarith
    calc ∑ s ∈ Vf N, (Dw N i (Aop N i δ) s) ^ 2
        ≤ 2 / (N : ℝ) ^ 2 * ((N : ℝ) + 1) * ∑ σ : Bool, ∑ y ∈ Fc N i σ, δ y ^ 2 := dirSelf hN1 δ i
      _ ≤ 2 / (N : ℝ) ^ 2 * ((N : ℝ) + 1) *
            ∑ σ : Bool, ((N : ℝ) * ((N : ℝ) + 1) * ∑ y ∈ Fc N i σ, (Dw N (i + 1) δ y) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => facePoinc hN1 hδ hν σ)) (by positivity)
      _ ≤ 2 / (N : ℝ) ^ 2 * ((N : ℝ) + 1) *
            ∑ σ : Bool, ((N : ℝ) * ((N : ℝ) + 1) * faceV N X i σ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => ?_)) (by positivity)
          exact mul_le_mul_of_nonneg_left (faceV_ge X hν σ) (by positivity)
      _ = 2 * (((N : ℝ) + 1) ^ 2 / N) * ∑ σ : Bool, faceV N X i σ := by
          rw [← Finset.mul_sum]
          field_simp
  have hF : 0 ≤ ∑ σ : Bool, faceV N X i σ := Finset.sum_nonneg (fun σ _ => faceV_nonneg N X i σ)
  have c1 : 2 * ((N : ℝ) + 1) ≤ 3 * N := by linarith
  have c2 : 2 * (((N : ℝ) + 1) ^ 2 / N) ≤ 5 * N := by
    have hNp : (0 : ℝ) < N := by linarith
    rw [mul_div_assoc', div_le_iff₀ hNp]
    nlinarith
  calc _ ≤ 2 * (((N : ℝ) + 1) ^ 2 / N) * ∑ σ : Bool, faceV N X i σ +
        2 * ((N : ℝ) + 1) * ∑ σ : Bool, faceV N X i σ := add_le_add hself hne
    _ ≤ 5 * N * ∑ σ : Bool, faceV N X i σ + 3 * N * ∑ σ : Bool, faceV N X i σ :=
        add_le_add (mul_le_mul_of_nonneg_right c2 hF) (mul_le_mul_of_nonneg_right c1 hF)
    _ = _ := by ring

theorem Dw_BB_in {N : ℕ} (μ : Fin 3) (δ : Site → ℝ) {s : Site} (hs : s ∈ Vf N) :
    Dw N μ (BB N δ) s = ∑ i, Dw N μ (Aop N i δ) s := by
  by_cases w : (0 ≤ s μ ∧ s μ < (N : ℤ))
  · have hs' := vf_add_e hs w.2
    simp only [Dw, if_pos w, BB, if_pos hs, if_pos hs']
    rw [← Finset.sum_sub_distrib]
  · simp [Dw, w]

theorem Dw_BB_out {N : ℕ} (μ : Fin 3) (δ : Site → ℝ) {s : Site} (hs : s ∉ Vf N) :
    Dw N μ (BB N δ) s = 0 := by
  by_cases w : (0 ≤ s μ ∧ s μ < (N : ℤ))
  · have hs' : s + e μ ∉ Vf N := fun h => hs (vf_of_add_e h w)
    simp only [Dw, if_pos w, BB, if_neg hs, if_neg hs']; ring
  · simp [Dw, w]

theorem nsq_vf {N : ℕ} {f : Site → ℝ} (hf : ∀ s, f s ≠ 0 → s ∈ Vf N) :
    nsq f = ∑ s ∈ Vf N, f s ^ 2 := by
  unfold nsq
  refine finsum_eq_sum_of_support_subset _ (fun s hs => ?_)
  have : f s ≠ 0 := by simpa using hs
  exact hf s this

/-- **D1(b)**: the energy of the extension is controlled by the faces of `dδ`. -/
theorem D1b {N : ℕ} (hN : 2 ≤ N) {δ : Site → ℝ} (hδ : ∀ s, OnS N s → δ s = 0) :
    ∑ μ : Fin 3, nsq (Dw N μ (BB N δ)) ≤
      24 * N * ∑ i : Fin 3, ∑ σ : Bool, faceV N (fun γ => Dw N γ δ) i σ := by
  have h1 : ∀ μ : Fin 3, nsq (Dw N μ (BB N δ)) = ∑ s ∈ Vf N, (Dw N μ (BB N δ) s) ^ 2 := by
    intro μ
    apply nsq_vf
    intro s hs
    by_contra hc
    exact hs (Dw_BB_out μ δ hc)
  have h2 : ∀ μ : Fin 3, ∑ s ∈ Vf N, (Dw N μ (BB N δ) s) ^ 2 ≤
      3 * ∑ i : Fin 3, ∑ s ∈ Vf N, (Dw N μ (Aop N i δ) s) ^ 2 := by
    intro μ
    calc ∑ s ∈ Vf N, (Dw N μ (BB N δ) s) ^ 2
        = ∑ s ∈ Vf N, (∑ i, Dw N μ (Aop N i δ) s) ^ 2 :=
          Finset.sum_congr rfl (fun s hs => by rw [Dw_BB_in μ δ hs])
      _ ≤ ∑ s ∈ Vf N, 3 * ∑ i, (Dw N μ (Aop N i δ) s) ^ 2 := by
          refine Finset.sum_le_sum (fun s _ => ?_)
          have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3)))
            (f := fun i => Dw N μ (Aop N i δ) s)
          simpa using this
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  calc ∑ μ : Fin 3, nsq (Dw N μ (BB N δ))
      = ∑ μ : Fin 3, ∑ s ∈ Vf N, (Dw N μ (BB N δ) s) ^ 2 := Finset.sum_congr rfl (fun μ _ => h1 μ)
    _ ≤ ∑ μ : Fin 3, 3 * ∑ i : Fin 3, ∑ s ∈ Vf N, (Dw N μ (Aop N i δ) s) ^ 2 :=
        Finset.sum_le_sum (fun μ _ => h2 μ)
    _ = 3 * ∑ i : Fin 3, ∑ μ : Fin 3, ∑ s ∈ Vf N, (Dw N μ (Aop N i δ) s) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 3 * ∑ i : Fin 3, 8 * (N : ℝ) * ∑ σ : Bool, faceV N (fun γ => Dw N γ δ) i σ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => perI hN hδ i)) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

end
end Cube
end UVLean
