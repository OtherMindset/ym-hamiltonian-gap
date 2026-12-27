/- Reply 16, Step A (part 2): gauge ψ with div(X+dψ)=0, the 1D bound, Step A. No `sorry`. -/
import LongTable.Cube1
import LongTable.Orth

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section

/-- `X + dψ` -/
def addG (N : ℕ) (X : Fld) (ψ : Site → ℝ) : Fld := fun μ s => X μ s + Dw N μ ψ s

theorem Dw_add (N : ℕ) (μ : Fin 3) (f g : Site → ℝ) :
    Dw N μ (fun s => f s + g s) = fun s => Dw N μ f s + Dw N μ g s := by
  funext s; simp only [Dw]; split_ifs <;> ring

theorem Dw_comm {N : ℕ} {μ ν : Fin 3} (h : μ ≠ ν) (f : Site → ℝ) :
    Dw N μ (Dw N ν f) = Dw N ν (Dw N μ f) := by
  funext s
  have hν : (0 ≤ (s + e μ) ν ∧ (s + e μ) ν < N) ↔ (0 ≤ s ν ∧ s ν < N) := by rw [e_ne h.symm]
  have hμ : (0 ≤ (s + e ν) μ ∧ (s + e ν) μ < N) ↔ (0 ≤ s μ ∧ s μ < N) := by rw [e_ne h]
  have hs : s + e μ + e ν = s + e ν + e μ := by abel
  by_cases w1 : (0 ≤ s μ ∧ s μ < N) <;> by_cases w2 : (0 ≤ s ν ∧ s ν < N)
  · simp only [Dw, if_pos w1, if_pos w2, if_pos (hν.mpr w2), if_pos (hμ.mpr w1), hs]; ring
  · simp only [Dw, if_pos w1, if_neg w2, if_neg (fun h' => w2 (hν.mp h'))]
    try simp
  · simp only [Dw, if_neg w1, if_pos w2, if_neg (fun h' => w1 (hμ.mp h'))]
    try simp
  · simp only [Dw, if_neg w1, if_neg w2]
    try simp

theorem dpl_addG {N : ℕ} {X : Fld} (ψ : Site → ℝ) {μ ν : Fin 3} (h : μ ≠ ν) :
    dpl N (addG N X ψ) μ ν = dpl N X μ ν := by
  funext s
  have h1 := congrFun (Dw_add N μ (X ν) (Dw N ν ψ)) s
  have h2 := congrFun (Dw_add N ν (X μ) (Dw N μ ψ)) s
  have e1 : addG N X ψ ν = fun s => X ν s + Dw N ν ψ s := rfl
  have e2 : addG N X ψ μ = fun s => X μ s + Dw N μ ψ s := rfl
  simp only [dpl]
  rw [e1, e2, h1, h2, Dw_comm h]
  ring

theorem Ener_addG {N : ℕ} {X : Fld} (ψ : Site → ℝ) : Ener N (addG N X ψ) = Ener N X := by
  unfold Ener
  refine Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ν _ => ?_))
  by_cases hlt : μ < ν
  · rw [if_pos hlt, if_pos hlt, dpl_addG ψ (ne_of_lt hlt)]
  · rw [if_neg hlt, if_neg hlt]

theorem SupL_addG {N : ℕ} {X : Fld} (hX : SupL N X) {ψ : Site → ℝ} (hψ : ∀ s, ψ s ≠ 0 → s ∈ Vf N) :
    SupL N (addG N X ψ) := by
  intro μ s hs
  simp only [addG] at hs
  by_cases h0 : X μ s = 0
  · have hd : Dw N μ ψ s ≠ 0 := by intro hd; apply hs; rw [h0, hd]; ring
    simp only [Dw] at hd
    split_ifs at hd with hw
    · by_cases hp : ψ s = 0
      · have hp2 : ψ (s + e μ) ≠ 0 := by intro hp2; apply hd; rw [hp2, hp]; ring
        have := mem_Vf.mp (hψ _ hp2)
        refine ⟨mem_Vf.mpr (fun i => ?_), hw.2⟩
        by_cases hi : i = μ
        · subst hi; exact ⟨hw.1, by omega⟩
        · have h3 := this i
          rw [e_ne hi] at h3
          exact h3
      · exact ⟨hψ s hp, hw.2⟩
    · exact absurd rfl hd
  · exact hX μ s h0

/-- the 1D bound `‖f‖² ≤ N² ‖D* f‖²` -/
theorem nsq_le_Ds {N : ℕ} {μ : Fin 3} {f : Site → ℝ} (hf : FS f) (hl : LiveIn N μ f) :
    nsq f ≤ (N : ℝ) ^ 2 * nsq (Ds μ f) := by
  set g := Ds μ f with hg
  have hgfs : FS g := by
    have h1 : FS (fun s => f (s + (-(e μ)))) := hf.shift _
    have h2 := h1.sub hf
    have h3 : g = fun s => f (s + (-(e μ))) - f s := by funext s; simp [hg, Ds, sub_eq_add_neg]
    rw [h3]; exact h2
  -- telescoping
  have tele : ∀ (s : Site) (m : ℕ), ∑ k ∈ Finset.range m, g (s - k • e μ) = f (s - m • e μ) - f s := by
    intro s m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [hg, Ds]
      have : s - (m + 1) • e μ = s - m • e μ - e μ := by rw [succ_nsmul]; abel
      rw [this]; ring
  have hptw : ∀ s, f s ^ 2 ≤ (N : ℝ) * ∑ k ∈ Finset.range N, g (s - k • e μ) ^ 2 := by
    intro s
    by_cases h0 : f s = 0
    · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    · obtain ⟨h1, h2⟩ := hl s h0
      set t := (s μ).toNat with ht
      have hts : (t : ℤ) = s μ := Int.toNat_of_nonneg h1
      have hz : f (s - (t + 1) • e μ) = 0 := by
        by_contra hne
        have := (hl _ hne).1
        simp [e] at this
        omega
      have h3 := tele s (t + 1)
      rw [hz, zero_sub] at h3
      have h4 : f s ^ 2 = (∑ k ∈ Finset.range (t + 1), g (s - k • e μ)) ^ 2 := by
        rw [h3]; ring
      have h5 := sq_sum_le_card_mul_sum_sq (s := Finset.range (t + 1)) (f := fun k => g (s - k • e μ))
      rw [h4]
      refine h5.trans ?_
      simp only [Finset.card_range]
      have h6 : ((t + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : t + 1 ≤ N)
      have h7 : ∑ k ∈ Finset.range (t + 1), g (s - k • e μ) ^ 2 ≤ ∑ k ∈ Finset.range N, g (s - k • e μ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
      have h8 : 0 ≤ ∑ k ∈ Finset.range (t + 1), g (s - k • e μ) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      calc ((t + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (t + 1), g (s - k • e μ) ^ 2
          ≤ (N : ℝ) * ∑ k ∈ Finset.range (t + 1), g (s - k • e μ) ^ 2 := mul_le_mul_of_nonneg_right h6 h8
        _ ≤ (N : ℝ) * ∑ k ∈ Finset.range N, g (s - k • e μ) ^ 2 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg _)
  have hshift : ∀ k : ℕ, FS (fun s => g (s - k • e μ) ^ 2) := by
    intro k
    have h1 := (hgfs.shift (-(k • e μ))).sq
    simpa [sub_eq_add_neg] using h1
  have hsum : FS (fun s => (N : ℝ) * ∑ k ∈ Finset.range N, g (s - k • e μ) ^ 2) :=
    FS.const_mul _ (FS.sum _ _ (fun k _ => hshift k))
  calc nsq f = ∑ᶠ s, f s ^ 2 := rfl
    _ ≤ ∑ᶠ s, (N : ℝ) * ∑ k ∈ Finset.range N, g (s - k • e μ) ^ 2 :=
        finsum_le_finsum hf.sq hsum (fun s => hptw s)
    _ = (N : ℝ) * ∑ᶠ s, ∑ k ∈ Finset.range N, g (s - k • e μ) ^ 2 := fsum_cmul _ _
    _ = (N : ℝ) * ∑ k ∈ Finset.range N, ∑ᶠ s, g (s - k • e μ) ^ 2 := by
        rw [sum_finsum_comm _ _ (fun k _ => hshift k)]
    _ = (N : ℝ) * ∑ k ∈ Finset.range N, nsq g := by
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have := fsum_shift (fun s => g s ^ 2) (-(k • e μ))
        simpa [sub_eq_add_neg, nsq] using this
    _ = (N : ℝ) ^ 2 * nsq g := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring


/-! ### existence of the gauge -/

/-- extension by zero of a function on the box -/
def extB (N : ℕ) (φ : ↥(Vf N) → ℝ) : Site → ℝ := fun s => if h : s ∈ Vf N then φ ⟨s, h⟩ else 0

theorem extB_supp (N : ℕ) (φ : ↥(Vf N) → ℝ) : ∀ s, extB N φ s ≠ 0 → s ∈ Vf N := by
  intro s hs; by_contra h; simp [extB, h] at hs

theorem Dw_smul (N : ℕ) (μ : Fin 3) (c : ℝ) (f : Site → ℝ) :
    Dw N μ (fun s => c * f s) = fun s => c * Dw N μ f s := by
  funext s; simp only [Dw]; split_ifs <;> ring

def Tmap (N : ℕ) : (↥(Vf N) → ℝ) →ₗ[ℝ] (Fin 3 × ↥(Vf N) → ℝ) where
  toFun φ k := Dw N k.1 (extB N φ) k.2.val
  map_add' := by
    intro φ ψ
    funext k
    have h : extB N (φ + ψ) = fun s => extB N φ s + extB N ψ s := by
      funext s; by_cases h : s ∈ Vf N <;> simp [extB, h]
    have := congrFun (Dw_add N k.1 (extB N φ) (extB N ψ)) k.2.val
    simp only [Pi.add_apply]
    rw [h]; exact this
  map_smul' := by
    intro c φ
    funext k
    have h : extB N (c • φ) = fun s => c * extB N φ s := by
      funext s; by_cases h : s ∈ Vf N <;> simp [extB, h]
    have := congrFun (Dw_smul N k.1 c (extB N φ)) k.2.val
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [h]; exact this

theorem exists_gauge {N : ℕ} {X : Fld} (hX : SupL N X) :
    ∃ ψ : Site → ℝ, (∀ s, ψ s ≠ 0 → s ∈ Vf N) ∧
      ∀ φ : Site → ℝ, (∀ s, φ s ≠ 0 → s ∈ Vf N) → ∑ μ, ip (addG N X ψ μ) (Dw N μ φ) = 0 := by
  obtain ⟨u, hu⟩ := exists_orth (Tmap N) (fun k => X k.1 k.2.val)
  refine ⟨extB N u, extB_supp N u, fun φ hφ => ?_⟩
  have hX1 : SupL N (addG N X (extB N u)) := SupL_addG hX (extB_supp N u)
  have hv : extB N (fun s : ↥(Vf N) => φ s.val) = φ := by
    funext s
    by_cases h : s ∈ Vf N
    · simp [extB, h]
    · have : φ s = 0 := by by_contra h'; exact h (hφ s h')
      simp [extB, h, this]
  have h := hu (fun s : ↥(Vf N) => φ s.val)
  have hT1 : ∀ k : Fin 3 × ↥(Vf N), Tmap N u k = Dw N k.1 (extB N u) k.2.val := fun k => rfl
  have hT2 : ∀ k : Fin 3 × ↥(Vf N), Tmap N (fun s : ↥(Vf N) => φ s.val) k = Dw N k.1 φ k.2.val := by
    intro k; show Dw N k.1 (extB N (fun s : ↥(Vf N) => φ s.val)) k.2.val = _; rw [hv]
  simp only [hT1, hT2] at h
  rw [Fintype.sum_prod_type] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  unfold ip
  have hsub : Function.support (fun s => addG N X (extB N u) μ s * Dw N μ φ s) ⊆ ↑(Vf N) := by
    intro s hs
    have : addG N X (extB N u) μ s ≠ 0 := fun h0 => hs (by simp [h0])
    exact (hX1 μ s this).1
  rw [finsum_eq_sum_of_support_subset _ hsub]
  rw [← Finset.sum_coe_sort (Vf N)]
  rfl

theorem ip_delta (f : Site → ℝ) (t : Site) : ip f (fun s => if s = t then 1 else 0) = f t := by
  unfold ip
  rw [finsum_eq_single _ t (fun s hs => by simp [hs])]
  simp

theorem Ds_supp {N : ℕ} {X : Fld} (hX : SupL N X) (μ : Fin 3) (s : Site) (h : Ds μ (X μ) s ≠ 0) :
    s ∈ Vf N := by
  simp only [Ds] at h
  by_cases h0 : X μ s = 0
  · have h1 : X μ (s - e μ) ≠ 0 := by intro h1; apply h; rw [h1, h0]; ring
    obtain ⟨hv, hlt⟩ := hX μ _ h1
    have hv' := mem_Vf.mp hv
    refine mem_Vf.mpr (fun i => ?_)
    by_cases hi : i = μ
    · subst hi
      have := (hv' i).1
      have h2 := e_self' i s
      rw [h2] at hlt this
      exact ⟨by omega, by omega⟩
    · have := hv' i
      rw [e_ne' hi] at this
      exact this
  · exact (hX μ s h0).1

theorem Sdif_nonneg (N : ℕ) (X : Fld) : 0 ≤ Sdif N X :=
  Finset.sum_nonneg (fun μ _ => Finset.sum_nonneg (fun ν _ => by
    split_ifs
    · exact nsq_nonneg _
    · exact le_rfl))

theorem Sdiv_nonneg (X : Fld) : 0 ≤ Sdiv X := Finset.sum_nonneg (fun μ _ => nsq_nonneg _)

/-- **Step A.** -/
theorem stepA {N : ℕ} {X : Fld} (hX : SupL N X) :
    ∃ ψ : Site → ℝ, (∀ s, ψ s ≠ 0 → s ∈ Vf N) ∧ SupL N (addG N X ψ) ∧
      (∀ s, divF (addG N X ψ) s = 0) ∧ Ener N (addG N X ψ) = Ener N X ∧
      Sdif N (addG N X ψ) ≤ Ener N X ∧ Sdiv (addG N X ψ) ≤ Ener N X ∧
      ∑ μ, nsq (addG N X ψ μ) ≤ (N : ℝ) ^ 2 * Ener N X := by
  obtain ⟨ψ, hψ, horth⟩ := exists_gauge hX
  have hX1 : SupL N (addG N X ψ) := SupL_addG hX hψ
  have hdiv : ∀ t, divF (addG N X ψ) t = 0 := by
    intro t
    by_cases ht : t ∈ Vf N
    · set φ : Site → ℝ := fun s => if s = t then 1 else 0 with hφ
      have hφs : ∀ s, φ s ≠ 0 → s ∈ Vf N := by
        intro s hs
        by_cases hst : s = t
        · rw [hst]; exact ht
        · simp [hφ, hst] at hs
      have h1 := horth φ hφs
      have hφf : FS φ := FS.of_sub (Vf N).finite_toSet hφs
      have h2 : ∀ μ, ip (addG N X ψ μ) (Dw N μ φ) = Ds μ (addG N X ψ μ) t := by
        intro μ
        rw [ip_Dw_adj (hX1.fs μ) (hX1.live μ) hφf, ip_delta]
      simp only [h2] at h1
      simpa [divF, Fin.sum_univ_three] using h1
    · simp only [divF]
      refine Finset.sum_eq_zero (fun μ _ => ?_)
      by_contra hne
      exact ht (Ds_supp hX1 μ t hne)
  have hnsq0 : nsq (divF (addG N X ψ)) = 0 := by
    unfold nsq; simp [hdiv]
  have hid := identity1 hX1
  rw [hnsq0, Ener_addG] at hid
  have hE : Ener N (addG N X ψ) = Ener N X := Ener_addG ψ
  have h1 : Sdif N (addG N X ψ) ≤ Ener N X := by
    have := Sdiv_nonneg (addG N X ψ); linarith
  have h2 : Sdiv (addG N X ψ) ≤ Ener N X := by
    have := Sdif_nonneg N (addG N X ψ); linarith
  refine ⟨ψ, hψ, hX1, hdiv, hE, h1, h2, ?_⟩
  calc ∑ μ, nsq (addG N X ψ μ) ≤ ∑ μ, (N : ℝ) ^ 2 * nsq (Ds μ (addG N X ψ μ)) :=
        Finset.sum_le_sum (fun μ _ => nsq_le_Ds (hX1.fs μ) (hX1.live μ))
    _ = (N : ℝ) ^ 2 * Sdiv (addG N X ψ) := by rw [Sdiv, Finset.mul_sum]
    _ ≤ (N : ℝ) ^ 2 * Ener N X := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

end
end Cube
end UVLean
