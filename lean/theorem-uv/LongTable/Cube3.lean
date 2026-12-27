/- Reply 16, Step B (part 2): sums over embedded index boxes, `H_N ≤ 2 log (2N)`. No `sorry`. -/
import LongTable.Cube2
import LongTable.Trace2

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section

/-- a sum over an embedded finite box of a nonnegative finitely supported function is at most the `finsum` -/
theorem sum3_le_fsum (K A B : Finset ℕ) (φ : ℕ → ℕ → ℕ → Site)
    (inj : ∀ k a b k' a' b', φ k a b = φ k' a' b' → k = k' ∧ a = a' ∧ b = b')
    (h : Site → ℝ) (hnn : ∀ s, 0 ≤ h s) (hfs : FS h) :
    ∑ k ∈ K, ∑ a ∈ A, ∑ b ∈ B, h (φ k a b) ≤ ∑ᶠ s, h s := by
  classical
  have hinj : Function.Injective (fun x : ℕ × ℕ × ℕ => φ x.1 x.2.1 x.2.2) := by
    intro x y hxy
    obtain ⟨h1, h2, h3⟩ := inj _ _ _ _ _ _ hxy
    ext <;> simp [h1, h2, h3]
  have e1 : ∑ k ∈ K, ∑ a ∈ A, ∑ b ∈ B, h (φ k a b) = ∑ x ∈ K ×ˢ (A ×ˢ B), h (φ x.1 x.2.1 x.2.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_product]
  rw [e1, ← Finset.sum_image (f := h) (g := fun x : ℕ × ℕ × ℕ => φ x.1 x.2.1 x.2.2)
    (s := K ×ˢ (A ×ˢ B)) (fun x _ y _ hxy => hinj hxy)]
  rw [finsum_eq_sum_of_support_subset h (s := (K ×ˢ (A ×ˢ B)).image (fun x : ℕ × ℕ × ℕ => φ x.1 x.2.1 x.2.2) ∪ hfs.toFinset)
    (fun s hs => by
      rw [Finset.mem_coe, Finset.mem_union]; right; exact (Set.Finite.mem_toFinset hfs).mpr hs)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun s _ _ => hnn s)

theorem Hn_le (N : ℕ) (hN : 1 ≤ N) : Hn N ≤ 2 * Real.log (2 * N) := by
  have h1 : Hn N ≤ 1 + Real.log N := by
    have := harmonic_le_one_add_log N
    have e : Hn N = ((harmonic N : ℚ) : ℝ) := by
      unfold Hn harmonic
      push_cast
      refine Finset.sum_congr rfl (fun r _ => ?_)
      push_cast; ring
    rw [e]; exact this
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have : Real.log (2 * N) = Real.log 2 + Real.log N := Real.log_mul (by norm_num) hNpos.ne'
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  rw [this]; linarith


theorem FS.Dw {N : ℕ} {f : Site → ℝ} (hf : FS f) (α : Fin 3) : FS (Dw N α f) := by
  have := (hf.shift (e α)).sub hf
  refine FS.of_sub this (fun s hs => ?_)
  intro hz
  apply hs
  simp only [Function.mem_support, not_not] at hz
  simp only [_root_.UVLean.Cube.Dw]; split_ifs
  · exact hz
  · rfl

/-- plane coordinate: from the corner (`σ = true`: 0, `σ = false`: N) inwards -/
def cc (N : ℕ) (σ : Bool) (a : ℕ) : ℤ := if σ then (a : ℤ) else (N : ℤ) - a

/-- site of the plane `s_γ = k` with plane coordinates `(a, b)` measured from the corner `(σα, σβ)` -/
def pt (N : ℕ) (γ α β : Fin 3) (σα σβ : Bool) (k a b : ℕ) : Site :=
  (k : ℤ) • e γ + cc N σα a • e α + cc N σβ b • e β

theorem pt_γ {N : ℕ} {γ α β : Fin 3} (hγα : γ ≠ α) (hγβ : γ ≠ β) (σα σβ : Bool) (k a b : ℕ) :
    pt N γ α β σα σβ k a b γ = k := by
  simp [pt, e, Pi.single_apply, hγα, hγβ]
theorem pt_α {N : ℕ} {γ α β : Fin 3} (hγα : γ ≠ α) (hαβ : α ≠ β) (σα σβ : Bool) (k a b : ℕ) :
    pt N γ α β σα σβ k a b α = cc N σα a := by
  simp [pt, e, Pi.single_apply, hγα.symm, hαβ]
theorem pt_β {N : ℕ} {γ α β : Fin 3} (hγβ : γ ≠ β) (hαβ : α ≠ β) (σα σβ : Bool) (k a b : ℕ) :
    pt N γ α β σα σβ k a b β = cc N σβ b := by
  simp [pt, e, Pi.single_apply, hγβ.symm, hαβ.symm]

theorem pt_inj {N : ℕ} {γ α β : Fin 3} (hγα : γ ≠ α) (hγβ : γ ≠ β) (hαβ : α ≠ β) (σα σβ : Bool)
    {k a b k' a' b' : ℕ}
    (h : pt N γ α β σα σβ k a b = pt N γ α β σα σβ k' a' b') : k = k' ∧ a = a' ∧ b = b' := by
  have h1 := congrFun h γ
  have h2 := congrFun h α
  have h3 := congrFun h β
  rw [pt_γ hγα hγβ, pt_γ hγα hγβ] at h1
  rw [pt_α hγα hαβ, pt_α hγα hαβ] at h2
  rw [pt_β hγβ hαβ, pt_β hγβ hαβ] at h3
  refine ⟨by exact_mod_cast h1, ?_, ?_⟩
  · unfold cc at h2; cases σα <;> simp at h2 <;> omega
  · unfold cc at h3; cases σβ <;> simp at h3 <;> omega

/-- stepping in the `α` plane coordinate -/
theorem pt_succ_α {N : ℕ} {γ α β : Fin 3} (hγα : γ ≠ α) (hαβ : α ≠ β) (σα σβ : Bool) (k a b : ℕ) :
    pt N γ α β σα σβ k (a + 1) b = pt N γ α β σα σβ k a b + (if σα then e α else - e α) := by
  funext i
  by_cases hi : i = α
  · subst hi
    cases σα <;> simp [pt, cc, e, Pi.single_apply, hγα.symm, hαβ] <;> ring
  · cases σα <;> simp [pt, cc, e, Pi.single_apply, hi]


theorem G1_bound {N : ℕ} {γ α β : Fin 3} (hγα : γ ≠ α) (hγβ : γ ≠ β) (hαβ : α ≠ β) (σα σβ : Bool)
    {f : Site → ℝ} (hf : FS f) :
    ∑ k ∈ range N, ∑ a ∈ range N, ∑ b ∈ range (N + 1),
      (f (pt N γ α β σα σβ k (a + 1) b) - f (pt N γ α β σα σβ k a b)) ^ 2 ≤ nsq (Dw N α f) := by
  set base : ℕ → ℕ → ℕ → Site := fun k a b =>
    if σα then pt N γ α β σα σβ k a b else pt N γ α β σα σβ k (a + 1) b with hbase
  have key : ∀ k a b, a < N →
      (f (pt N γ α β σα σβ k (a + 1) b) - f (pt N γ α β σα σβ k a b)) ^ 2 = (Dw N α f (base k a b)) ^ 2 := by
    intro k a b ha
    have hs := pt_succ_α (N := N) hγα hαβ σα σβ k a b
    cases σα
    · have hb : base k a b = pt N γ α β false σβ k (a + 1) b := by simp [hbase]
      have hα : pt N γ α β false σβ k (a + 1) b α = (N : ℤ) - ((a + 1 : ℕ) : ℤ) := by
        rw [pt_α hγα hαβ]; simp [cc]
      have hw : 0 ≤ pt N γ α β false σβ k (a + 1) b α ∧ pt N γ α β false σβ k (a + 1) b α < (N : ℤ) := by
        rw [hα]; push_cast; omega
      have hs' : pt N γ α β false σβ k a b = pt N γ α β false σβ k (a + 1) b + e α := by
        have := hs; simp at this; rw [this]; abel
      rw [hb]
      simp only [Dw]
      rw [if_pos hw, ← hs']; ring
    · have hb : base k a b = pt N γ α β true σβ k a b := by simp [hbase]
      have hα : pt N γ α β true σβ k a b α = (a : ℤ) := by
        rw [pt_α hγα hαβ]; simp [cc]
      have hw : 0 ≤ pt N γ α β true σβ k a b α ∧ pt N γ α β true σβ k a b α < (N : ℤ) := by
        rw [hα]; exact ⟨by positivity, by exact_mod_cast ha⟩
      have hs' : pt N γ α β true σβ k (a + 1) b = pt N γ α β true σβ k a b + e α := by
        have := hs; simpa using this
      rw [hb]
      simp only [Dw]
      rw [if_pos hw, ← hs']
  have hinj : ∀ k a b k' a' b', base k a b = base k' a' b' → k = k' ∧ a = a' ∧ b = b' := by
    intro k a b k' a' b' h
    cases σα
    · simp only [hbase, Bool.false_eq_true, if_false] at h
      obtain ⟨h1, h2, h3⟩ := pt_inj hγα hγβ hαβ false σβ h
      exact ⟨h1, by omega, h3⟩
    · simp only [hbase, if_true] at h
      exact pt_inj hγα hγβ hαβ true σβ h
  calc _ = ∑ k ∈ range N, ∑ a ∈ range N, ∑ b ∈ range (N + 1), (Dw N α f (base k a b)) ^ 2 := by
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b _ => ?_)))
        exact key k a b (Finset.mem_range.mp ha)
    _ ≤ ∑ᶠ s, (Dw N α f s) ^ 2 :=
        sum3_le_fsum (range N) (range N) (range (N + 1)) base hinj (fun s => (Dw N α f s) ^ 2)
          (fun s => sq_nonneg _) (hf.Dw α).sq

theorem pt_swap (N : ℕ) (γ α β : Fin 3) (σα σβ : Bool) (k a b : ℕ) :
    pt N γ α β σα σβ k a b = pt N γ β α σβ σα k b a := by
  unfold pt; abel

/-- **Corner trace** summed over the planes: the edge sum. -/
theorem corner_trace {N : ℕ} (hN : 1 ≤ N) {γ α β : Fin 3} (hγα : γ ≠ α) (hγβ : γ ≠ β) (hαβ : α ≠ β)
    (σα σβ : Bool) {f : Site → ℝ} (hf : FS f) :
    ∑ k ∈ range N, f (pt N γ α β σα σβ k 0 0) ^ 2 ≤
      8 / (N : ℝ) ^ 2 * nsq f + 4 * Hn N * (nsq (Dw N α f) + nsq (Dw N β f)) := by
  have hper : ∀ k ∈ range N, f (pt N γ α β σα σβ k 0 0) ^ 2 ≤
      8 / (N : ℝ) ^ 2 * (∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), f (pt N γ α β σα σβ k a b) ^ 2) +
      4 * Hn N * ((∑ a ∈ range N, ∑ b ∈ range (N + 1),
          (f (pt N γ α β σα σβ k (a + 1) b) - f (pt N γ α β σα σβ k a b)) ^ 2) +
        (∑ a ∈ range (N + 1), ∑ b ∈ range N,
          (f (pt N γ α β σα σβ k a (b + 1)) - f (pt N γ α β σα σβ k a b)) ^ 2)) := fun k _ =>
    trace2 N hN (fun a b => f (pt N γ α β σα σβ k a b))
  have hHn : 0 ≤ Hn N := Finset.sum_nonneg (fun r _ => by positivity)
  have hW : ∑ k ∈ range N, ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), f (pt N γ α β σα σβ k a b) ^ 2 ≤ nsq f :=
    sum3_le_fsum (range N) (range (N + 1)) (range (N + 1)) (pt N γ α β σα σβ)
      (fun k a b k' a' b' h => pt_inj hγα hγβ hαβ σα σβ h) (fun s => f s ^ 2) (fun s => sq_nonneg _) hf.sq
  have hG1 := G1_bound (N := N) hγα hγβ hαβ σα σβ hf
  have hG2 : ∑ k ∈ range N, ∑ a ∈ range (N + 1), ∑ b ∈ range N,
      (f (pt N γ α β σα σβ k a (b + 1)) - f (pt N γ α β σα σβ k a b)) ^ 2 ≤ nsq (Dw N β f) := by
    have h := G1_bound (N := N) hγβ hγα hαβ.symm σβ σα hf
    have e1 : ∀ k, ∑ a ∈ range (N + 1), ∑ b ∈ range N,
        (f (pt N γ α β σα σβ k a (b + 1)) - f (pt N γ α β σα σβ k a b)) ^ 2 =
        ∑ b ∈ range N, ∑ a ∈ range (N + 1),
        (f (pt N γ β α σβ σα k (b + 1) a) - f (pt N γ β α σβ σα k b a)) ^ 2 := by
      intro k
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
      rw [pt_swap N γ α β σα σβ k a b, pt_swap N γ α β σα σβ k a (b + 1)]
    simp only [e1]; exact h
  calc ∑ k ∈ range N, f (pt N γ α β σα σβ k 0 0) ^ 2
      ≤ ∑ k ∈ range N, (8 / (N : ℝ) ^ 2 * (∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), f (pt N γ α β σα σβ k a b) ^ 2) +
      4 * Hn N * ((∑ a ∈ range N, ∑ b ∈ range (N + 1),
          (f (pt N γ α β σα σβ k (a + 1) b) - f (pt N γ α β σα σβ k a b)) ^ 2) +
        (∑ a ∈ range (N + 1), ∑ b ∈ range N,
          (f (pt N γ α β σα σβ k a (b + 1)) - f (pt N γ α β σα σβ k a b)) ^ 2))) := Finset.sum_le_sum hper
    _ = 8 / (N : ℝ) ^ 2 * (∑ k ∈ range N, ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), f (pt N γ α β σα σβ k a b) ^ 2) +
        4 * Hn N * ((∑ k ∈ range N, ∑ a ∈ range N, ∑ b ∈ range (N + 1),
          (f (pt N γ α β σα σβ k (a + 1) b) - f (pt N γ α β σα σβ k a b)) ^ 2) +
        (∑ k ∈ range N, ∑ a ∈ range (N + 1), ∑ b ∈ range N,
          (f (pt N γ α β σα σβ k a (b + 1)) - f (pt N γ α β σα σβ k a b)) ^ 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by
        have hN2 : (0 : ℝ) ≤ 8 / (N : ℝ) ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_left hW hN2
        have h2 := mul_le_mul_of_nonneg_left (add_le_add hG1 hG2) (by positivity : (0 : ℝ) ≤ 4 * Hn N)
        linarith


/-- 1D trace: `v(0)² ≤ 2/(N+1) Σ v² + 2N Σ (Δv)²` -/
theorem trace1 (N : ℕ) (v : ℕ → ℝ) :
    v 0 ^ 2 ≤ 2 / ((N : ℝ) + 1) * ∑ t ∈ range (N + 1), v t ^ 2 +
      2 * N * ∑ t ∈ range N, (v (t + 1) - v t) ^ 2 := by
  set D := ∑ t ∈ range N, (v (t + 1) - v t) ^ 2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hpt : ∀ t ∈ range (N + 1), v 0 ^ 2 ≤ 2 * v t ^ 2 + 2 * N * D := by
    intro t ht
    have ht' : t ≤ N := by have := Finset.mem_range.mp ht; omega
    have h1 : v t - v 0 = ∑ j ∈ range t, (v (j + 1) - v j) := (Finset.sum_range_sub v t).symm
    have h2 := sq_sum_le_card_mul_sum_sq (s := range t) (f := fun j => v (j + 1) - v j)
    rw [Finset.card_range] at h2
    have h3 : ∑ j ∈ range t, (v (j + 1) - v j) ^ 2 ≤ D :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht') (fun _ _ _ => sq_nonneg _)
    have h4 : (t : ℝ) ≤ N := by exact_mod_cast ht'
    have h5 : (v t - v 0) ^ 2 ≤ N * D := by
      rw [h1]
      calc _ ≤ (t : ℝ) * ∑ j ∈ range t, (v (j + 1) - v j) ^ 2 := h2
        _ ≤ (t : ℝ) * D := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
        _ ≤ N * D := mul_le_mul_of_nonneg_right h4 hD0
    nlinarith [sq_nonneg (v t + (v t - v 0))]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, Finset.card_range, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range] at hsum
  simp only [nsmul_eq_mul] at hsum
  push_cast at hsum
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, ← sub_nonneg]
  have : 2 * (∑ t ∈ range (N + 1), v t ^ 2) / ((N : ℝ) + 1) + 2 * N * D - v 0 ^ 2 =
      (2 * (∑ t ∈ range (N + 1), v t ^ 2) + ((N : ℝ) + 1) * (2 * N * D) - ((N : ℝ) + 1) * v 0 ^ 2) / ((N : ℝ) + 1) := by
    field_simp
  rw [this]
  exact div_nonneg (by nlinarith [hsum]) hN1.le

/-- the face trace, summed over the links of one face in direction `γ` -/
theorem face_trace {N : ℕ} {γ α β : Fin 3} (hγα : γ ≠ α) (hγβ : γ ≠ β) (hαβ : α ≠ β)
    (σα σβ : Bool) {f : Site → ℝ} (hf : FS f) :
    ∑ k ∈ range N, ∑ b ∈ range (N + 1), f (pt N γ α β σα σβ k 0 b) ^ 2 ≤
      2 / ((N : ℝ) + 1) * nsq f + 2 * N * nsq (Dw N α f) := by
  have hper : ∀ k ∈ range N, ∀ b ∈ range (N + 1), f (pt N γ α β σα σβ k 0 b) ^ 2 ≤
      2 / ((N : ℝ) + 1) * (∑ t ∈ range (N + 1), f (pt N γ α β σα σβ k t b) ^ 2) +
      2 * N * ∑ t ∈ range N, (f (pt N γ α β σα σβ k (t + 1) b) - f (pt N γ α β σα σβ k t b)) ^ 2 :=
    fun k _ b _ => trace1 N (fun t => f (pt N γ α β σα σβ k t b))
  have hW : ∑ k ∈ range N, ∑ t ∈ range (N + 1), ∑ b ∈ range (N + 1), f (pt N γ α β σα σβ k t b) ^ 2 ≤ nsq f :=
    sum3_le_fsum (range N) (range (N + 1)) (range (N + 1)) (pt N γ α β σα σβ)
      (fun k a b k' a' b' h => pt_inj hγα hγβ hαβ σα σβ h) (fun s => f s ^ 2) (fun s => sq_nonneg _) hf.sq
  have hG := G1_bound (N := N) hγα hγβ hαβ σα σβ hf
  have hG' : ∑ k ∈ range N, ∑ b ∈ range (N + 1), ∑ t ∈ range N,
      (f (pt N γ α β σα σβ k (t + 1) b) - f (pt N γ α β σα σβ k t b)) ^ 2 ≤ nsq (Dw N α f) := by
    refine le_trans (le_of_eq ?_) hG
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]
  have hW' : ∑ k ∈ range N, ∑ b ∈ range (N + 1), ∑ t ∈ range (N + 1), f (pt N γ α β σα σβ k t b) ^ 2 ≤ nsq f := by
    refine le_trans (le_of_eq ?_) hW
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]
  calc ∑ k ∈ range N, ∑ b ∈ range (N + 1), f (pt N γ α β σα σβ k 0 b) ^ 2
      ≤ ∑ k ∈ range N, ∑ b ∈ range (N + 1), (2 / ((N : ℝ) + 1) * (∑ t ∈ range (N + 1), f (pt N γ α β σα σβ k t b) ^ 2) +
      2 * N * ∑ t ∈ range N, (f (pt N γ α β σα σβ k (t + 1) b) - f (pt N γ α β σα σβ k t b)) ^ 2) :=
        Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun b hb => hper k hk b hb))
    _ = 2 / ((N : ℝ) + 1) * (∑ k ∈ range N, ∑ b ∈ range (N + 1), ∑ t ∈ range (N + 1), f (pt N γ α β σα σβ k t b) ^ 2) +
        2 * N * (∑ k ∈ range N, ∑ b ∈ range (N + 1), ∑ t ∈ range N,
          (f (pt N γ α β σα σβ k (t + 1) b) - f (pt N γ α β σα σβ k t b)) ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_left hW' (by positivity : (0 : ℝ) ≤ 2 / ((N : ℝ) + 1))
        have h2 := mul_le_mul_of_nonneg_left hG' (by positivity : (0 : ℝ) ≤ 2 * N)
        linarith


/-- the sum of `X_μ²` over the links of the 12 edges of the cell (base corner `0`) -/
def edgeSum (N : ℕ) (X : Fld) : ℝ :=
  ∑ μ : Fin 3, ∑ σα : Bool, ∑ σβ : Bool, ∑ k ∈ range N, X μ (pt N μ (μ + 1) (μ + 2) σα σβ k 0 0) ^ 2

theorem fin3_ne1 : ∀ μ : Fin 3, μ ≠ μ + 1 := by decide
theorem fin3_ne2 : ∀ μ : Fin 3, μ ≠ μ + 2 := by decide
theorem fin3_ne12 : ∀ μ : Fin 3, μ + 1 ≠ μ + 2 := by decide

theorem edge_dir {N : ℕ} (hN : 1 ≤ N) (μ : Fin 3) {f : Site → ℝ} (hf : FS f) :
    ∑ σα : Bool, ∑ σβ : Bool, ∑ k ∈ range N, f (pt N μ (μ + 1) (μ + 2) σα σβ k 0 0) ^ 2 ≤
      4 * (8 / (N : ℝ) ^ 2 * nsq f + 4 * Hn N * (nsq (Dw N (μ + 1) f) + nsq (Dw N (μ + 2) f))) := by
  have h := fun σα σβ => corner_trace hN (fin3_ne1 μ) (fin3_ne2 μ) (fin3_ne12 μ) σα σβ hf
  simp only [Fintype.sum_bool]
  have := h true true; have := h true false; have := h false true; have := h false false
  linarith

theorem edge_bound {N : ℕ} (hN : 1 ≤ N) {X : Fld} (hf : ∀ μ, FS (X μ)) :
    edgeSum N X ≤ 4 * (8 / (N : ℝ) ^ 2 * ∑ μ, nsq (X μ) + 4 * Hn N * Sdif N X) := by
  have h := fun μ => edge_dir hN μ (hf μ)
  have hS : Sdif N X = ∑ μ : Fin 3, (nsq (Dw N (μ + 1) (X μ)) + nsq (Dw N (μ + 2) (X μ))) := by
    simp only [Sdif, Fin.sum_univ_three]
    simp [Fin.ext_iff]
    ring
  unfold edgeSum
  calc _ ≤ ∑ μ : Fin 3, 4 * (8 / (N : ℝ) ^ 2 * nsq (X μ) + 4 * Hn N * (nsq (Dw N (μ + 1) (X μ)) + nsq (Dw N (μ + 2) (X μ)))) :=
        Finset.sum_le_sum (fun μ _ => h μ)
    _ = _ := by
        rw [hS]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]


theorem Ener_nonneg (N : ℕ) (X : Fld) : 0 ≤ Ener N X :=
  Finset.sum_nonneg (fun μ _ => Finset.sum_nonneg (fun ν _ => by
    split_ifs
    · exact nsq_nonneg _
    · exact le_rfl))

theorem fin3_third (γ α : Fin 3) (h : γ ≠ α) : γ ≠ -(γ + α) ∧ α ≠ -(γ + α) := by
  revert γ α; decide

/-- the sum of `X_γ²` over the links of the face `{s_α = 0 or N}` (tangent directions `γ ≠ α`) -/
def faceSum (N : ℕ) (X : Fld) (α : Fin 3) (σα : Bool) : ℝ :=
  ∑ γ : Fin 3, if γ ≠ α then ∑ k ∈ range N, ∑ b ∈ range (N + 1),
    X γ (pt N γ α (-(γ + α)) σα true k 0 b) ^ 2 else 0

theorem face_bound {N : ℕ} {X : Fld} (hf : ∀ μ, FS (X μ)) (α : Fin 3) (σα : Bool) :
    faceSum N X α σα ≤ 2 / ((N : ℝ) + 1) * ∑ μ, nsq (X μ) + 2 * N * Sdif N X := by
  have hper : ∀ γ : Fin 3, (if γ ≠ α then ∑ k ∈ range N, ∑ b ∈ range (N + 1),
      X γ (pt N γ α (-(γ + α)) σα true k 0 b) ^ 2 else 0) ≤
      2 / ((N : ℝ) + 1) * nsq (X γ) + 2 * N * (if γ ≠ α then nsq (Dw N α (X γ)) else 0) := by
    intro γ
    by_cases h : γ ≠ α
    · obtain ⟨h1, h2⟩ := fin3_third γ α h
      rw [if_pos h, if_pos h]
      exact face_trace h h1 h2 (σα := σα) (σβ := true) (hf γ)
    · rw [if_neg h, if_neg h]
      have := nsq_nonneg (X γ)
      have : (0:ℝ) ≤ 2 / ((N : ℝ) + 1) := by positivity
      nlinarith
  have hsum := Finset.sum_le_sum (fun γ (_ : γ ∈ (Finset.univ : Finset (Fin 3))) => hper γ)
  have hD : ∑ γ : Fin 3, (if γ ≠ α then nsq (Dw N α (X γ)) else 0) ≤ Sdif N X := by
    unfold Sdif
    refine Finset.sum_le_sum (fun γ _ => ?_)
    by_cases h : γ ≠ α
    · rw [if_pos h]
      have := Finset.single_le_sum (f := fun ν => if γ ≠ ν then nsq (Dw N ν (X γ)) else 0)
        (fun ν _ => by split_ifs; exact nsq_nonneg _; exact le_rfl) (Finset.mem_univ α)
      simpa [h] using this
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun ν _ => by split_ifs; exact nsq_nonneg _; exact le_rfl)
  unfold faceSum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * N)
  linarith

theorem log4_gt : (1 : ℝ) < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- **Step B** (per cell, base corner `0`): after the gauge of Step A -/
theorem stepB {N : ℕ} (hN : 2 ≤ N) {X : Fld} (hX : SupL N X) :
    ∃ ψ : Site → ℝ, (∀ s, ψ s ≠ 0 → s ∈ Vf N) ∧ SupL N (addG N X ψ) ∧
      (∀ s, divF (addG N X ψ) s = 0) ∧ Ener N (addG N X ψ) = Ener N X ∧
      ∑ μ, nsq (addG N X ψ μ) ≤ (N : ℝ) ^ 2 * Ener N X ∧
      edgeSum N (addG N X ψ) ≤ 64 * Real.log (2 * N) * Ener N X ∧
      (∀ (α : Fin 3) (σα : Bool), faceSum N (addG N X ψ) α σα ≤ 4 * N * Ener N X) := by
  obtain ⟨ψ, hψ, hS, hd, hE, hSd, hSv, hn⟩ := stepA hX
  refine ⟨ψ, hψ, hS, hd, hE, hn, ?_, ?_⟩
  · have hfs : ∀ μ, FS (addG N X ψ μ) := fun μ => hS.fs μ
    have h1 := edge_bound (by omega : 1 ≤ N) hfs
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hE0 : 0 ≤ Ener N X := by
      rw [← hE]; exact Ener_nonneg N _
    have hH := Hn_le N (by omega)
    have hlog : (1 : ℝ) < Real.log (2 * N) := by
      refine lt_of_lt_of_le log4_gt (Real.log_le_log (by norm_num) ?_)
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hA : 8 / (N : ℝ) ^ 2 * ∑ μ, nsq (addG N X ψ μ) ≤ 8 * Ener N X := by
      calc _ ≤ 8 / (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * Ener N X) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 8 * Ener N X := by field_simp
    have hHn0 : 0 ≤ Hn N := by unfold Hn; exact Finset.sum_nonneg (fun _ _ => by positivity)
    have hB : 4 * Hn N * Sdif N (addG N X ψ) ≤ 4 * (2 * Real.log (2 * N)) * Ener N X := by
      calc _ ≤ 4 * Hn N * Ener N X := mul_le_mul_of_nonneg_left hSd (by positivity)
        _ ≤ 4 * (2 * Real.log (2 * N)) * Ener N X :=
            mul_le_mul_of_nonneg_right (by linarith) hE0
    nlinarith [mul_le_mul_of_nonneg_right hlog.le hE0]
  · intro α σα
    have h1 := face_bound (N := N) (fun μ => hS.fs μ) α σα
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hE0 : 0 ≤ Ener N X := by rw [← hE]; exact Ener_nonneg N _
    have hA : 2 / ((N : ℝ) + 1) * ∑ μ, nsq (addG N X ψ μ) ≤ 2 * N * Ener N X := by
      calc _ ≤ 2 / ((N : ℝ) + 1) * ((N : ℝ) ^ 2 * Ener N X) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ ≤ 2 * N * Ener N X := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg hNpos.le hE0]
    have hB : 2 * (N : ℝ) * Sdif N (addG N X ψ) ≤ 2 * N * Ener N X :=
      mul_le_mul_of_nonneg_left hSd (by positivity)
    linarith

end
end Cube
end UVLean
