/- Job B (reply 13), module 7b: the parameters `ℓ, r₁, r, N₁, N, k` and the meshes `b_i`, `g_i`. -/
import LongTable.Exponents
import LongTable.SLModule8

open Set

namespace UVLean
namespace Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `ℓ = log₂(1/a)`. -/
noncomputable def ell (a : ℝ) : ℝ := Real.logb 2 (1 / a)
/-- `r₁ = ⌈n₁ ℓ⌉`. -/
noncomputable def r1 (a : ℝ) : ℕ := ⌈(n1 : ℝ) * ell a⌉₊
/-- `r = ⌈n ℓ⌉`. -/
noncomputable def rr (a : ℝ) : ℕ := ⌈(nn : ℝ) * ell a⌉₊
/-- `N₁ = 2^{r₁}`. -/
noncomputable def N1 (a : ℝ) : ℕ := 2 ^ r1 a
/-- `N = 2^{r}`. -/
noncomputable def NN (a : ℝ) : ℕ := 2 ^ rr a
/-- `k` = the least integer `≥ 1` with `r₁ + k r ≥ (1 - ε) ℓ`. -/
noncomputable def kk (a : ℝ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ (1 - (eps : ℝ)) * ell a ≤ r1 a + k * rr a}

/-- `S(a)`, as in module 8 (`C_S = 2K + 14`). -/
noncomputable abbrev S (K : ℕ) (a : ℝ) : ℕ := Sfun (2 * K + 14) a

/-- Meshes `b₀ = a`, `b₁ = N₁ a`, `b_{i+1} = N b_i`. -/
noncomputable def mesh (a : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => N1 a * a
  | (i + 2) => NN a * mesh a (i + 1)

/-- `g_i = √b_i`. -/
noncomputable def gg (a : ℝ) (i : ℕ) : ℝ := Real.sqrt (mesh a i)

theorem ell_pos {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : 0 < ell a := by
  unfold ell
  exact Real.logb_pos (by norm_num) (by rw [lt_div_iff₀ ha]; linarith)

theorem rr_pos {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : 1 ≤ rr a := by
  have h := ell_pos ha ha1
  have hn : (0 : ℝ) < nn := by norm_num [nn, eps, n1]
  unfold rr
  exact Nat.one_le_iff_ne_zero.2 (by
    intro h0
    have := Nat.ceil_eq_zero.1 h0
    have : 0 < (nn : ℝ) * ell a := by positivity
    linarith)

/-- `k` is well defined and is the least such integer. -/
theorem kk_spec {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (1 ≤ kk a ∧ (1 - (eps : ℝ)) * ell a ≤ r1 a + kk a * rr a) ∧
      ∀ k : ℕ, 1 ≤ k → (1 - (eps : ℝ)) * ell a ≤ r1 a + k * rr a → kk a ≤ k := by
  have hr := rr_pos ha ha1
  have hne : {k : ℕ | 1 ≤ k ∧ (1 - (eps : ℝ)) * ell a ≤ r1 a + k * rr a}.Nonempty := by
    refine ⟨⌈(1 - (eps : ℝ)) * ell a⌉₊ + 1, by omega, ?_⟩
    have h1 := Nat.le_ceil ((1 - (eps : ℝ)) * ell a)
    have h2 : ((⌈(1 - (eps : ℝ)) * ell a⌉₊ + 1 : ℕ) : ℝ) ≤ ((⌈(1 - (eps : ℝ)) * ell a⌉₊ + 1 : ℕ) : ℝ) * rr a := by
      have : (1 : ℝ) ≤ rr a := by exact_mod_cast hr
      nlinarith [Nat.cast_nonneg (α := ℝ) (⌈(1 - (eps : ℝ)) * ell a⌉₊ + 1)]
    push_cast at h2 ⊢
    have : (0 : ℝ) ≤ r1 a := Nat.cast_nonneg _
    linarith
  refine ⟨Nat.sInf_mem hne, fun k hk1 hk2 => Nat.sInf_le ⟨hk1, hk2⟩⟩

/-- `k ≤ k_max` (from `Exponents.block_count`). -/
theorem kk_le_kmax {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : kk a ≤ kmax := by
  obtain ⟨⟨hk1, hk2⟩, hmin⟩ := kk_spec ha ha1
  have hℓ := ell_pos ha ha1
  refine (block_count hℓ (r₁ := r1 a) (r := rr a) (k := kk a) ?_ ?_ ?_ hk1 ?_).1
  · exact Nat.le_ceil _
  · exact Nat.ceil_lt_add_one (by
      have : (0 : ℝ) ≤ n1 := by norm_num [n1]
      positivity)
  · exact Nat.le_ceil _
  · intro h2
    by_contra hcon
    push_neg at hcon
    have := hmin (kk a - 1) (by omega) (by
      have e : ((kk a - 1 : ℕ) : ℝ) ≤ ((kk a - 1 : ℕ) : ℝ) := le_rfl
      exact hcon)
    omega

theorem mesh_pos {a : ℝ} (ha : 0 < a) : ∀ i, 0 < mesh a i
  | 0 => ha
  | 1 => by unfold mesh N1; positivity
  | (i + 2) => by
      unfold mesh NN
      have := mesh_pos ha (i + 1)
      positivity

end Params
end UVLean
