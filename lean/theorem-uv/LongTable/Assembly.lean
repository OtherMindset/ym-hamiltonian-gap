/- Theorem UV, module 2: the statement and the abstract assembly (Part H).
  `Z : ℝ → ℕ → ℝ → ℝ` is any function (λ, side L, time T) ↦ Z(λ, L, T). The final theorem about the concrete
  `Z` of Section 3.2 comes later; here only the interface of Part H is fixed:

  (a) for large j, log Z_j(T_s) - log Z_{j+1}(T_s) = G_s + O(2^{-θ j}), s = 1, 2, where the constants satisfy
      G_2 = 8 G_1 (the constant per cell times the number of cells, and |T_2| = 8|T_1|);
  (b) for each fixed j, Δ_{j+1} - Δ_j is bounded uniformly in λ₀ ∈ [1,4] (continuity on a compact set).

  Then Theorem UV follows. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

open Set Finset

namespace UVLean

def lam (l0 : ℝ) (j : ℕ) : ℝ := 4 ^ j * l0

noncomputable def Delta (Z : ℝ → ℕ → ℝ → ℝ) (l0 T : ℝ) (L0 j : ℕ) : ℝ :=
  8 * Real.log (Z (lam l0 j) (2 ^ j * L0) T)
    - Real.log (Z (lam l0 j) (2 * (2 ^ j * L0)) (2 * T))

/-- **Theorem UV** (the statement of Section 3.3; `T` is the same for all j). -/
def TheoremUV (Z : ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∃ c0 > 0, ∀ c ∈ Set.Icc (c0 / 8) (c0 / 2),
    ∀ L0 M0 : ℕ, 0 < L0 → 0 < M0 → Even L0 → Even M0 →
      ∃ C θ : ℝ, 0 < θ ∧ ∀ l0 ∈ Set.Icc (1 : ℝ) 4, ∀ j : ℕ,
        |Delta Z l0 (M0 * c / Real.sqrt l0) L0 (j + 1)
          - Delta Z l0 (M0 * c / Real.sqrt l0) L0 j|
        ≤ C * (2 : ℝ) ^ (-(θ * j))

/-- `log Z_j(T_s)`: the torus `T_s` has spatial side `s L_j` and time `s T`. -/
noncomputable def logZ (Z : ℝ → ℕ → ℝ → ℝ) (s : ℕ) (l0 T : ℝ) (L0 j : ℕ) : ℝ :=
  Real.log (Z (lam l0 j) (s * (2 ^ j * L0)) (s * T))

theorem Delta_eq (Z : ℝ → ℕ → ℝ → ℝ) (l0 T : ℝ) (L0 j : ℕ) :
    Delta Z l0 T L0 j = 8 * logZ Z 1 l0 T L0 j - logZ Z 2 l0 T L0 j := by
  unfold Delta logZ
  simp

/-- The pointwise step: constants proportional to the volume (`|T₂| = 8|T₁|`) cancel. -/
theorem delta_diff_le {a b G E : ℝ} (ha : |a - G| ≤ E) (hb : |b - 8 * G| ≤ E) :
    |8 * a - b| ≤ 9 * E := by
  rw [abs_le] at *
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

/-- `Δ_j - Δ_{j+1}` in terms of the two differences of `log Z`. -/
theorem Delta_diff (Z : ℝ → ℕ → ℝ → ℝ) (l0 T : ℝ) (L0 j : ℕ) :
    Delta Z l0 T L0 j - Delta Z l0 T L0 (j + 1) =
      8 * (logZ Z 1 l0 T L0 j - logZ Z 1 l0 T L0 (j + 1)) -
        (logZ Z 2 l0 T L0 j - logZ Z 2 l0 T L0 (j + 1)) := by
  rw [Delta_eq, Delta_eq]; ring

/-- **Assembly.** Interface (a), (b) above implies Theorem UV. The data `T = M₀ c/√λ₀` is the one of
the theorem; `c₀` and the range of `c` come from Theorem E1 and are part of the hypothesis. -/
theorem assembly (Z : ℝ → ℕ → ℝ → ℝ)
    (h : ∃ c0 > 0, ∀ c ∈ Set.Icc (c0 / 8) (c0 / 2),
      ∀ L0 M0 : ℕ, 0 < L0 → 0 < M0 → Even L0 → Even M0 →
        ∃ θ C₁ : ℝ, 0 < θ ∧ ∃ j₀ : ℕ,
          (∀ l0 ∈ Set.Icc (1 : ℝ) 4, ∀ j : ℕ, j₀ ≤ j → ∃ G : ℝ,
            |(logZ Z 1 l0 (M0 * c / Real.sqrt l0) L0 j - logZ Z 1 l0 (M0 * c / Real.sqrt l0) L0 (j + 1)) - G|
                ≤ C₁ * (2 : ℝ) ^ (-(θ * j)) ∧
            |(logZ Z 2 l0 (M0 * c / Real.sqrt l0) L0 j - logZ Z 2 l0 (M0 * c / Real.sqrt l0) L0 (j + 1))
                - 8 * G| ≤ C₁ * (2 : ℝ) ^ (-(θ * j))) ∧
          (∀ j : ℕ, ∃ B : ℝ, ∀ l0 ∈ Set.Icc (1 : ℝ) 4,
            |Delta Z l0 (M0 * c / Real.sqrt l0) L0 (j + 1) - Delta Z l0 (M0 * c / Real.sqrt l0) L0 j| ≤ B)) :
    TheoremUV Z := by
  obtain ⟨c0, hc0, h⟩ := h
  refine ⟨c0, hc0, fun c hc L0 M0 hL hM hLe hMe => ?_⟩
  obtain ⟨θ, C₁, hθ, j₀, hlate, hearly⟩ := h c hc L0 M0 hL hM hLe hMe
  choose B hB using hearly
  have hpos : ∀ j : ℕ, 0 < (2 : ℝ) ^ (-(θ * j)) := fun j => Real.rpow_pos_of_pos two_pos _
  refine ⟨9 * |C₁| + ∑ j ∈ range j₀, |B j| * (2 : ℝ) ^ (θ * j₀), θ, hθ, fun l0 hl0 j => ?_⟩
  have hsum : 0 ≤ ∑ i ∈ range j₀, |B i| * (2 : ℝ) ^ (θ * j₀) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg zero_le_two _)
  by_cases hj : j₀ ≤ j
  · obtain ⟨G, h1, h2⟩ := hlate l0 hl0 j hj
    have h3 := delta_diff_le h1 h2
    rw [← Delta_diff Z] at h3
    have h4 : 9 * C₁ * (2 : ℝ) ^ (-(θ * j)) ≤ (9 * |C₁| + ∑ i ∈ range j₀, |B i| * (2 : ℝ) ^ (θ * j₀)) * (2 : ℝ) ^ (-(θ * j)) := by
      apply mul_le_mul_of_nonneg_right _ (hpos j).le
      have := le_abs_self C₁
      linarith
    rw [abs_sub_comm]
    linarith
  · push Not at hj
    have h1 := hB j l0 hl0
    have h2 : |B j| * (2 : ℝ) ^ (θ * j₀) ≤ ∑ i ∈ range j₀, |B i| * (2 : ℝ) ^ (θ * j₀) :=
      Finset.single_le_sum (f := fun i => |B i| * (2 : ℝ) ^ (θ * j₀))
        (fun i _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg zero_le_two _)) (Finset.mem_range.2 hj)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (θ * j₀) * (2 : ℝ) ^ (-(θ * j)) := by
      rw [← Real.rpow_add two_pos]
      apply Real.one_le_rpow (by norm_num)
      have : (j : ℝ) ≤ j₀ := by exact_mod_cast hj.le
      nlinarith
    have h4 : |B j| ≤ |B j| * (2 : ℝ) ^ (θ * j₀) * (2 : ℝ) ^ (-(θ * j)) := by
      have := mul_le_mul_of_nonneg_left h3 (abs_nonneg (B j))
      linarith [this, mul_assoc |B j| ((2 : ℝ) ^ (θ * j₀)) ((2 : ℝ) ^ (-(θ * j)))]
    have h5 : |B j| * (2 : ℝ) ^ (θ * j₀) * (2 : ℝ) ^ (-(θ * j)) ≤
        (9 * |C₁| + ∑ i ∈ range j₀, |B i| * (2 : ℝ) ^ (θ * j₀)) * (2 : ℝ) ^ (-(θ * j)) := by
      apply mul_le_mul_of_nonneg_right _ (hpos j).le
      linarith [abs_nonneg C₁]
    exact (h1.trans (le_abs_self _)).trans (h4.trans h5)

/-- The hypotheses of `assembly` are satisfiable (they have content): the constant function `Z = 1`
has `log Z = 0`, so `G = 0`, `B = 0`. -/
theorem assembly_nonvacuous : TheoremUV (fun _ _ _ => (1 : ℝ)) :=
  assembly _ ⟨1, one_pos, fun _ _ _ _ _ _ _ _ => ⟨1, 0, one_pos, 0,
    fun _ _ _ _ => ⟨0, by simp [logZ], by simp [logZ]⟩,
    fun _ => ⟨0, fun _ _ => by simp [Delta]⟩⟩⟩

end UVLean

#print axioms UVLean.assembly
#print axioms UVLean.delta_diff_le
#print axioms UVLean.assembly_nonvacuous
