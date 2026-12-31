/- Reply 33, job K3: the numerical lemmas for the final assembly. No `sorry`. -/
import LongTable.S13g4

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3
namespace K3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Lg : LieData G}
variable {Ex : Type} [Fintype Ex]

theorem exp_le_one_add_two {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) : Real.exp η ≤ 1 + 2 * η := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  · have := Real.exp_bound_div_one_sub_of_interval' h (by linarith)
    refine this.le.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- `K3C = 2 (K_d (1 + K_d) + 1 + 25 κ₀²)` -/
noncomputable def K3C (Lg : LieData G) (E : LieEst Lg) : ℝ :=
  2 * (Kd Lg E * (1 + Kd Lg E) + 1 + 25 * kap0 Lg ^ 2)

theorem etaK_nonneg (E : LieEst Lg) {A σ g Y : ℝ} (hA : 0 ≤ A) (hg : 0 < g) (hY : 0 ≤ Y) (n : ℕ) :
    0 ≤ etaK Lg E A σ g Y n := by
  have := Kd_nonneg E
  unfold etaK
  have h1 : 0 ≤ σ ^ 2 / g := by positivity
  positivity

theorem two_eta_le (E : LieEst Lg) {A σ g Y : ℝ} (hA : 0 ≤ A) (hg : 0 < g) (hY : 0 ≤ Y) (n : ℕ) :
    2 * etaK Lg E A σ g Y n ≤ K3C Lg E * (A * (σ ^ 2 / g) * (Y + σ ^ 2 / g) + n * σ ^ 2) := by
  have hK := Kd_nonneg E
  have hk := kap0_nonneg Lg
  set d : ℝ := σ ^ 2 / g with hd
  have hd0 : 0 ≤ d := by positivity
  have hn : (0 : ℝ) ≤ n * σ ^ 2 := by positivity
  have hAd : 0 ≤ A * d * (Y + d) := by positivity
  unfold etaK K3C
  rw [← hd]
  have e1 : 2 * (1 / 2 * A * (Kd Lg E * d) * (2 * Y + Kd Lg E * d) + n * (σ ^ 2 * (1 + 25 * kap0 Lg ^ 2))) =
      A * Kd Lg E * d * (2 * Y + Kd Lg E * d) + 2 * (1 + 25 * kap0 Lg ^ 2) * (n * σ ^ 2) := by ring
  rw [e1]
  have p1 : A * Kd Lg E * d * (2 * Y + Kd Lg E * d) ≤
      2 * (Kd Lg E * (1 + Kd Lg E)) * (A * d * (Y + d)) := by
    have : 0 ≤ A * Kd Lg E * d * d * (2 + Kd Lg E) + A * Kd Lg E * Kd Lg E * d * Y * 2 := by positivity
    nlinarith [this]
  have p2 : 0 ≤ (2 * (Kd Lg E * (1 + Kd Lg E)) ) * (A * d * (Y + d)) := by positivity
  have p3 : 0 ≤ 2 * (1 + 25 * kap0 Lg ^ 2) * (A * d * (Y + d)) := by positivity
  have p4 : 0 ≤ 2 * (Kd Lg E * (1 + Kd Lg E)) * (n * σ ^ 2) := by positivity
  nlinarith [p1, p2, p3, p4]

end K3
end Lat3
end UVLean
