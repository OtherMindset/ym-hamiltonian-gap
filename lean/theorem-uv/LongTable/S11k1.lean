/- Reply 24, job B2 (part 4): exponential weight, and the pointwise consequence of a weighted bound. No `sorry`. -/
import LongTable.S11j3

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

theorem cd_add_le (M : ℕ) (a b : ZMod M) : Cube.cd M (a + b) ≤ Cube.cd M a + Cube.cd M b := by
  unfold Cube.cd
  exact (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

theorem dst_tri {n : Tor} (z y z' : Site n) : Cube.dst z z' ≤ Cube.dst z y + Cube.dst y z' := by
  refine Cube.dst_le fun i => ?_
  have e : z i - z' i = (z i - y i) + (y i - z' i) := by ring
  rw [e]
  exact (cd_add_le _ _ _).trans (add_le_add (Cube.le_dst z y i) (Cube.le_dst y z' i))

/-- the weight `exp(-dst(z,z₀)/(N W))` is slowly varying -/
theorem expw_ok (N : ℕ) (hN : 0 < N) (W : ℝ) (hW : 0 < W) (z0 : Site n') :
    Cube.WeightOK N W (fun z : Site n' => Real.exp (-((Cube.dst z z0 : ℝ) / (N * W)))) := by
  refine ⟨fun z => Real.exp_pos _, fun z z' => ?_⟩
  rw [← Real.exp_add, Real.exp_le_exp]
  have hNW : 0 < (N : ℝ) * W := by positivity
  have h1 : Cube.dst z z0 ≤ Cube.dst z z' + Cube.dst z' z0 := dst_tri z z' z0
  have h3 : (Cube.dst z z0 : ℝ) ≤ Cube.dst z z' + Cube.dst z' z0 := by exact_mod_cast h1
  have : (Cube.dst z z0 : ℝ) / (N * W) ≤ (Cube.dst z z' : ℝ) / (N * W) + (Cube.dst z' z0 : ℝ) / (N * W) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right h3 hNW.le
  linarith

/-- pointwise consequence: weighted bound, `j` supported at distance `≥ ϱ N` from `z₀`
gives `‖x_l‖² ≤ K e^{2/W} e^{-2ϱ/W} Σ‖j‖²` for `l` within `N` of `z₀`. -/
theorem weighted_to_pointwise (N : ℕ) (hN : 0 < N) (W : ℝ) (hW : 0 < W) (z0 : Site n')
    (x j : Link n' → Lg.𝔤) (K : ℝ)
    (hB : ∑ l : Link n', (Real.exp (-((Cube.dst l.1 z0 : ℝ) / (N * W)))) ^ 2 * ‖x l‖ ^ 2 ≤
      K * ∑ l : Link n', (Real.exp (-((Cube.dst l.1 z0 : ℝ) / (N * W)))) ^ 2 * ‖j l‖ ^ 2)
    (ϱ : ℝ) (hj : ∀ l, j l ≠ 0 → ϱ * N ≤ Cube.dst l.1 z0) (hK : 0 ≤ K)
    (a : ℕ) (l0 : Link n') (hl0 : Cube.dst l0.1 z0 ≤ a * N) :
    ‖x l0‖ ^ 2 ≤ K * (Real.exp (2 * a / W) * Real.exp (-2 * ϱ / W)) * ∑ l : Link n', ‖j l‖ ^ 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNW : 0 < (N : ℝ) * W := by positivity
  -- lower bound for the weight at l0
  have hw0 : Real.exp (-(a / W)) ≤ Real.exp (-((Cube.dst l0.1 z0 : ℝ) / (N * W))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have : (Cube.dst l0.1 z0 : ℝ) ≤ a * N := by exact_mod_cast hl0
    calc (Cube.dst l0.1 z0 : ℝ) / (N * W) ≤ a * N / (N * W) := div_le_div_of_nonneg_right this hNW.le
      _ = a / W := by field_simp
  -- upper bound on the right-hand side
  have hR : ∑ l : Link n', (Real.exp (-((Cube.dst l.1 z0 : ℝ) / (N * W)))) ^ 2 * ‖j l‖ ^ 2 ≤
      Real.exp (-2 * ϱ / W) * ∑ l : Link n', ‖j l‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases h : j l = 0
    · simp [h]
    · have := hj l h
      have h1 : (Real.exp (-((Cube.dst l.1 z0 : ℝ) / (N * W)))) ^ 2 ≤ Real.exp (-2 * ϱ / W) := by
        rw [← Real.exp_nat_mul]
        rw [Real.exp_le_exp]
        have : ϱ * N / (N * W) ≤ (Cube.dst l.1 z0 : ℝ) / (N * W) := div_le_div_of_nonneg_right this hNW.le
        have e : ϱ * N / (N * W) = ϱ / W := by field_simp
        rw [e] at this
        push_cast
        have : -(2:ℝ) * ((Cube.dst l.1 z0 : ℝ) / (N * W)) ≤ -2 * (ϱ / W) := by linarith
        calc (2:ℝ) * -((Cube.dst l.1 z0 : ℝ) / (N * W)) = -2 * ((Cube.dst l.1 z0 : ℝ) / (N * W)) := by ring
          _ ≤ -2 * (ϱ / W) := this
          _ = -2 * ϱ / W := by ring
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hl : (Real.exp (-((Cube.dst l0.1 z0 : ℝ) / (N * W)))) ^ 2 * ‖x l0‖ ^ 2 ≤
      ∑ l : Link n', (Real.exp (-((Cube.dst l.1 z0 : ℝ) / (N * W)))) ^ 2 * ‖x l‖ ^ 2 :=
    Finset.single_le_sum (f := fun l : Link n' => (Real.exp (-((Cube.dst l.1 z0 : ℝ) / (N * W)))) ^ 2 * ‖x l‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ l0)
  have hw2 : (Real.exp (-(a / W))) ^ 2 ≤ (Real.exp (-((Cube.dst l0.1 z0 : ℝ) / (N * W)))) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hw0 2
  have hpos : (Real.exp (-(a / W))) ^ 2 * Real.exp (2 * a / W) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; simp
  have h1 : (Real.exp (-(a / W))) ^ 2 * ‖x l0‖ ^ 2 ≤ K * (Real.exp (-2 * ϱ / W) * ∑ l : Link n', ‖j l‖ ^ 2) :=
    calc (Real.exp (-(a / W))) ^ 2 * ‖x l0‖ ^ 2 ≤ _ := mul_le_mul_of_nonneg_right hw2 (by positivity)
      _ ≤ _ := hl
      _ ≤ _ := hB
      _ ≤ _ := mul_le_mul_of_nonneg_left hR hK
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * a / W)).le
  have : Real.exp (2 * a / W) * ((Real.exp (-(a / W))) ^ 2 * ‖x l0‖ ^ 2) = ‖x l0‖ ^ 2 := by
    rw [← mul_assoc, mul_comm (Real.exp (2 * a / W)), hpos]; ring
  rw [this] at h2
  calc ‖x l0‖ ^ 2 ≤ Real.exp (2 * a / W) * (K * (Real.exp (-2 * ϱ / W) * ∑ l : Link n', ‖j l‖ ^ 2)) := h2
    _ = _ := by ring

end Blk
end Lat3
end UVLean
