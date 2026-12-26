/- Slice independence, part 4: building `SliceData` from a norm embedding `φ : G →* R` with
   `D.f g = 2 - 2 ρ(φ g)`, and the `moment` bound from `∫ p_t f ≤ t`. -/
import LongTable.SlicePlaq

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem mul_sub_le {R : Type*} [NormedRing R] {x x' y y' : R} (hx' : ‖x'‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x * y - x' * y'‖ ≤ ‖x - x'‖ + ‖y - y'‖ := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖(x - x') * y‖ ≤ ‖x - x'‖ * ‖y‖ := norm_mul_le _ _
      _ ≤ ‖x - x'‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ = _ := mul_one _
  · calc ‖x' * (y - y')‖ ≤ ‖x'‖ * ‖y - y'‖ := norm_mul_le _ _
      _ ≤ 1 * ‖y - y'‖ := mul_le_mul_of_nonneg_right hx' (norm_nonneg _)
      _ = _ := one_mul _

/-- `‖φ a - φ a'‖ ≤ ‖φ(a⁻¹ a') - 1‖`. -/
theorem sub_le_dd {R : Type*} [NormedRing R] (φ : G →* R) (hn : ∀ g, ‖φ g‖ = 1) (a a' : G) :
    ‖φ a - φ a'‖ ≤ ‖φ (a⁻¹ * a') - 1‖ := by
  have e : φ a - φ a' = φ a * (1 - φ (a⁻¹ * a')) := by
    have h : φ a * φ (a⁻¹ * a') = φ a' := by rw [← map_mul, mul_inv_cancel_left]
    rw [mul_sub, mul_one, h]
  rw [e]
  calc ‖φ a * (1 - φ (a⁻¹ * a'))‖ ≤ ‖φ a‖ * ‖1 - φ (a⁻¹ * a')‖ := norm_mul_le _ _
    _ = ‖φ (a⁻¹ * a') - 1‖ := by rw [hn, one_mul, norm_sub_rev]

theorem inv_sub_le_dd {R : Type*} [NormedRing R] (φ : G →* R) (hn : ∀ g, ‖φ g‖ = 1) (c c' : G) :
    ‖φ c⁻¹ - φ c'⁻¹‖ ≤ ‖φ (c⁻¹ * c') - 1‖ := by
  have e : φ c⁻¹ - φ c'⁻¹ = φ c⁻¹ * (φ c' - φ c) * φ c'⁻¹ := by
    have h1 : φ c' * φ c'⁻¹ = 1 := by rw [← map_mul]; simp
    have h2 : φ c⁻¹ * φ c = 1 := by rw [← map_mul]; simp
    rw [mul_sub, sub_mul, mul_assoc, h1, h2]; simp
  have h1 : ‖φ c' - φ c‖ ≤ ‖φ (c⁻¹ * c') - 1‖ := by
    have := sub_le_dd φ hn c c'
    rwa [norm_sub_rev] at this
  rw [e]
  calc ‖φ c⁻¹ * (φ c' - φ c) * φ c'⁻¹‖ ≤ ‖φ c⁻¹ * (φ c' - φ c)‖ * ‖φ c'⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖φ c⁻¹‖ * ‖φ c' - φ c‖) * ‖φ c'⁻¹‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖φ c' - φ c‖ := by rw [hn, hn]; ring
    _ ≤ _ := h1

theorem prod4_le {R : Type*} [NormedRing R] (φ : G →* R) (hn : ∀ g, ‖φ g‖ = 1) (a b c e a' b' c' e' : G) :
    ‖φ (a * b * c⁻¹ * e⁻¹) - φ (a' * b' * c'⁻¹ * e'⁻¹)‖ ≤
      ‖φ (a⁻¹ * a') - 1‖ + ‖φ (b⁻¹ * b') - 1‖ + ‖φ (c⁻¹ * c') - 1‖ + ‖φ (e⁻¹ * e') - 1‖ := by
  have L : ∀ a b c e : G, φ (a * b * c⁻¹ * e⁻¹) = φ a * φ b * φ c⁻¹ * φ e⁻¹ := by
    intro a b c e; simp only [map_mul]
  rw [L, L]
  have n1 : ∀ g, ‖φ g‖ ≤ 1 := fun g => (hn g).le
  have n2 : ‖φ a' * φ b'‖ ≤ 1 := (norm_mul_le _ _).trans (by rw [hn, hn]; norm_num)
  have n3 : ‖φ a' * φ b' * φ c'⁻¹‖ ≤ 1 := (norm_mul_le _ _).trans (by rw [hn]; simpa using n2)
  have s1 := mul_sub_le (x := φ a * φ b * φ c⁻¹) (y := φ e⁻¹) (x' := φ a' * φ b' * φ c'⁻¹)
    (y' := φ e'⁻¹) n3 (n1 _)
  have n4 : ‖φ a * φ b‖ ≤ 1 := (norm_mul_le _ _).trans (by rw [hn, hn]; norm_num)
  have s2 := mul_sub_le (x := φ a * φ b) (y := φ c⁻¹) (x' := φ a' * φ b') (y' := φ c'⁻¹) n2 (n1 _)
  have s3 := mul_sub_le (x := φ a) (y := φ b) (x' := φ a') (y' := φ b') (n1 _) (n1 _)
  have t1 := sub_le_dd φ hn a a'
  have t2 := sub_le_dd φ hn b b'
  have t3 := inv_sub_le_dd φ hn c c'
  have t4 := inv_sub_le_dd φ hn e e'
  linarith

/-- Construction of `SliceData` once `∫ p_t f ≤ t`, for a group with a norm embedding. -/
theorem moment_of_sq (D : Gauge G) (hK : KernelFacts D) (dd : G → ℝ) (hc : Continuous dd)
    (h0 : ∀ g, 0 ≤ dd g) (hsq : ∀ t : ℝ, 0 < t → ∫ g, D.p t g * dd g ^ 2 ∂(haarP G) ≤ t)
    (t : ℝ) (ht : 0 < t) : ∫ g, D.p t g * dd g ∂(haarP G) ≤ Real.sqrt t := by
  have hp : Continuous (D.p t) := by
    have h := hK.cont.comp_continuous (f := fun g : G => (t, g)) (by fun_prop)
      (fun g => Set.mk_mem_prod ht (mem_univ g))
    exact h
  have hint : ∀ f : G → ℝ, Continuous f → Integrable f (haarP G) := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt t := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 ht
  have hss : s * s = t := by rw [hs]; exact Real.mul_self_sqrt ht.le
  have pt : ∀ g, D.p t g * dd g ≤ (1 / (2 * s)) * (D.p t g * dd g ^ 2) + (s / 2) * D.p t g := by
    intro g
    have hp0 := (hK.pos t ht g).le
    have : dd g ≤ (1 / (2 * s)) * dd g ^ 2 + s / 2 := by
      rw [← sub_nonneg]
      have : (1 / (2 * s)) * dd g ^ 2 + s / 2 - dd g = (dd g - s) ^ 2 / (2 * s) := by
        field_simp; ring
      rw [this]; positivity
    calc D.p t g * dd g ≤ D.p t g * ((1 / (2 * s)) * dd g ^ 2 + s / 2) :=
          mul_le_mul_of_nonneg_left this hp0
      _ = _ := by ring
  have i1 := hint _ (hp.mul hc)
  have i2 := hint _ (hp.mul (hc.pow 2))
  have i3 := hint _ hp
  set A : ℝ := ∫ g, D.p t g * dd g ^ 2 ∂(haarP G) with hA
  have j2 : Integrable (fun g => (1 / (2 * s)) * (D.p t g * dd g ^ 2)) (haarP G) := i2.const_mul _
  have j3 : Integrable (fun g => (s / 2) * D.p t g) (haarP G) := i3.const_mul _
  have k1 : ∫ g, D.p t g * dd g ∂(haarP G) ≤
      ∫ g, ((1 / (2 * s)) * (D.p t g * dd g ^ 2) + (s / 2) * D.p t g) ∂(haarP G) :=
    integral_mono i1 (j2.add j3) pt
  have k2 : ∫ g, ((1 / (2 * s)) * (D.p t g * dd g ^ 2) + (s / 2) * D.p t g) ∂(haarP G) =
      (1 / (2 * s)) * A + (s / 2) * ∫ g, D.p t g ∂(haarP G) := by
    rw [integral_add j2 j3, integral_const_mul, integral_const_mul]
  have k3 := hK.mass t ht
  have k4 : A ≤ t := hsq t ht
  have h1 : 0 ≤ 1 / (2 * s) := by positivity
  have k5 := mul_le_mul_of_nonneg_left k4 h1
  have k6 : (1 / (2 * s)) * t + (s / 2) * 1 = s := by field_simp; linarith [hss]
  rw [k3] at k2
  linarith

/-- `SliceData` from a norm embedding. -/
noncomputable def sliceOfEmbed {R : Type*} [NormedRing R] (D : Gauge G) (hK : KernelFacts D)
    (φ : G →* R) (hφ : Continuous φ) (hn : ∀ g, ‖φ g‖ = 1) (ρ : R → ℝ)
    (hρ : ∀ x y, |ρ x - ρ y| ≤ ‖x - y‖) (hf : ∀ g, D.f g = 2 - 2 * ρ (φ g))
    (hρ1 : ρ 1 = 1) (hρn : ∀ x : R, ‖x - 1‖ ^ 2 = ‖x‖ ^ 2 - 2 * ρ x + 1)
    (hsq : ∀ t : ℝ, 0 < t → ∫ g, D.p t g * D.f g ∂(haarP G) ≤ t) : SliceData D where
  dd := fun g => ‖φ g - 1‖
  cont := (hφ.sub continuous_const).norm
  nonneg := fun g => norm_nonneg _
  lip := by
    intro a b c e a' b' c' e'
    have h1 := prod4_le φ hn a b c e a' b' c' e'
    have h2 := hρ (φ (a * b * c⁻¹ * e⁻¹)) (φ (a' * b' * c'⁻¹ * e'⁻¹))
    rw [hf, hf]
    have : |(2 - 2 * ρ (φ (a * b * c⁻¹ * e⁻¹))) - (2 - 2 * ρ (φ (a' * b' * c'⁻¹ * e'⁻¹)))| =
        2 * |ρ (φ (a * b * c⁻¹ * e⁻¹)) - ρ (φ (a' * b' * c'⁻¹ * e'⁻¹))| := by
      have e2 : (2 - 2 * ρ (φ (a * b * c⁻¹ * e⁻¹))) - (2 - 2 * ρ (φ (a' * b' * c'⁻¹ * e'⁻¹))) =
          -(2 * (ρ (φ (a * b * c⁻¹ * e⁻¹)) - ρ (φ (a' * b' * c'⁻¹ * e'⁻¹)))) := by ring
      rw [e2, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [this]
    linarith
  moment := by
    intro t ht
    refine moment_of_sq D hK _ (hφ.sub continuous_const).norm (fun g => norm_nonneg _) ?_ t ht
    intro t ht
    have e : ∀ g, ‖φ g - 1‖ ^ 2 = D.f g := by
      intro g; rw [hρn, hn, hf]; ring
    show ∫ g, D.p t g * ‖φ g - 1‖ ^ 2 ∂(haarP G) ≤ t
    simp_rw [e]
    exact hsq t ht

end
end UVLean
