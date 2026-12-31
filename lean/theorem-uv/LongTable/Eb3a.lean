/- Job Eb3, calculus part: estimates for `C²` functions that vanish on the coordinate axes.
   No `sorry`. -/
import Mathlib

open Set Metric

namespace UVLean.Eb

set_option linter.unusedSectionVars false

variable {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- the derivative of a `C²` function is Lipschitz on a closed ball inside the domain -/
theorem fderiv_lip {F : V × W → X} {O : Set (V × W)} (hO : IsOpen O) (hF : ContDiffOn ℝ 2 F O)
    {R : ℝ} (hR : closedBall (0 : V × W) R ⊆ O) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ closedBall (0 : V × W) R, ∀ b ∈ closedBall (0 : V × W) R,
      ‖fderiv ℝ F a - fderiv ℝ F b‖ ≤ M * ‖a - b‖ := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ F) O := hF.fderiv_of_isOpen hO (by norm_num)
  have hK : IsCompact (closedBall (0 : V × W) R) := isCompact_closedBall _ _
  obtain ⟨K, hL⟩ := (h1.mono hR).exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hK
  exact ⟨K, K.2, fun a ha b hb => hL.norm_sub_le ha hb⟩

theorem diffAt_of {F : V × W → X} {O : Set (V × W)} (hO : IsOpen O) (hF : ContDiffOn ℝ 2 F O)
    {a : V × W} (ha : a ∈ O) : HasFDerivAt F (fderiv ℝ F a) a :=
  ((hF.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds ha)).hasFDerivAt

theorem mem_cb {R : ℝ} (_hR : 0 ≤ R) {x : V} {y : W} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    (x, y) ∈ closedBall (0 : V × W) R := by
  rw [mem_closedBall_zero_iff, Prod.norm_def]; exact max_le hx hy

/-- partial derivative in the first variable -/
theorem fderiv_of_C2 {F : V × W → X} {O : Set (V × W)} (hO : IsOpen O) (hF : ContDiffOn ℝ 2 F O)
    {x : V} {y : W} (ha : (x, y) ∈ O) :
    HasFDerivAt (fun x => F (x, y)) ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ V W)) x :=
  (diffAt_of hO hF ha).comp x (hasFDerivAt_prodMk_left x y)

theorem d2 {F : V × W → X} {O : Set (V × W)} (hO : IsOpen O) (hF : ContDiffOn ℝ 2 F O)
    {x : V} {y : W} (ha : (x, y) ∈ O) :
    HasFDerivAt (fun y => F (x, y)) ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inr ℝ V W)) y :=
  (diffAt_of hO hF ha).comp y (hasFDerivAt_prodMk_right x y)

theorem norm_comp_inl_le (L : V × W →L[ℝ] X) :
    ‖L.comp (ContinuousLinearMap.inl ℝ V W)‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => ?_)
  refine (L.le_opNorm _).trans (le_of_eq ?_)
  simp [Prod.norm_def]

theorem norm_comp_inr_le (L : V × W →L[ℝ] X) :
    ‖L.comp (ContinuousLinearMap.inr ℝ V W)‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => ?_)
  refine (L.le_opNorm _).trans (le_of_eq ?_)
  simp [Prod.norm_def]

/-- **vanishing on both axes**: a mixed Lipschitz estimate -/
theorem mixed {F : V × W → X} {O : Set (V × W)} (hO : IsOpen O) (hF : ContDiffOn ℝ 2 F O)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : closedBall (0 : V × W) R ⊆ O)
    (h1 : ∀ x : V, ‖x‖ ≤ 2 * R → ‖x‖ ≤ R → F (x, 0) = 0)
    (h2 : ∀ y : W, ‖y‖ ≤ R → F (0, y) = 0) (hRpos : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x x' : V) (y y' : W), ‖x‖ < R → ‖x'‖ < R → ‖y‖ < R → ‖y'‖ < R →
      ‖F (x, y) - F (x', y')‖ ≤ M * (‖y‖ * ‖x - x'‖ + ‖x'‖ * ‖y - y'‖) := by
  obtain ⟨M, hM0, hM⟩ := fderiv_lip hO hF hR
  refine ⟨M, hM0, fun x x' y y' hx hx' hy hy' => ?_⟩
  have z0 : ‖(0 : W)‖ ≤ R := by simpa using hR0
  have z0' : ‖(0 : V)‖ ≤ R := by simpa using hR0
  -- change `x`
  have A : ‖F (x, y) - F (x', y)‖ ≤ (M * ‖y‖) * ‖x - x'‖ := by
    refine (convex_ball (0 : V) R).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := fun x => F (x, y))
      (f' := fun x => (fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ V W))
      (fun u hu => ?_) (fun u hu => ?_) (mem_ball_zero_iff.2 hx') (mem_ball_zero_iff.2 hx)
    · rw [mem_ball_zero_iff] at hu
      exact (fderiv_of_C2 hO hF (hR (mem_cb hR0 hu.le hy.le))).hasFDerivWithinAt
    · have hu' : ‖u‖ < R := mem_ball_zero_iff.1 hu
      have zero : (fderiv ℝ F (u, 0)).comp (ContinuousLinearMap.inl ℝ V W) = 0 := by
        have h := fderiv_of_C2 hO hF (hR (mem_cb hR0 hu'.le z0))
        have h0 : HasFDerivAt (fun x => F (x, (0 : W))) (0 : V →L[ℝ] X) u := by
          refine (hasFDerivAt_const (0 : X) u).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_ball.mem_nhds hu] with v hv
          rw [mem_ball_zero_iff] at hv
          exact h1 v (by linarith) hv.le
        exact h.unique h0
      have e : (fderiv ℝ F (u, y)).comp (ContinuousLinearMap.inl ℝ V W)
          = (fderiv ℝ F (u, y) - fderiv ℝ F (u, 0)).comp (ContinuousLinearMap.inl ℝ V W) := by
        rw [ContinuousLinearMap.sub_comp, zero, sub_zero]
      rw [e]
      refine (norm_comp_inl_le _).trans ?_
      refine (hM _ (mem_cb hR0 hu'.le hy.le) _ (mem_cb hR0 hu'.le z0)).trans (le_of_eq ?_)
      simp [Prod.norm_def]
  -- change `y`
  have B : ‖F (x', y) - F (x', y')‖ ≤ (M * ‖x'‖) * ‖y - y'‖ := by
    refine (convex_ball (0 : W) R).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := fun y => F (x', y))
      (f' := fun y => (fderiv ℝ F (x', y)).comp (ContinuousLinearMap.inr ℝ V W))
      (fun u hu => ?_) (fun u hu => ?_) (mem_ball_zero_iff.2 hy') (mem_ball_zero_iff.2 hy)
    · rw [mem_ball_zero_iff] at hu
      exact (d2 hO hF (hR (mem_cb hR0 hx'.le hu.le))).hasFDerivWithinAt
    · have hu' : ‖u‖ < R := mem_ball_zero_iff.1 hu
      have zero : (fderiv ℝ F (0, u)).comp (ContinuousLinearMap.inr ℝ V W) = 0 := by
        have h := d2 hO hF (hR (mem_cb hR0 z0' hu'.le))
        have h0 : HasFDerivAt (fun y => F ((0 : V), y)) (0 : W →L[ℝ] X) u := by
          refine (hasFDerivAt_const (0 : X) u).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_ball.mem_nhds hu] with v hv
          rw [mem_ball_zero_iff] at hv
          exact h2 v hv.le
        exact h.unique h0
      have e : (fderiv ℝ F (x', u)).comp (ContinuousLinearMap.inr ℝ V W)
          = (fderiv ℝ F (x', u) - fderiv ℝ F (0, u)).comp (ContinuousLinearMap.inr ℝ V W) := by
        rw [ContinuousLinearMap.sub_comp, zero, sub_zero]
      rw [e]
      refine (norm_comp_inr_le _).trans ?_
      refine (hM _ (mem_cb hR0 hx'.le hu'.le) _ (mem_cb hR0 z0' hu'.le)).trans (le_of_eq ?_)
      simp [Prod.norm_def]
  calc ‖F (x, y) - F (x', y')‖
      ≤ ‖F (x, y) - F (x', y)‖ + ‖F (x', y) - F (x', y')‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (M * ‖y‖) * ‖x - x'‖ + (M * ‖x'‖) * ‖y - y'‖ := add_le_add A B
    _ = M * (‖y‖ * ‖x - x'‖ + ‖x'‖ * ‖y - y'‖) := by ring

/-- **even part in `x`** of a function vanishing at `x = 0` -/
theorem even_part {F : V × W → X} {O : Set (V × W)} (hO : IsOpen O) (hF : ContDiffOn ℝ 2 F O)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : closedBall (0 : V × W) R ⊆ O)
    (h2 : ∀ y : W, ‖y‖ ≤ R → F (0, y) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : V) (y : W), ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖F (x, y) + F (-x, y)‖ ≤ M * ‖x‖ ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := fderiv_lip hO hF hR
  refine ⟨2 * M, by positivity, fun x y hx hy => ?_⟩
  set G : V → X := fun u => F (u, y) + F (-u, y) with hG
  have mem : ∀ u : V, u ∈ closedBall (0 : V) ‖x‖ → ‖u‖ ≤ R ∧ ‖-u‖ ≤ R := by
    intro u hu
    rw [mem_closedBall_zero_iff] at hu
    exact ⟨hu.trans hx, by rw [norm_neg]; exact hu.trans hx⟩
  have der : ∀ u ∈ closedBall (0 : V) ‖x‖, HasFDerivAt G
      ((fderiv ℝ F (u, y)).comp (ContinuousLinearMap.inl ℝ V W)
        - (fderiv ℝ F (-u, y)).comp (ContinuousLinearMap.inl ℝ V W)) u := by
    intro u hu
    have a := fderiv_of_C2 hO hF (hR (mem_cb hR0 (mem u hu).1 hy))
    have b := fderiv_of_C2 hO hF (hR (mem_cb hR0 (mem u hu).2 hy))
    have c := b.comp u (hasFDerivAt_id u).neg
    have := a.add c
    refine this.congr_fderiv ?_
    ext v
    simp [sub_eq_add_neg]
  have key : ‖G x - G 0‖ ≤ (2 * M * ‖x‖) * ‖x - 0‖ := by
    refine (convex_closedBall (0 : V) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (fun u hu => (der u hu).hasFDerivWithinAt) (fun u hu => ?_)
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
    rw [← ContinuousLinearMap.sub_comp]
    refine (norm_comp_inl_le _).trans ?_
    refine (hM _ (mem_cb hR0 (mem u hu).1 hy) _ (mem_cb hR0 (mem u hu).2 hy)).trans ?_
    have hu' : ‖u‖ ≤ ‖x‖ := mem_closedBall_zero_iff.1 hu
    have e : ‖((u, y) : V × W) - (-u, y)‖ = 2 * ‖u‖ := by
      have : ((u, y) : V × W) - (-u, y) = ((2 : ℝ) • u, 0) := by
        ext
        · simp [two_smul, sub_eq_add_neg]
        · simp
      rw [this, Prod.norm_def, norm_smul]
      simp
    rw [e]
    nlinarith
  have G0 : G 0 = 0 := by
    simp only [hG, neg_zero, h2 y hy, add_zero]
  rw [G0, sub_zero, sub_zero] at key
  refine le_trans key (le_of_eq ?_)
  ring

/-- **remainder of first order in `x`**: `F (0, z) = 0` and the `x`-derivative at the origin is `0` -/
theorem remainder {F : V × W → X} {O : Set (V × W)} (hO : IsOpen O) (hF : ContDiffOn ℝ 2 F O)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : closedBall (0 : V × W) R ⊆ O)
    (h2 : ∀ z : W, ‖z‖ ≤ R → F (0, z) = 0)
    (hD : (fderiv ℝ F 0).comp (ContinuousLinearMap.inl ℝ V W) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : V) (z : W), ‖x‖ ≤ R → ‖z‖ ≤ R →
      ‖F (x, z)‖ ≤ M * (‖x‖ + ‖z‖) * ‖x‖ := by
  obtain ⟨M, hM0, hM⟩ := fderiv_lip hO hF hR
  refine ⟨M, hM0, fun x z hx hz => ?_⟩
  have key : ‖F (x, z) - F (0, z)‖ ≤ (M * (‖x‖ + ‖z‖)) * ‖x - 0‖ := by
    refine (convex_closedBall (0 : V) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := fun u => F (u, z))
      (f' := fun u => (fderiv ℝ F (u, z)).comp (ContinuousLinearMap.inl ℝ V W))
      (fun u hu => ?_) (fun u hu => ?_)
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
    · have hu' : ‖u‖ ≤ R := (mem_closedBall_zero_iff.1 hu).trans hx
      exact (fderiv_of_C2 hO hF (hR (mem_cb hR0 hu' hz))).hasFDerivWithinAt
    · have hux : ‖u‖ ≤ ‖x‖ := mem_closedBall_zero_iff.1 hu
      have hu' : ‖u‖ ≤ R := hux.trans hx
      have e : (fderiv ℝ F (u, z)).comp (ContinuousLinearMap.inl ℝ V W)
          = (fderiv ℝ F (u, z) - fderiv ℝ F 0).comp (ContinuousLinearMap.inl ℝ V W) := by
        rw [ContinuousLinearMap.sub_comp, hD, sub_zero]
      rw [e]
      refine (norm_comp_inl_le _).trans ?_
      refine (hM _ (mem_cb hR0 hu' hz) 0 (mem_closedBall_self hR0)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hM0
      rw [sub_zero, Prod.norm_def]
      exact max_le (hux.trans (le_add_of_nonneg_right (norm_nonneg _)))
        (le_add_of_nonneg_left (norm_nonneg _))
  rwa [h2 z hz, sub_zero, sub_zero] at key

end UVLean.Eb
