/- Job Eb5: every statement of `Eb5Stmts`, for `U(1)` and `SU(2)`. -/
import LongTable.Eb5k

open Finset Filter Topology UVLean.Lat3 UVLean.Curl2 UVLean.Rp
open scoped RealInnerProductSpace

namespace UVLean.Eb

/-! ### `U(1)` -/

theorem u1_Ad_near (g : Circle) (v : lieU1.𝔤) :
    ‖lieU1.Ad g v - v‖ ≤ 2 * lieU1.dist1 g * ‖v‖ := by
  have e : lieU1.Ad g v = v := rfl
  rw [e, sub_self, norm_zero]
  have := lieU1.dist1_nonneg g
  positivity

theorem u1_Log_inv_norm (g : Circle) : ‖lieU1.Log g⁻¹‖ = ‖lieU1.Log g‖ := by
  show ‖Complex.arg ((g⁻¹ : Circle) : ℂ)‖ = ‖Complex.arg (g : ℂ)‖
  rw [Circle.coe_inv, Complex.arg_inv]
  split
  · rename_i h; rw [h]
  · exact norm_neg _

theorem u1_Log_inv_small (g : Circle) (h : ‖lieU1.Log g‖ ≤ 1 / 100) :
    lieU1.Log g⁻¹ = -lieU1.Log g := by
  change ‖Complex.arg (g : ℂ)‖ ≤ 1 / 100 at h
  show Complex.arg ((g⁻¹ : Circle) : ℂ) = -Complex.arg (g : ℂ)
  rw [Circle.coe_inv, Complex.arg_inv, ite_eq_right]
  intro e
  rw [e, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
  have := Real.pi_gt_three
  linarith

theorem u1_3b : ∃ C : ℝ, 0 ≤ C ∧ ∀ α y : lieU1.𝔤, ‖α‖ ≤ 1 / 100 → ‖y‖ ≤ 1 / 100 →
    ‖Dg lieU1 α y‖ ≤ C * ‖α‖ * ‖y‖ := by
  refine ⟨0, le_rfl, fun α y hα hy => ?_⟩
  rw [(three_abc_U1 α y hα hy).1, norm_zero, zero_mul, zero_mul]

theorem u1_3a : ∃ C : ℝ, 0 ≤ C ∧ ∀ α y : lieU1.𝔤, ‖α‖ ≤ 1 / 100 → ‖y‖ ≤ 1 / 100 →
    ‖Dg lieU1 α y + Dg lieU1 (-α) y‖ ≤ C * ‖α‖ ^ 2 := by
  refine ⟨0, le_rfl, fun α y hα hy => ?_⟩
  rw [(three_abc_U1 α y hα hy).1, (three_abc_U1 (-α) y (by rwa [norm_neg]) hy).1, add_zero,
    norm_zero, zero_mul]

theorem u1_3d : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℕ) [NeZero a] [NeZero b]
    (U : LinkS a b → Circle) (y : EE a b lieU1.𝔤) (z : Curl2.P a b),
    lieU1.dist1 (holS U z) < 1 / 4 → ‖lieU1.Log (holS U z)‖ ≤ 1 / 100 →
    ‖y (z, 0)‖ ≤ 1 / 100 → ‖y (z + e0, 1)‖ ≤ 1 / 100 → ‖y (z + e1, 0)‖ ≤ 1 / 100 →
    ‖y (z, 1)‖ ≤ 1 / 100 →
    ‖lieU1.Log (holS (fun l => U l * lieU1.expo (y l)) z) - lieU1.Log (holS U z)
        - curlU lieU1 U y z‖
      ≤ C * (‖lieU1.Log (holS U z)‖
              * (‖y (z, 0)‖ + ‖y (z + e0, 1)‖ + ‖y (z + e1, 0)‖ + ‖y (z, 1)‖)
          + (‖y (z, 0)‖ + ‖y (z + e0, 1)‖ + ‖y (z + e1, 0)‖ + ‖y (z, 1)‖) ^ 2) := by
  refine ⟨0, le_rfl, fun a b _ _ U y z _ h2 h3 h4 h5 h6 => ?_⟩
  rw [three_d_curlU_U1 U y z h2 h3 h4 h5 h6, add_sub_cancel_left, sub_self, norm_zero, zero_mul]

/-! ### `SU(2)` -/

theorem su2_Ad_near (g : S3) (v : lieSU2.𝔤) :
    ‖lieSU2.Ad g v - v‖ ≤ 2 * lieSU2.dist1 g * ‖v‖ := by
  change LieSU2.P at v
  show ‖UVLean.SU2k.cj g (v : Quaternion ℝ) - (v : Quaternion ℝ)‖
    ≤ 2 * ‖S3.val g - 1‖ * ‖(v : Quaternion ℝ)‖
  set q : Quaternion ℝ := S3.val g with hq
  set w : Quaternion ℝ := (v : Quaternion ℝ) with hw
  have h1 : star q * q = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq, S3.norm_val]; simp
  have h2 : q * star q = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq, S3.norm_val]; simp
  have e : UVLean.SU2k.cj g w - w = ((q - 1) * w - w * (q - 1)) * star q := by
    unfold UVLean.SU2k.cj
    rw [← hq]
    have : w = w * q * star q := by rw [mul_assoc, h2, mul_one]
    conv_lhs => arg 2; rw [this]
    noncomm_ring
  rw [e, norm_mul, norm_star, hq, S3.norm_val, mul_one, ← hq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact le_of_eq (by ring)

theorem su2_Log_inv_norm (g : S3) : ‖lieSU2.Log g⁻¹‖ = ‖lieSU2.Log g‖ := by
  show ‖LieSU2.logq g⁻¹‖ = ‖LieSU2.logq g‖
  rw [LieSU2.logq_inv, norm_neg]

theorem su2_Log_inv_small (g : S3) (_ : ‖lieSU2.Log g‖ ≤ 1 / 100) :
    lieSU2.Log g⁻¹ = -lieSU2.Log g := by
  change (_ : LieSU2.P) = _
  exact Subtype.ext (LieSU2.logq_inv g)

theorem su2_3b : ∃ C : ℝ, 0 ≤ C ∧ ∀ α y : lieSU2.𝔤, ‖α‖ ≤ 1 / 100 → ‖y‖ ≤ 1 / 100 →
    ‖Dg lieSU2 α y‖ ≤ C * ‖α‖ * ‖y‖ := by
  obtain ⟨C, hC, h⟩ := three_ab_SU2
  exact ⟨C, hC, fun α y hα hy => (h α y hα hy).1⟩

theorem su2_3a : ∃ C : ℝ, 0 ≤ C ∧ ∀ α y : lieSU2.𝔤, ‖α‖ ≤ 1 / 100 → ‖y‖ ≤ 1 / 100 →
    ‖Dg lieSU2 α y + Dg lieSU2 (-α) y‖ ≤ C * ‖α‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := three_ab_SU2
  exact ⟨C, hC, fun α y hα hy => (h α y hα hy).2⟩

/-! ### the statements -/

theorem eb5_U1 : S50a U1 lieU1 ∧ S50b U1 lieU1 ∧ S50c U1 ∧ S5a U1 lieU1 ∧ S5b U1 lieU1 ∧
    S5c U1 lieU1 ∧ S5d U1 lieU1 ∧ S5e U1 lieU1 ∧ S61 U1 lieU1 := by
  obtain ⟨hK, hH, hG⟩ := hyps_U1
  have hρ1 : 1 ≤ lieU1.ρ := le_refl (1 : ℝ)
  have hρ2 : lieU1.ρ ≤ 2 := show (1 : ℝ) ≤ 2 by norm_num
  have chart : ∃ C : ℝ, Chart lieU1 C := ⟨0, chart_U1⟩
  have a : S5a U1 lieU1 := s5a hK hH hG u1_norm_Log_le
  have b : S5b U1 lieU1 := s5b hK hH hG u1_norm_Log_le u1_chord_le_dist u1_Log_inv_small
    u1_Log_inv_norm u1_3b chart
  have c : S5c U1 lieU1 := s5c hK hH u1_dist_eq_norm_Log u1_dist_expo_le u1_3b u1_3a chart
  have d : S5d U1 lieU1 := s5d hρ2 f_quart_U1 hρ1 u1_3d chart u1_Ad_near
  have e : S5e U1 lieU1 := s5e hK hH hG U1_plaq.nonneg U1_plaq.cont f_quart_U1 hρ1 hρ2
    u1_norm_Log_le u1_dist_expo_le chart
  exact ⟨s50a hK, s50b, s50c hK, a, b, c, d, e, s61 hK U1_plaq.cont a b c d e⟩

theorem eb5_SU2 : S50a SU2 lieSU2 ∧ S50b SU2 lieSU2 ∧ S50c SU2 ∧ S5a SU2 lieSU2 ∧
    S5b SU2 lieSU2 ∧ S5c SU2 lieSU2 ∧ S5d SU2 lieSU2 ∧ S5e SU2 lieSU2 ∧ S61 SU2 lieSU2 := by
  obtain ⟨hK, hH, hG⟩ := hyps_SU2
  have hρ1 : 1 ≤ lieSU2.ρ := show (1 : ℝ) ≤ 2 by norm_num
  have hρ2 : lieSU2.ρ ≤ 2 := le_refl (2 : ℝ)
  have a : S5a SU2 lieSU2 := s5a hK hH hG su2_norm_Log_le
  have b : S5b SU2 lieSU2 := s5b hK hH hG su2_norm_Log_le su2_chord_le_dist su2_Log_inv_small
    su2_Log_inv_norm su2_3b chart_SU2
  have c : S5c SU2 lieSU2 := s5c hK hH su2_dist_eq_norm_Log su2_dist_expo_le su2_3b su2_3a
    chart_SU2
  have d : S5d SU2 lieSU2 := s5d hρ2 f_quart_SU2 hρ1 three_d_curlU_SU2 chart_SU2 su2_Ad_near
  have e : S5e SU2 lieSU2 := s5e hK hH hG SU2_plaq.nonneg SU2_plaq.cont f_quart_SU2 hρ1 hρ2
    su2_norm_Log_le su2_dist_expo_le chart_SU2
  exact ⟨s50a hK, s50b, s50c hK, a, b, c, d, e, s61 hK SU2_plaq.cont a b c d e⟩

/-- **everything Eb5 claims** -/
theorem eb5_all : Eb5_all := ⟨eb5_U1, eb5_SU2⟩

end UVLean.Eb

namespace UVLean.Eb
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

set_option linter.unusedSectionVars false

open Step

/-- **the numerical hypotheses hold together**: whatever `c1`, `a0`, `Λ0` the statements return,
the flat fields and the constant bridges satisfy every hypothesis at once -/
theorem eb5_sat (Lg : LieData G) (K : ℕ) (c1 a0 Λ0 : ℝ) (hc1 : 0 < c1) (ha0 : 0 < a0)
    (hΛ0 : 1 ≤ Λ0) :
    ∃ (p0 : ℝ → ℝ) (c a Λ : ℝ) (s : Step G 2) (u : Fin s.j → (Link 2 → G)),
      P0 p0 ∧ 0 < c ∧ c ≤ c1 ∧ 0 < a ∧ a < a0 ∧ s.c = c ∧ s.At K a ∧ 1 ≤ s.j ∧ 0 < s.τ ∧
      s.τ ≤ 1 / 4 ∧ s.κ Lg ≤ 1 / 16 ∧
      (∀ p, s.SF Lg (s.m + 2) (p0 a * Real.sqrt s.τ) p) ∧
      Λ0 ≤ Λ ∧ 1 ≤ Λ ∧ Λ * Real.sqrt s.τ ≤ 1 / 100 ∧
      ∀ e, s.Good Lg Λ (p0 a * Real.sqrt s.τ) e u := by
  have hρ := Lg.ρ_pos
  set c : ℝ := min c1 (Lg.ρ / 4) with hcd
  have hc : 0 < c := lt_min hc1 (by positivity)
  set b : ℝ := 1 / (100 * Λ0) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 / 100 := by
    rw [hb]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  set a : ℝ := min (a0 / 2) (b ^ 2) with had
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hab : a ≤ b ^ 2 := min_le_right _ _
  have ha4 : a ≤ 1 / 4 := hab.trans (by nlinarith only [hb0, hb1])
  have haa : a < a0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set s : Step G 2 := ⟨fun _ => 1, fun _ => 1, c, a, jOf K a, mOf a⟩ with hs
  have hsa : Real.sqrt a ≤ b := by
    rw [Real.sqrt_le_left hb0.le]; exact hab
  have hj : 1 ≤ s.j := by
    show 1 ≤ Sfun (2 * K + 14) a - 1
    have h := Sfun_ge (2 * K + 14) ha
    have h2 : (2 : ℝ) ≤ (2 / a) ^ (2 * K + 14) := by
      have : (2 : ℝ) ≤ 2 / a := by rw [le_div_iff₀ ha]; linarith
      exact this.trans (le_self_pow₀ (by linarith) (by omega))
    have : 2 ≤ Sfun (2 * K + 14) a := by exact_mod_cast h2.trans h
    omega
  have h1 : uext (fun _ : Fin s.j => (fun _ : Link 2 => (1 : G))) = fun _ => 1 := by
    funext i
    cases i with
    | zero => rfl
    | succ k => simp only [uext]; split <;> rfl
  have d1 : Lg.dist1 (1 : G) < 1 / 4 := by rw [Lg.dist1_one]; norm_num
  have hΛ0' : (0 : ℝ) ≤ Λ0 := by linarith
  refine ⟨fun _ => 1, c, a, Λ0, s, fun _ _ => 1, ⟨⟨0, ?_⟩, ?_⟩, hc, min_le_left _ _, ha, haa,
    rfl, ⟨Or.inl rfl, rfl, rfl⟩, hj, ha, ha4, ?_, fun p => ?_, le_rfl, hΛ0, ?_, fun e => ?_⟩
  · exact Eventually.of_forall fun _ => by simp
  · exact Eventually.of_forall fun _ => le_rfl
  · show c ^ 2 / Lg.ρ ^ 2 ≤ 1 / 16
    rw [div_le_iff₀ (by positivity)]
    have h := pow_le_pow_left₀ hc.le (show c ≤ Lg.ρ / 4 from min_le_right _ _) 2
    refine h.trans (le_of_eq (by ring))
  · intro e _ l _
    have hθ : s.θ Lg l = 0 := by
      show Lg.Log ((1 : G)⁻¹ * 1) = 0
      rw [inv_one, one_mul, Lg.Log_one]
    have hM : (0 : ℝ) ≤ 1 * Real.sqrt s.τ := by positivity
    have hu : Lg.dist1 ((s.U l)⁻¹ * s.U' l) < 1 / 4 := by
      show Lg.dist1 ((1 : G)⁻¹ * 1) < 1 / 4
      rw [inv_one, one_mul]; exact d1
    refine ⟨hu, by rw [hθ, norm_zero]; exact hM, fun q _ => ?_⟩
    have hq : holS s.U q = 1 := by
      show holS (fun _ : Link 2 => (1 : G)) q = 1
      simp [holS]
    have hF : s.F Lg q = 0 := by
      show Lg.Log (holS s.U q) = 0
      rw [hq, Lg.Log_one]
    exact ⟨by rw [hq]; exact d1, by rw [hF, norm_zero]; exact hM⟩
  · show Λ0 * Real.sqrt a ≤ 1 / 100
    refine (mul_le_mul_of_nonneg_left hsa hΛ0').trans (le_of_eq ?_)
    rw [hb]; field_simp
  · have hy : ∀ i, yF Lg (fun _ : Fin s.j => (fun _ : Link 2 => (1 : G))) i = 0 := by
      intro i
      ext l
      show Lg.Log (uext (fun _ : Fin s.j => (fun _ : Link 2 => (1 : G))) i l) = 0
      rw [h1]; exact Lg.Log_one
    have hα : ∀ i l, s.α Lg (fun _ => fun _ => 1) i l = 0 := by
      intro i l
      unfold Step.α
      rw [h1]
      show Lg.Log ((1 : G) * 1⁻¹) = 0
      rw [inv_one, one_mul, Lg.Log_one]
    have hD : Step.Dodd Lg 0 0 = 0 := by
      unfold Step.Dodd
      rw [neg_zero, sub_self, smul_zero]
    have hM : (0 : ℝ) ≤ Λ0 ^ 3 * (1 * Real.sqrt s.τ) := by positivity
    refine ⟨fun i _ => ⟨?_, ?_⟩, fun i _ => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [h1]
      show Lg.dist1 ((1 : G) * 1⁻¹) < 1 / 4
      rw [inv_one, one_mul]; exact d1
    · rw [hα, norm_zero]; positivity
    · rw [h1]; exact d1
    · rw [hy, PiLp.zero_apply, norm_zero]; positivity
    · have : s.Mf Lg Λ0 (fun _ => fun _ => 1) e = 0 := by
        unfold Step.Mf
        rw [sum_eq_zero, mul_zero]
        intro i _
        rw [hα, hy, PiLp.zero_apply, hD, inner_zero_left, ite_self]
      rw [this, abs_zero]; exact hM
    · have : s.Mb Lg Λ0 (fun _ => fun _ => 1) e = 0 := by
        unfold Step.Mb
        rw [sum_eq_zero, mul_zero]
        intro i _
        rw [hα, hy, PiLp.zero_apply, neg_zero, hD, inner_zero_left, ite_self]
      rw [this, abs_zero]; exact hM

end UVLean.Eb
