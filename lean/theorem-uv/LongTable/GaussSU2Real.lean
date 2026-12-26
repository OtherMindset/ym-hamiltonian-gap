/- Real-variable proof of `NIneq`: constant `16` is not needed beyond `8` in
   the range `r ≥ √(8t)`; the range `r < √(8t)` uses the pair estimate with the mean value theorem. -/
import LongTable.GaussSU2Red

open Real Filter Topology

namespace UVLean
namespace GaussSU2Red

noncomputable def hh (s y : ℝ) : ℝ := y * Real.exp (-y ^ 2 / (2 * s))

theorem hh_neg (s y : ℝ) : hh s (-y) = -hh s y := by unfold hh; simp

theorem hasDerivAt_hh {s : ℝ} (hs : s ≠ 0) (y : ℝ) :
    HasDerivAt (hh s) ((1 - y ^ 2 / s) * Real.exp (-y ^ 2 / (2 * s))) y := by
  unfold hh
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / (2 * s)) (-(2 * y) / (2 * s)) y := by
    have := ((hasDerivAt_pow 2 y).neg).div_const (2 * s)
    simpa using this
  have h2 := h1.exp
  have h3 := (hasDerivAt_id' y).mul h2
  convert h3 using 1
  field_simp
  ring

/-- `Nsum` as a `HasSum` over `ℤ`. -/
theorem hasSum_hh {s : ℝ} (hs : 0 < s) (r : ℝ) :
    HasSum (fun k : ℤ => hh s (r + 4 * π * k)) (Nsum s r) := by
  have hpi := Real.pi_pos
  have hX : 0 < 8 * π / s := by positivity
  have h := (HurwitzZeta.hasSum_int_oddKernel (r / 2 / (2 * π)) hX).mul_left (4 * π)
  have e : ∀ k : ℤ, 4 * π * (((k : ℝ) + r / 2 / (2 * π)) * Real.exp (-π * ((k : ℝ) + r / 2 / (2 * π)) ^ 2 * (8 * π / s))) =
      hh s (r + 4 * π * k) := by
    intro k
    unfold hh
    have e1 : 4 * π * ((k : ℝ) + r / 2 / (2 * π)) = r + 4 * π * k := by field_simp; ring
    have e2 : -π * ((k : ℝ) + r / 2 / (2 * π)) ^ 2 * (8 * π / s) = -(r + 4 * π * k) ^ 2 / (2 * s) := by
      field_simp; ring
    rw [← e2, ← e1]; ring_nf
  have h' := h
  simp only [e] at h'
  have := Nsum_eq (φ := r / 2) hs
  rw [show 2 * (r / 2) = r by ring] at this
  rw [this]
  exact h'

/-- Pair estimate: for `r ≤ a ≤ b`, `r² ≥ 8t`: `e^{r²/8t} (h_t(a) − h_t(b)) ≤ 8 (h_{4t}(a) − h_{4t}(b))`. -/
theorem pair_A {t r : ℝ} (ht : 0 < t) (hr : 8 * t ≤ r ^ 2) (hr0 : 0 < r) {a b : ℝ} (ha : r ≤ a) (hab : a ≤ b) :
    Real.exp (r ^ 2 / (8 * t)) * (hh t a - hh t b) ≤ 8 * (hh (4 * t) a - hh (4 * t) b) := by
  set e := Real.exp (r ^ 2 / (8 * t)) with he
  set G : ℝ → ℝ := fun y => 8 * hh (4 * t) y - e * hh t y with hG
  have ht4 : (4 * t) ≠ 0 := by positivity
  have hder : ∀ y, HasDerivAt G (8 * ((1 - y ^ 2 / (4 * t)) * Real.exp (-y ^ 2 / (2 * (4 * t)))) -
      e * ((1 - y ^ 2 / t) * Real.exp (-y ^ 2 / (2 * t)))) y := fun y =>
    ((hasDerivAt_hh ht4 y).const_mul 8).sub ((hasDerivAt_hh ht.ne' y).const_mul e)
  have hanti : AntitoneOn G (Set.Ici r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici r) ?_ ?_ ?_
    · exact fun y _ => (hder y).continuousAt.continuousWithinAt
    · exact fun y _ => (hder y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : r < y := hy
      rw [(hder y).deriv]
      have hy2 : 8 * t ≤ y ^ 2 := by nlinarith
      have hy2' : r ^ 2 ≤ y ^ 2 := by nlinarith
      -- key exponential comparison
      have hexp : e * Real.exp (-y ^ 2 / (2 * t)) ≤ Real.exp (-y ^ 2 / (2 * (4 * t))) := by
        rw [he, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have : r ^ 2 / (8 * t) + -y ^ 2 / (2 * t) ≤ -y ^ 2 / (2 * (4 * t)) := by
          rw [show -y ^ 2 / (2 * (4 * t)) = -y ^ 2 / (8 * t) by ring_nf, show -y ^ 2 / (2 * t) = -(4 * y ^ 2) / (8 * t) by ring_nf,
            ← add_div, div_le_div_iff_of_pos_right (by positivity)]
          nlinarith
        exact this
      have h1 : 0 ≤ y ^ 2 / t - 1 := by
        rw [sub_nonneg, le_div_iff₀ ht]; linarith
      have h2 : y ^ 2 / t - 1 ≤ 8 * (y ^ 2 / (4 * t) - 1) := by
        have : y ^ 2 / (4 * t) = (y ^ 2 / t) / 4 := by field_simp
        rw [this]
        have h7 : 8 ≤ y ^ 2 / t := by rw [le_div_iff₀ ht]; linarith
        linarith
      have h3 : e * ((y ^ 2 / t - 1) * Real.exp (-y ^ 2 / (2 * t))) ≤ (y ^ 2 / t - 1) * Real.exp (-y ^ 2 / (2 * (4 * t))) := by
        calc e * ((y ^ 2 / t - 1) * Real.exp (-y ^ 2 / (2 * t))) = (y ^ 2 / t - 1) * (e * Real.exp (-y ^ 2 / (2 * t))) := by ring
          _ ≤ (y ^ 2 / t - 1) * Real.exp (-y ^ 2 / (2 * (4 * t))) := mul_le_mul_of_nonneg_left hexp h1
      have h4 : (y ^ 2 / t - 1) * Real.exp (-y ^ 2 / (2 * (4 * t))) ≤
          8 * (y ^ 2 / (4 * t) - 1) * Real.exp (-y ^ 2 / (2 * (4 * t))) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      have : 8 * ((1 - y ^ 2 / (4 * t)) * Real.exp (-y ^ 2 / (2 * (4 * t)))) -
          e * ((1 - y ^ 2 / t) * Real.exp (-y ^ 2 / (2 * t))) =
          e * ((y ^ 2 / t - 1) * Real.exp (-y ^ 2 / (2 * t))) -
          8 * (y ^ 2 / (4 * t) - 1) * Real.exp (-y ^ 2 / (2 * (4 * t))) := by ring
      rw [this]
      linarith
  have := hanti (show a ∈ Set.Ici r from ha) (show b ∈ Set.Ici r from ha.trans hab) hab
  simp only [hG] at this
  linarith

/-- The pairing `k ↔ −k−1`. -/
theorem pair_term (s r : ℝ) (n : ℕ) :
    hh s (r + 4 * π * (n : ℤ)) + hh s (r + 4 * π * ((-((n : ℤ) + 1) : ℤ) : ℝ)) =
      hh s (r + 4 * π * n) - hh s (4 * π * (n + 1) - r) := by
  have : r + 4 * π * ((-((n : ℤ) + 1) : ℤ) : ℝ) = -(4 * π * ((n : ℝ) + 1) - r) := by push_cast; ring
  rw [this, hh_neg]; push_cast; ring

/-- Case `r² ≥ 8t`: constant `8`. -/
theorem caseA {t r : ℝ} (ht : 0 < t) (hr : 8 * t ≤ r ^ 2) (hr0 : 0 < r) (hr2 : r < 2 * π) :
    Nsum t r * Real.exp (r ^ 2 / (8 * t)) ≤ 8 * Nsum (4 * t) r := by
  have ht4 : 0 < 4 * t := by linarith
  have h1 := (hasSum_hh ht r).nat_add_neg_add_one
  have h4 := (hasSum_hh ht4 r).nat_add_neg_add_one
  have hle := hasSum_le (f := fun n : ℕ => Real.exp (r ^ 2 / (8 * t)) * (hh t (r + 4 * π * (n : ℤ)) +
      hh t (r + 4 * π * ((-((n : ℤ) + 1) : ℤ) : ℝ))))
    (g := fun n : ℕ => 8 * (hh (4 * t) (r + 4 * π * (n : ℤ)) + hh (4 * t) (r + 4 * π * ((-((n : ℤ) + 1) : ℤ) : ℝ))))
    (fun n => by
      rw [pair_term, pair_term]
      refine pair_A ht hr hr0 ?_ ?_
      · push_cast; nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      · push_cast; nlinarith [Real.pi_pos])
    (h1.mul_left _) (h4.mul_left _)
  linarith

/-- Derivative bound far from the origin. -/
theorem hh_deriv_le {s ξ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hξ : 4 ≤ ξ) :
    |(1 - ξ ^ 2 / s) * Real.exp (-ξ ^ 2 / (2 * s))| ≤ 2 * Real.exp (-ξ) := by
  set u : ℝ := ξ ^ 2 / s with hu
  have hu0 : 0 ≤ u := by positivity
  have huξ : ξ ^ 2 ≤ u := by
    rw [hu, le_div_iff₀ hs]; nlinarith [sq_nonneg ξ]
  have e1 : -ξ ^ 2 / (2 * s) = -u / 2 := by rw [hu]; field_simp
  rw [e1, abs_mul, Real.abs_exp]
  have h1 : |1 - u| ≤ 1 + u := by
    rw [abs_le]; constructor <;> nlinarith
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ u / 4 by positivity)
  have h2 : 1 + u ≤ 2 * Real.exp (u / 4) := by nlinarith [sq_nonneg (u - 4)]
  have h3 : Real.exp (-u / 2) * Real.exp (u / 4) = Real.exp (-u / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (-u / 4) ≤ Real.exp (-ξ) := by
    apply Real.exp_le_exp.2; nlinarith
  calc |1 - u| * Real.exp (-u / 2) ≤ (2 * Real.exp (u / 4)) * Real.exp (-u / 2) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = 2 * Real.exp (-u / 4) := by rw [mul_assoc, mul_comm (Real.exp (u / 4)), h3]
    _ ≤ 2 * Real.exp (-ξ) := by linarith

/-- The pair `k, −k` for `k ≥ 1`. -/
theorem pair_B {s r : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hr0 : 0 < r) (hr2 : r ≤ 2) (n : ℕ) :
    |hh s (4 * π * ((n : ℝ) + 1) + r) - hh s (4 * π * ((n : ℝ) + 1) - r)| ≤
      4 * r * Real.exp (-10 * ((n : ℝ) + 1)) := by
  have hpi := Real.pi_gt_three
  set c : ℝ := 4 * π * ((n : ℝ) + 1) with hc
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc10 : 10 * ((n : ℝ) + 1) + 2 ≤ c := by rw [hc]; nlinarith
  have hbd : ∀ x ∈ Set.Icc (c - r) (c + r), ‖(1 - x ^ 2 / s) * Real.exp (-x ^ 2 / (2 * s))‖ ≤
      2 * Real.exp (-10 * ((n : ℝ) + 1)) := by
    intro x hx
    rw [Real.norm_eq_abs]
    have hx4 : 4 ≤ x := by linarith [hx.1]
    refine (hh_deriv_le hs hs1 hx4).trans ?_
    have : 10 * ((n : ℝ) + 1) ≤ x := by linarith [hx.1]
    linarith [Real.exp_le_exp.2 (show -x ≤ -10 * ((n : ℝ) + 1) by linarith)]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := hh s)
    (f' := fun x => (1 - x ^ 2 / s) * Real.exp (-x ^ 2 / (2 * s))) (s := Set.Icc (c - r) (c + r))
    (fun x _ => (hasDerivAt_hh hs.ne' x).hasDerivWithinAt) hbd (convex_Icc _ _)
    (x := c - r) (y := c + r) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  rw [← Real.norm_eq_abs]
  refine this.trans ?_
  rw [Real.norm_eq_abs, show c + r - (c - r) = 2 * r by ring, abs_of_pos (by positivity)]
  nlinarith [Real.exp_pos (-10 * ((n : ℝ) + 1))]

/-- `|N_s(r) − h_s(r)| ≤ r/10`. -/
theorem tail_B {s r : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hr0 : 0 < r) (hr2 : r ≤ 2) :
    |Nsum s r - hh s r| ≤ r / 10 := by
  have hpi := Real.pi_pos
  have h0 := (hasSum_hh hs r).nat_add_neg
  have h1 := (hasSum_nat_add_iff' 1).2 h0
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Int.cast_zero, mul_zero, add_zero, neg_zero] at h1
  set q : ℝ := Real.exp (-10) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hqle : q ≤ 1 / 80 := by
    rw [hq, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (80 : ℝ) ≤ 2 ^ 10 := by norm_num
      _ ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h2 10
  have hgeo : HasSum (fun n : ℕ => 4 * r * q * q ^ n) (4 * r * q * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0.le (by linarith)).mul_left (4 * r * q)
  have hterm : ∀ n : ℕ, |hh s (r + 4 * π * (((n + 1 : ℕ) : ℤ) : ℝ)) + hh s (r + 4 * π * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ))| ≤
      4 * r * q * q ^ n := by
    intro n
    have e : hh s (r + 4 * π * (((n + 1 : ℕ) : ℤ) : ℝ)) + hh s (r + 4 * π * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) =
        hh s (4 * π * ((n : ℝ) + 1) + r) - hh s (4 * π * ((n : ℝ) + 1) - r) := by
      have e2 : r + 4 * π * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) = -(4 * π * ((n : ℝ) + 1) - r) := by push_cast; ring
      rw [e2, hh_neg]; push_cast; ring_nf
    rw [e]
    refine (pair_B hs hs1 hr0 hr2 n).trans (le_of_eq ?_)
    rw [hq, ← Real.exp_nat_mul]
    have : Real.exp (-10 * ((n : ℝ) + 1)) = Real.exp (-10) * Real.exp (n * -10) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have hup := hasSum_le (fun n => (abs_le.1 (hterm n)).2) h1 hgeo
  have hlo := hasSum_le (fun n => (abs_le.1 (hterm n)).1) hgeo.neg h1
  have hM : 4 * r * q * (1 - q)⁻¹ ≤ r / 10 := by
    have h1q : (1 - q)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc 4 * r * q * (1 - q)⁻¹ ≤ 4 * r * q * 2 := mul_le_mul_of_nonneg_left h1q (by positivity)
      _ ≤ r / 10 := by nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- Case `r² < 8t`. -/
theorem caseB {t r : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hr0 : 0 < r) (hr : r ^ 2 < 8 * t) :
    Nsum t r * Real.exp (r ^ 2 / (8 * t)) ≤ 16 * Nsum (4 * t) r := by
  have hr2 : r ≤ 2 := by nlinarith
  have hs4 : 0 < 4 * t := by linarith
  have e1 := tail_B ht (by linarith) hr0 hr2
  have e4 := tail_B hs4 (by linarith) hr0 hr2
  rw [abs_le] at e1 e4
  set e := Real.exp (r ^ 2 / (8 * t)) with he
  have hq0 : 0 < r ^ 2 / (8 * t) := by positivity
  have hq1 : r ^ 2 / (8 * t) < 1 := by rw [div_lt_one (by positivity)]; exact hr
  have hexp1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he3 : e ≤ 3 := (Real.exp_le_exp.2 hq1.le).trans hexp1
  have he0 : 0 < e := Real.exp_pos _
  -- the main term
  have hh1 : e * hh t r ≤ r := by
    unfold hh
    have : e * (r * Real.exp (-r ^ 2 / (2 * t))) = r * Real.exp (-(3 * r ^ 2 / (8 * t))) := by
      rw [he, mul_left_comm, ← Real.exp_add]
      congr 2; field_simp; ring
    rw [this]
    have : Real.exp (-(3 * r ^ 2 / (8 * t))) ≤ 1 := by rw [Real.exp_le_one_iff]; have : 0 ≤ 3 * r ^ 2 / (8 * t) := by positivity
                                                       linarith
    nlinarith
  have hh4 : r / 3 ≤ hh (4 * t) r := by
    unfold hh
    have : Real.exp (-r ^ 2 / (2 * (4 * t))) = Real.exp (-(r ^ 2 / (8 * t))) := by congr 1; field_simp; ring
    rw [this]
    have h1 : 1 / 3 ≤ Real.exp (-(r ^ 2 / (8 * t))) := by
      have : Real.exp (-1) ≤ Real.exp (-(r ^ 2 / (8 * t))) := Real.exp_le_exp.2 (by linarith)
      have h2 : 1 / 3 ≤ Real.exp (-1) := by
        rw [Real.exp_neg]; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (Real.exp_pos 1) hexp1
      linarith
    nlinarith
  have hN1 : Nsum t r ≤ hh t r + r / 10 := by linarith
  calc Nsum t r * e ≤ (hh t r + r / 10) * e := mul_le_mul_of_nonneg_right hN1 he0.le
    _ = e * hh t r + r / 10 * e := by ring
    _ ≤ r + r / 10 * 3 := by
        have : r / 10 * e ≤ r / 10 * 3 := mul_le_mul_of_nonneg_left he3 (by positivity)
        linarith
    _ ≤ 16 * (hh (4 * t) r - r / 10) := by linarith
    _ ≤ 16 * Nsum (4 * t) r := by linarith

/-- **`NIneq` is true.** -/
theorem NIneq_true : NIneq := by
  intro t ht ht4 r hr0 hr2
  by_cases h : 8 * t ≤ r ^ 2
  · have hA := caseA ht h hr0 hr2
    have hpos : 0 < Nsum (4 * t) r := by
      have := Nsum_pos (s := 4 * t) (φ := r / 2) (by linarith) (by linarith [Real.pi_gt_three]) (by linarith) (by linarith)
      rwa [show 2 * (r / 2) = r by ring] at this
    linarith
  · exact caseB ht ht4 hr0 (not_le.1 h)

end GaussSU2Red
end UVLean
