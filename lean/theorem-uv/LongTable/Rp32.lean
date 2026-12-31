/- Session C, job C8c: the numbers. No `sorry`. -/
import LongTable.Rp31

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt UVLean.Stmt2

set_option linter.unusedSectionVars false

/-- A power of `log(1/a)` times a positive power of `a` is eventually at most `1`. -/
theorem log_pow_small (B c : ℝ) (m : ℕ) (hc : 0 < c) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, B * Real.log (1 / a) ^ m * a ^ c ≤ 1 := by
  have h : Tendsto (fun t : ℝ => t ^ (m : ℝ) * Real.exp (-c * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hc
  have h2 : Tendsto (fun a : ℝ => Real.log (1 / a)) (𝓝[>] 0) atTop := by
    have : (fun a : ℝ => Real.log (1 / a)) = fun a => -Real.log a := by
      funext a; rw [one_div, Real.log_inv]
    rw [this]
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h3 := (h.comp h2).const_mul B
  rw [mul_zero] at h3
  filter_upwards [h3.eventually_le_const one_pos, self_mem_nhdsWithin] with a ha (a0 : 0 < a)
  have e : a ^ c = Real.exp (-c * Real.log (1 / a)) := by
    rw [Real.rpow_def_of_pos a0, one_div, Real.log_inv]; congr 1; ring
  rw [e]
  simpa only [Function.comp, Real.rpow_natCast, mul_assoc] using ha

/-- **C8c, the numbers.** `N = n₀n₁n₂` cells, `r` any number bounded as in `onelevel_bound`. With
`κ̂, κ, R` polylog, `g ≥ a³`, `N ≤ a⁻⁴`, `n₀ ≥ a^{-c}` and `q² ≥ 4(K+8) κ̂ log(1/a)`:
`N · r^{1/N} ≤ a^{K+1}`, with `a₀` independent of the torus and the level. -/
theorem numbers (C c : ℝ) (hC : 1 ≤ C) (hc : 0 < c) (D0 d K : ℕ) :
    ∃ a0 > (0 : ℝ), ∀ a : ℝ, 0 < a → a < a0 → ∀ (n0 n1 n2 N : ℕ) (g κh κ q r : ℝ) (R : ℕ),
      N = n0 * n1 * n2 → 0 < n0 → 0 < n1 → 0 < n2 → (N : ℝ) ≤ (a ^ 4)⁻¹ → a ^ (-c) ≤ n0 →
      a ^ 3 ≤ g → g ≤ 1 → 1 ≤ κh → κh ≤ Real.log (1 / a) ^ d → 1 ≤ κ → κ ≤ Real.log (1 / a) ^ d →
      (R : ℝ) ≤ Real.log (1 / a) ^ d → 0 ≤ q → 4 * ((K : ℝ) + 8) * κh * Real.log (1 / a) ≤ q ^ 2 →
      0 ≤ r → r ≤ (C * κh ^ D0 * (κ * ((R : ℝ) + 1)) ^ (6 * D0)) ^ N
          * (g ^ (D0 * (2 * n1 * n2 + 1)))⁻¹ * Real.exp (-((N : ℝ) * q ^ 2 / (4 * κh))) →
      (N : ℝ) * r ^ (1 / (N : ℝ)) ≤ a ^ (K + 1) := by
  have E1 := log_pow_small (C * 2 ^ (6 * D0)) 1 (d * D0 + 2 * d * (6 * D0)) one_pos
  have E2 := log_pow_small (9 * (D0 : ℝ)) c 1 hc
  have E3 : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 / 3 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have E4 : ∀ᶠ a : ℝ in 𝓝[>] 0, Real.log (1 / a) ∈ Ici (1 : ℝ) := by
    have h2 : Tendsto (fun a : ℝ => -Real.log a) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    filter_upwards [h2.eventually_ge_atTop 1] with a ha
    rw [mem_Ici, one_div, Real.log_inv]; exact ha
  obtain ⟨a0, ha0, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (E1.and (E2.and (E3.and E4)))
  refine ⟨a0, ha0, fun a a_pos a_lt n0 n1 n2 N g κh κ q r R hN p0 p1 p2 hNa hn0 hg hg1 hκh hκhl
    hκ hκl hR q0 hq r0 hr => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := H ⟨a_pos, a_lt⟩
  simp only [mem_Ici] at e4
  set l := Real.log (1 / a) with hl
  have N0 : 0 < N := by rw [hN]; exact Nat.mul_pos (Nat.mul_pos p0 p1) p2
  have NR : (0 : ℝ) < N := by exact_mod_cast N0
  have g0 : 0 < g := lt_of_lt_of_le (pow_pos a_pos 3) hg
  have κh0 : 0 < κh := by linarith
  have C0 : 0 ≤ C := by linarith
  set B : ℝ := C * κh ^ D0 * (κ * ((R : ℝ) + 1)) ^ (6 * D0) with hB
  have B0 : 0 ≤ B := mul_nonneg (mul_nonneg C0 (pow_nonneg κh0.le _))
    (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  set T : ℝ := (g ^ (D0 * (2 * n1 * n2 + 1)))⁻¹ with hT
  have T0 : 0 ≤ T := inv_nonneg.2 (pow_nonneg g0.le _)
  set X : ℝ := Real.exp (-(q ^ 2 / (4 * κh))) with hX
  have X0 : 0 ≤ X := (Real.exp_pos _).le
  set y : ℝ := 1 / (N : ℝ) with hy
  have y0 : 0 ≤ y := by positivity
  have pw : ∀ z : ℝ, 0 ≤ z → (z ^ N) ^ y = z := fun z z0 => by
    rw [hy, one_div]; exact Real.pow_rpow_inv_natCast z0 N0.ne'
  have expN : Real.exp (-((N : ℝ) * q ^ 2 / (4 * κh))) = X ^ N := by
    rw [hX, ← Real.exp_nat_mul]; congr 1; ring
  have root : r ^ y ≤ B * T ^ y * X := by
    refine (Real.rpow_le_rpow r0 hr y0).trans_eq ?_
    rw [expN, Real.mul_rpow (mul_nonneg (pow_nonneg B0 _) T0) (pow_nonneg X0 _),
      Real.mul_rpow (pow_nonneg B0 _) T0, pw B B0, pw X X0]
  -- the three factors
  have Bb : B ≤ a⁻¹ := by
    have R1 : (R : ℝ) + 1 ≤ 2 * l ^ d := by
      have : (1 : ℝ) ≤ l ^ d := one_le_pow₀ e4
      linarith
    have k1 : κ * ((R : ℝ) + 1) ≤ 2 * l ^ (2 * d) := by
      refine (mul_le_mul hκl R1 (by positivity) (pow_nonneg (by linarith) _)).trans_eq ?_
      rw [two_mul d, pow_add]; ring
    have h1 : B ≤ C * 2 ^ (6 * D0) * l ^ (d * D0 + 2 * d * (6 * D0)) := by
      have l0 : 0 ≤ l := by linarith
      have a1 : κh ^ D0 ≤ l ^ (d * D0) := by
        rw [pow_mul]; exact pow_le_pow_left₀ κh0.le hκhl _
      have a2 : (κ * ((R : ℝ) + 1)) ^ (6 * D0) ≤ 2 ^ (6 * D0) * l ^ (2 * d * (6 * D0)) := by
        rw [pow_mul l, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) k1 _
      refine (mul_le_mul (mul_le_mul_of_nonneg_left a1 C0) a2
        (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
        (mul_nonneg C0 (pow_nonneg l0 _))).trans_eq ?_
      rw [pow_add]; ring
    rw [Real.rpow_one] at e1
    rw [inv_eq_one_div, le_div_iff₀ a_pos]
    exact le_trans (mul_le_mul_of_nonneg_right h1 a_pos.le) e1
  have Tb : T ^ y ≤ Real.exp 1 := by
    have gl : g⁻¹ ≤ Real.exp (3 * l) := by
      have h1 : g⁻¹ ≤ (a ^ 3)⁻¹ := inv_anti₀ (pow_pos a_pos 3) hg
      refine h1.trans_eq ?_
      rw [show (3 : ℝ) * l = ((3 : ℕ) : ℝ) * l by norm_num, Real.exp_nat_mul, hl, one_div,
        Real.exp_log (inv_pos.2 a_pos), inv_pow]
    have h2 : T ≤ Real.exp (((D0 * (2 * n1 * n2 + 1) : ℕ) : ℝ) * (3 * l)) := by
      rw [Real.exp_nat_mul, hT, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 g0.le) gl _
    refine (Real.rpow_le_rpow T0 h2 y0).trans ?_
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have n0a : ((n0 : ℝ))⁻¹ ≤ a ^ c := by
      have := inv_anti₀ (Real.rpow_pos_of_pos a_pos _) hn0
      rwa [Real.rpow_neg a_pos.le, inv_inv] at this
    have ratio : (((2 * n1 * n2 + 1 : ℕ)) : ℝ) * y ≤ 3 * a ^ c := by
      have h3 : 2 * n1 * n2 + 1 ≤ 3 * (n1 * n2) := by
        have : 1 ≤ n1 * n2 := Nat.mul_pos p1 p2
        rw [mul_assoc]; omega
      have h4 : (((2 * n1 * n2 + 1 : ℕ)) : ℝ) ≤ 3 * ((n1 : ℝ) * n2) := by exact_mod_cast h3
      refine (mul_le_mul_of_nonneg_right h4 y0).trans ?_
      have e : 3 * ((n1 : ℝ) * n2) * y = 3 * ((n0 : ℝ))⁻¹ := by
        have a0' : (n0 : ℝ) ≠ 0 := by exact_mod_cast p0.ne'
        have a1' : (n1 : ℝ) ≠ 0 := by exact_mod_cast p1.ne'
        have a2' : (n2 : ℝ) ≠ 0 := by exact_mod_cast p2.ne'
        rw [hy, hN]; push_cast; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left n0a (by norm_num)
    have l0 : 0 ≤ l := by linarith
    have D00 : (0 : ℝ) ≤ D0 := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left ratio (mul_nonneg D00 (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) l0))
    rw [pow_one] at e2
    calc ((D0 * (2 * n1 * n2 + 1) : ℕ) : ℝ) * (3 * l) * y
        = (D0 : ℝ) * (3 * l) * ((((2 * n1 * n2 + 1 : ℕ)) : ℝ) * y) := by
          rw [Nat.cast_mul]; ring
      _ ≤ (D0 : ℝ) * (3 * l) * (3 * a ^ c) := this
      _ = 9 * (D0 : ℝ) * l * a ^ c := by ring
      _ ≤ 1 := e2
  have Xb : X ≤ a ^ (K + 8) := by
    have h1 : ((K : ℝ) + 8) * l ≤ q ^ 2 / (4 * κh) := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) hq
      ring
    refine (Real.exp_le_exp.2 (neg_le_neg h1)).trans_eq ?_
    rw [show -(((K : ℝ) + 8) * l) = ((K + 8 : ℕ) : ℝ) * (-l) by push_cast; ring, Real.exp_nat_mul, hl,
      one_div, Real.log_inv, neg_neg, Real.exp_log a_pos]
  have e3' : Real.exp 1 * a ^ 2 ≤ 1 := by
    have h1 : a ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ a_pos.le e3.le 2
    have h2 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    refine (mul_le_mul h2 h1 (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have Ty0 : 0 ≤ T ^ y := Real.rpow_nonneg T0 _
  calc (N : ℝ) * r ^ y ≤ (a ^ 4)⁻¹ * (a⁻¹ * Real.exp 1 * a ^ (K + 8)) :=
        mul_le_mul hNa (root.trans (mul_le_mul (mul_le_mul Bb Tb Ty0 (inv_nonneg.2 a_pos.le)) Xb X0
          (mul_nonneg (inv_nonneg.2 a_pos.le) (Real.exp_pos _).le)))
          (Real.rpow_nonneg r0 _) (inv_nonneg.2 (pow_nonneg a_pos.le _))
    _ = a ^ (K + 1) * (Real.exp 1 * a ^ 2) := by
        have ha := a_pos.ne'
        rw [show K + 8 = (K + 1) + 2 + 5 by ring, pow_add, pow_add]
        field_simp
    _ ≤ a ^ (K + 1) := mul_le_of_le_one_right (pow_nonneg a_pos.le _) e3'

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

/-- **C8b and C8c together.** `# · (ν(every cube bad)/Z)^{1/#} ≤ a^{K+1}` for `a < a₀`, where `a₀`
depends on the group, `K`, `c` and the polylog degree only. -/
theorem onelevel_small {d0 : G → ℝ} {D0 : ℕ} (V : VolData Lg d0 D0) (c : ℝ) (hc : 0 < c) (d K : ℕ) :
    ∃ a0 > (0 : ℝ), ∀ a : ℝ, 0 < a → a < a0 →
      ∀ (mc : Fin 3 → ℕ) [∀ i, NeZero (mc i)] (n : Lat3.Tor) [∀ i, NeZero (n i)],
      (∀ i, n i = 2 * mc i) → (cells n : ℝ) ≤ (a ^ 4)⁻¹ → a ^ (-c) ≤ n 0 →
      ∀ (ν : Measure (Lat3.Conf n G)) [IsFiniteMeasure ν] (Z c' g κh q : ℝ) (x : Datum Lg),
        ν.real univ ≤ Z → a ^ 3 ≤ g → g ≤ 1 → 1 ≤ κh → κh ≤ Real.log (1 / a) ^ d →
        x.κ ≤ Real.log (1 / a) ^ d → (x.R : ℝ) ≤ Real.log (1 / a) ^ d →
        0 ≤ q → 4 * ((K : ℝ) + 8) * κh * Real.log (1 / a) ≤ q ^ 2 →
        x.g = g → 0 ≤ x.p → x.η ≤ 1 →
        (∀ A : Set (Lat3.Conf n G), MeasurableSet A → ν A ≤ ∫⁻ U in A, ENNReal.ofReal
          ({U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4}.indicator
            (fun U => Real.exp (-c' * cells n + cells n
              - (1 / (κh * g ^ 2)) * ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2)) U) ∂(Lat3.eta n G)) →
        (∀ A : Set (Lat3.Conf n G), MeasurableSet A → A ⊆ Lat3.Dgood Lg n q g →
          ENNReal.ofReal (Real.exp (-1)) * ∫⁻ U in A, ENNReal.ofReal
            (Real.exp (-c' * cells n - x.act Lg n U)) ∂(Lat3.eta n G) ≤ ν A) →
        (cells n : ℝ) * (ν.real (AllBad mc (gset Lg q g)) / Z) ^ (1 / (cells n : ℝ)) ≤ a ^ (K + 1) := by
  obtain ⟨C, C1, H⟩ := onelevel_bound Lg V
  obtain ⟨a0, ha0, N⟩ := numbers C c C1 hc D0 d K
  refine ⟨a0, ha0, fun a a_pos a_lt mc _ n _ hn hNa hn0 ν _ Z c' g κh q x hZ hg hg1 hκh hκhl hκl hR
    q0 hq hxg hp hη Up Lo => ?_⟩
  have g0 : 0 < g := lt_of_lt_of_le (pow_pos a_pos 3) hg
  have Z0 : 0 ≤ Z := le_trans measureReal_nonneg hZ
  exact N a a_pos a_lt (n 0) (n 1) (n 2) (cells n) g κh x.κ q _ x.R rfl (NeZero.pos _) (NeZero.pos _)
    (NeZero.pos _) hNa hn0 hg hg1 hκh hκhl x.d.m_ok.one_le hκl hR q0 hq
    (div_nonneg measureReal_nonneg Z0)
    (H mc n hn ν Z c' g κh q x hZ g0 hg1 hκh q0 hxg hp hη Up Lo)

end UVLean.Rp
