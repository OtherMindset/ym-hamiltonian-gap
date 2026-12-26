/- The moments of the uniform coordinate on SU(2) = unit quaternions.
   Part A: conjugation by a unit quaternion. -/
import Mathlib.Analysis.Quaternion
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import LongTable.HaarTwoSided

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
namespace SU2k
set_option linter.unusedSectionVars false

/-- Inner product of imaginary parts. -/
def ip (a b : Quaternion ℝ) : ℝ := a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK

def qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
def qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
def qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩

noncomputable def cj (g : S3) (v : Quaternion ℝ) : Quaternion ℝ :=
  S3.val g * v * star (S3.val g)

theorem normSq_val (g : S3) : (S3.val g).re ^ 2 + (S3.val g).imI ^ 2 + (S3.val g).imJ ^ 2
    + (S3.val g).imK ^ 2 = 1 := by
  have h1 := S3.norm_val g
  have h2 := Quaternion.normSq_eq_norm_mul_self (S3.val g)
  rw [h1] at h2
  have : Quaternion.normSq (S3.val g) = (S3.val g).re * (S3.val g).re + (S3.val g).imI * (S3.val g).imI
      + (S3.val g).imJ * (S3.val g).imJ + (S3.val g).imK * (S3.val g).imK := by
    simp [Quaternion.normSq_def']; ring
  nlinarith [this]

theorem val_mul (g h : S3) : S3.val (g * h) = S3.val g * S3.val h := rfl
theorem val_one : S3.val (1 : S3) = 1 := rfl

theorem star_mul_val (g : S3) : star (S3.val g) * S3.val g = 1 := by
  have hn := normSq_val g
  ext <;> simp <;> nlinarith [hn]

theorem mul_star_val (g : S3) : S3.val g * star (S3.val g) = 1 := by
  have hn := normSq_val g
  ext <;> simp <;> nlinarith [hn]

theorem val_inv (g : S3) : S3.val g⁻¹ = star (S3.val g) := by
  have h : S3.val (g⁻¹) = S3.val g⁻¹ := rfl
  rw [h]
  have := mul_star_val g
  exact (inv_eq_of_mul_eq_one_right this)

theorem cj_mul (g h : S3) (v : Quaternion ℝ) : cj (g * h) v = cj g (cj h v) := by
  unfold cj
  rw [val_mul, star_mul]
  simp only [mul_assoc]

theorem cj_one (v : Quaternion ℝ) : cj 1 v = v := by simp [cj, val_one]

theorem cj_inv_cj (g : S3) (v : Quaternion ℝ) : cj g⁻¹ (cj g v) = v := by
  rw [← cj_mul, inv_mul_cancel, cj_one]

theorem cj_cj_inv (g : S3) (v : Quaternion ℝ) : cj g (cj g⁻¹ v) = v := by
  rw [← cj_mul, mul_inv_cancel, cj_one]

theorem cj_add (g : S3) (a b : Quaternion ℝ) : cj g (a + b) = cj g a + cj g b := by
  simp [cj, mul_add, add_mul]

theorem cj_smul (g : S3) (c : ℝ) (a : Quaternion ℝ) : cj g (c • a) = c • cj g a := by
  simp [cj]

theorem ip_cj (g : S3) (a b : Quaternion ℝ) : ip (cj g a) (cj g b) = ip a b := by
  have hn := normSq_val g
  unfold cj ip
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  linear_combination (((S3.val g).re ^ 2 + (S3.val g).imI ^ 2 + (S3.val g).imJ ^ 2 + (S3.val g).imK ^ 2) + 1) * (a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK) * hn

theorem re_cj (g : S3) (v : Quaternion ℝ) : (cj g v).re = v.re := by
  have hn := normSq_val g
  unfold cj
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  linear_combination v.re * hn


theorem cont_cj (v : Quaternion ℝ) : Continuous (fun h : S3 => cj h v) := by
  unfold cj
  have := S3.continuous_val
  exact (this.mul continuous_const).mul (continuous_star.comp this)

theorem norm_eq_one_of (q : Quaternion ℝ) (h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) :
    ‖q‖ = 1 := by
  have h2 := Quaternion.normSq_eq_norm_mul_self q
  have : Quaternion.normSq q = 1 := by
    simp [Quaternion.normSq_def']; nlinarith [h]
  rw [this] at h2
  nlinarith [norm_nonneg q]

/-- An element of `S3` from a nonzero quaternion. -/
noncomputable def normalize (w : Quaternion ℝ) (hw : w ≠ 0) : S3 :=
  ⟨(‖w‖⁻¹) • w, by
    simp [norm_smul, hw]⟩

theorem val_normalize (w : Quaternion ℝ) (hw : w ≠ 0) : S3.val (normalize w hw) = (‖w‖⁻¹) • w := rfl

theorem exists_cj_qi (u : Quaternion ℝ) (hre : u.re = 0) (hn : ip u u = 1) :
    ∃ g : S3, cj g qi = u := by
  by_cases hu : u = -qi
  · refine ⟨⟨qj, by simpa using norm_eq_one_of qj (by simp [qj])⟩, ?_⟩
    subst hu
    show qj * qi * star qj = -qi
    ext <;> simp [qi, qj]
  · have hw : (1 - u * qi) ≠ 0 := by
      intro h
      apply hu
      have h0 := congrArg (fun q : Quaternion ℝ => q.re) h
      have h1 := congrArg (fun q : Quaternion ℝ => q.imI) h
      have h2 := congrArg (fun q : Quaternion ℝ => q.imJ) h
      have h3 := congrArg (fun q : Quaternion ℝ => q.imK) h
      simp [qi, hre] at h0 h1 h2 h3
      ext <;> simp [qi, hre] <;> nlinarith [hn, h0, h1, h2, h3]
    refine ⟨normalize _ hw, ?_⟩
    have hn' : u.imI * u.imI + u.imJ * u.imJ + u.imK * u.imK = 1 := by simpa [ip] using hn
    have key1 : (1 - u * qi) * qi = u * (1 - u * qi) := by
      ext <;> simp [qi, hre] <;> nlinarith [hn']
    have hc : ‖(1 - u * qi)‖ ^ 2 = Quaternion.normSq (1 - u * qi) := by
      rw [Quaternion.normSq_eq_norm_mul_self]; ring
    have hn0 : ‖(1 - u * qi)‖ ≠ 0 := by simpa using hw
    show ((‖(1 - u * qi)‖⁻¹) • (1 - u * qi)) * qi * star ((‖(1 - u * qi)‖⁻¹) • (1 - u * qi)) = u
    set w := (1 - u * qi) with hwdef
    have hs : star ((‖w‖⁻¹) • w) = (‖w‖⁻¹) • star w := by ext <;> simp
    rw [hs, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, key1, smul_smul, mul_assoc, Quaternion.self_mul_star,
      ← hc]
    have h1 : ‖w‖⁻¹ * ‖w‖⁻¹ * (‖w‖ ^ 2 : ℝ) = 1 := by field_simp
    have h2 : ∀ c : ℝ, u * (c : Quaternion ℝ) = c • u := fun c => by ext <;> simp <;> ring
    rw [h2, smul_smul, h1, one_smul]


/-! ### Moments -/

/-- The moment `∫ ⟨h i h⁻¹, v⟩^k dh`. -/
noncomputable def M (k : ℕ) (v : Quaternion ℝ) : ℝ := ∫ h, (ip (cj h qi) v) ^ k ∂(haarP S3)

theorem cont_ip_cj (v : Quaternion ℝ) : Continuous (fun h : S3 => ip (cj h qi) v) := by
  unfold ip
  have := cont_cj qi
  have h1 : Continuous (fun h : S3 => (cj h qi).imI) := Quaternion.continuous_imI.comp this
  have h2 : Continuous (fun h : S3 => (cj h qi).imJ) := Quaternion.continuous_imJ.comp this
  have h3 : Continuous (fun h : S3 => (cj h qi).imK) := Quaternion.continuous_imK.comp this
  fun_prop

theorem integrable_pow (k : ℕ) (v : Quaternion ℝ) :
    Integrable (fun h : S3 => (ip (cj h qi) v) ^ k) (haarP S3) :=
  ((cont_ip_cj v).pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem M_cj (k : ℕ) (g : S3) (v : Quaternion ℝ) : M k (cj g v) = M k v := by
  unfold M
  have : ∀ h : S3, ip (cj h qi) (cj g v) = ip (cj (g⁻¹ * h) qi) v := fun h => by
    rw [cj_mul, ← ip_cj g⁻¹ (cj h qi) (cj g v), cj_inv_cj]
  simp_rw [this]
  exact integral_mul_left_eq_self (fun h : S3 => (ip (cj h qi) v) ^ k) g⁻¹

theorem ip_smul_right (x : Quaternion ℝ) (c : ℝ) (v : Quaternion ℝ) : ip x (c • v) = c * ip x v := by
  simp [ip]; ring

theorem M_smul (k : ℕ) (c : ℝ) (v : Quaternion ℝ) : M k (c • v) = c ^ k * M k v := by
  unfold M
  simp_rw [ip_smul_right, mul_pow]
  exact integral_const_mul _ _

theorem M_unit (k : ℕ) (u : Quaternion ℝ) (hre : u.re = 0) (hn : ip u u = 1) : M k u = M k qi := by
  obtain ⟨g, hg⟩ := exists_cj_qi u hre hn
  rw [← hg, M_cj]

theorem M_gen (k : ℕ) (v : Quaternion ℝ) (hre : v.re = 0) (c : ℝ) (hc : 0 < c) (hn : ip v v = c ^ 2) :
    M k v = c ^ k * M k qi := by
  have hv : v = c • (c⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hu : ip (c⁻¹ • v) (c⁻¹ • v) = 1 := by
    rw [ip_smul_right]
    have : ip (c⁻¹ • v) v = c⁻¹ * ip v v := by
      simp [ip]; ring
    rw [this, hn]; field_simp
  have hre' : (c⁻¹ • v).re = 0 := by simp [hre]
  rw [hv, M_smul, M_unit k _ hre' hu]


/-! ### The recursion for the even moments -/

/-- `∫ (F + t G)^k = Σ_j C(k,j) t^j ∫ F^{k-j} G^j`. -/
theorem int_binom (F G : S3 → ℝ) (hF : Continuous F) (hG : Continuous G) (t : ℝ) (k : ℕ) :
    ∫ h, (F h + t * G h) ^ k ∂(haarP S3) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * t ^ j * ∫ h, F h ^ (k - j) * G h ^ j ∂(haarP S3) := by
  have h1 : ∀ h, (F h + t * G h) ^ k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * t ^ j * (F h ^ (k - j) * G h ^ j) := by
    intro h
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow]; ring
  simp_rw [h1]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  · intro j _
    exact (continuous_const.mul ((hF.pow _).mul (hG.pow _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem coeff_two_expand (n : ℕ) :
    ((1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ n).coeff 2 = n := by
  have : (1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ n =
      Polynomial.expand ℝ 2 ((1 + Polynomial.X) ^ n) := by
    simp [map_pow, map_add, Polynomial.expand_X]
  rw [this, Polynomial.coeff_expand (by norm_num)]
  have := Polynomial.coeff_one_add_X_pow ℝ n 1
  simp [this]

/-- The coefficient of `t²`. -/
theorem coeff2 (w : Quaternion ℝ) (hre : w.re = 0) (hiw : ip qi w = 0) (hww : ip w w = 1) (n : ℕ) :
    ((2 * n).choose 2 : ℝ) * ∫ h, (ip (cj h qi) qi) ^ (2 * n - 2) * (ip (cj h qi) w) ^ 2 ∂(haarP S3)
      = n * M (2 * n) qi := by
  set k := 2 * n with hk
  set P : Polynomial ℝ := ∑ j ∈ Finset.range (k + 1), Polynomial.C ((k.choose j : ℝ) *
      ∫ h, (ip (cj h qi) qi) ^ (k - j) * (ip (cj h qi) w) ^ j ∂(haarP S3)) * Polynomial.X ^ j with hP
  set Q : Polynomial ℝ := Polynomial.C (M k qi) * (1 + Polynomial.X ^ 2) ^ n with hQ
  have hPQ : P = Q := by
    apply Polynomial.funext
    intro t
    have hv : M k (qi + t • w) = (1 + t ^ 2) ^ n * M k qi := by
      have h1 : ip (qi + t • w) (qi + t • w) = (Real.sqrt (1 + t ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have hI : w.imI = 0 := by simpa [ip, qi] using hiw
        have hw' : w.imJ * w.imJ + w.imK * w.imK = 1 := by
          simpa [ip, hI] using hww
        simp [ip, qi, hI]
        linear_combination t ^ 2 * hw'
      rw [M_gen k _ (by simp [qi, hre]) (Real.sqrt (1 + t ^ 2)) (Real.sqrt_pos.2 (by positivity)) h1]
      rw [hk, pow_mul, Real.sq_sqrt (by positivity)]
    have hl : M k (qi + t • w) = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * t ^ j *
        ∫ h, (ip (cj h qi) qi) ^ (k - j) * (ip (cj h qi) w) ^ j ∂(haarP S3) := by
      unfold M
      have e : ∀ h : S3, ip (cj h qi) (qi + t • w) = ip (cj h qi) qi + t * ip (cj h qi) w := fun h => by
        simp [ip]; ring
      simp_rw [e]
      exact int_binom _ _ (cont_ip_cj qi) (cont_ip_cj w) t k
    simp only [hP, hQ, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one]
    rw [show (∑ x ∈ Finset.range (k + 1), ((k.choose x : ℝ) *
        ∫ (h : S3), ip (cj h qi) qi ^ (k - x) * ip (cj h qi) w ^ x ∂haarP S3) * t ^ x) =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * t ^ j *
        ∫ h, (ip (cj h qi) qi) ^ (k - j) * (ip (cj h qi) w) ^ j ∂(haarP S3) from
        Finset.sum_congr rfl fun j _ => by ring, ← hl, hv]; ring
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff 2) hPQ
  simp only [hP, hQ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, coeff_two_expand] at hc
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; have : k = 0 := by simp [hk]
    rw [this]; simp
  · have h2 : 2 ∈ Finset.range (k + 1) := by simp [hk]; omega
    simp only [Finset.sum_ite_eq, h2, ↓reduceIte] at hc
    rw [hc]; ring


theorem unit_X (h : S3) : (ip (cj h qi) qi) ^ 2 + (ip (cj h qi) qj) ^ 2 + (ip (cj h qi) qk) ^ 2 = 1 := by
  have := ip_cj h qi qi
  simp [ip, qi, qj, qk] at this ⊢
  nlinarith [this]

theorem M_zero : M 0 qi = 1 := by simp [M]

theorem M_recursion (m : ℕ) :
    (2 * ((m : ℝ) + 1) + 1) * M (2 * (m + 1)) qi = (2 * ((m : ℝ) + 1) - 1) * M (2 * m) qi := by
  have hB := coeff2 qj (by simp [qj]) (by simp [ip, qi, qj]) (by simp [ip, qj]) (m + 1)
  have hC := coeff2 qk (by simp [qk]) (by simp [ip, qi, qk]) (by simp [ip, qk]) (m + 1)
  have e : 2 * (m + 1) - 2 = 2 * m := by omega
  rw [e] at hB hC
  have hsum : (∫ h, (ip (cj h qi) qi) ^ (2 * m) * (ip (cj h qi) qj) ^ 2 ∂(haarP S3)) +
      ∫ h, (ip (cj h qi) qi) ^ (2 * m) * (ip (cj h qi) qk) ^ 2 ∂(haarP S3) =
      M (2 * m) qi - M (2 * (m + 1)) qi := by
    have ic : ∀ (w : Quaternion ℝ) (k : ℕ), Integrable
        (fun h : S3 => (ip (cj h qi) qi) ^ k * (ip (cj h qi) w) ^ 2) (haarP S3) := fun w k =>
      (((cont_ip_cj qi).pow k).mul ((cont_ip_cj w).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_add (ic qj _) (ic qk _)]
    unfold M
    rw [← integral_sub (integrable_pow _ _) (integrable_pow _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    have := unit_X h
    simp only []
    have hp : (ip (cj h qi) qi) ^ (2 * (m + 1)) = (ip (cj h qi) qi) ^ (2 * m) * (ip (cj h qi) qi) ^ 2 := by
      rw [← pow_add]; congr 1
    rw [hp]
    linear_combination (ip (cj h qi) qi) ^ (2 * m) * this
  have hch : ((2 * (m + 1)).choose 2 : ℝ) = ((m : ℝ) + 1) * (2 * m + 1) := by
    have : (2 * (m + 1)).choose 2 = (m + 1) * (2 * m + 1) := by
      rw [Nat.choose_two_right, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
        show 2 * (m + 1) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [this]; push_cast; ring
  rw [hch] at hB hC
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have key : ((m : ℝ) + 1) * ((2 * m + 1) * (M (2 * m) qi - M (2 * (m + 1)) qi)) =
      ((m : ℝ) + 1) * (2 * M (2 * (m + 1)) qi) := by
    rw [← hsum]; push_cast at hB hC; linear_combination hB + hC
  have := mul_left_cancel₀ hpos.ne' key
  linarith

theorem M_even (n : ℕ) : M (2 * n) qi = 1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp [M_zero]
  | succ m ih =>
    have := M_recursion m
    rw [ih] at this
    push_cast
    have h1 : (2 * ((m : ℝ) + 1) + 1) ≠ 0 := by positivity
    have h2 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp at this ⊢
    nlinarith [this]

noncomputable def sj : S3 := ⟨qj, by simpa using norm_eq_one_of qj (by simp [qj])⟩

theorem cj_sj : cj sj qi = (-1 : ℝ) • qi := by
  show qj * qi * star qj = (-1 : ℝ) • qi
  ext <;> simp [qi, qj]

theorem M_odd (n : ℕ) : M (2 * n + 1) qi = 0 := by
  have h := M_cj (2 * n + 1) sj qi
  rw [cj_sj, M_smul] at h
  have : ((-1 : ℝ)) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; simp
  rw [this] at h
  linarith


theorem M_unit_val (k : ℕ) (u : Quaternion ℝ) (hre : u.re = 0) (hn : ip u u = 1) :
    M k u = if Even k then 1 / ((k : ℝ) + 1) else 0 := by
  rw [M_unit k u hre hn]
  by_cases hk : Even k
  · obtain ⟨n, rfl⟩ := hk
    have he : Even (n + n) := ⟨n, rfl⟩
    simp only [he, ↓reduceIte]
    rw [show n + n = 2 * n by ring, M_even]
    push_cast; ring_nf
  · simp only [hk, ↓reduceIte]
    obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.1 hk
    exact M_odd n

theorem int_monomial (k : ℕ) :
    (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, x ^ k = if Even k then 1 / ((k : ℝ) + 1) else 0 := by
  rw [integral_pow]
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte]
    have : ((-1 : ℝ)) ^ (k + 1) = -1 := by rw [pow_succ, hk.neg_one_pow]; simp
    rw [this]; simp; field_simp; ring
  · simp only [hk, ↓reduceIte]
    have : ((-1 : ℝ)) ^ (k + 1) = 1 := ((Nat.not_even_iff_odd.1 hk).add_one).neg_one_pow
    rw [this]; simp

/-- The law of `⟨h i h⁻¹, u⟩` is uniform on `[-1,1]`, tested against polynomials. -/
theorem int_poly (Q : Polynomial ℝ) (u : Quaternion ℝ) (hre : u.re = 0) (hn : ip u u = 1) :
    ∫ h, Q.eval (ip (cj h qi) u) ∂(haarP S3) = (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, Q.eval x := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [integral_add, intervalIntegral.integral_add, hp, hq]; ring
    · exact (p.continuous).intervalIntegrable _ _
    · exact (q.continuous).intervalIntegrable _ _
    · exact ((p.continuous.comp (cont_ip_cj u))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact ((q.continuous.comp (cont_ip_cj u))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    rw [integral_const_mul, intervalIntegral.integral_const_mul]
    have h1 : ∫ h, (ip (cj h qi) u) ^ k ∂(haarP S3) = M k u := rfl
    rw [h1, M_unit_val k u hre hn, ← mul_assoc, mul_comm (1 / 2 : ℝ) a, mul_assoc, int_monomial]

end SU2k
end UVLean

#print axioms UVLean.SU2k.int_poly
#print axioms UVLean.SU2k.M_even
#print axioms UVLean.SU2k.M_odd
