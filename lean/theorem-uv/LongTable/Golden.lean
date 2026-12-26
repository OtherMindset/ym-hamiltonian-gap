/- Theorem UV, `Golden`: Golden's trace inequality in a non-unital real *-algebra with a tracial functional.
  `|τ(m^[k+1])| ≤ τ((m m*)^[k])`, where `a^[k]` is `a` squared `k` times (only powers of two occur, so no unit is
  needed). The proof is by strong induction on `k`. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Star
import Mathlib.Tactic.Module
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

namespace UVLean

section
variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℝ A] [SMulCommClass ℝ A A]
  [IsScalarTower ℝ A A] [StarModule ℝ A]

/-- `a` squared `k` times. -/
def sqit (a : A) : ℕ → A
  | 0 => a
  | k + 1 => sqit a k * sqit a k

/-- `x^{n+1}`. -/
def pw (x : A) : ℕ → A
  | 0 => x
  | n + 1 => x * pw x n

theorem pw_add (x : A) (m n : ℕ) : pw x m * pw x n = pw x (m + n + 1) := by
  induction m with
  | zero => simp [pw]
  | succ m ih =>
    show (x * pw x m) * pw x n = pw x (m + 1 + n + 1)
    rw [mul_assoc, ih]
    have : m + 1 + n + 1 = (m + n + 1) + 1 := by omega
    rw [this]; rfl

theorem sqit_eq_pw (x : A) (k : ℕ) : sqit x k = pw x (2 ^ k - 1) := by
  induction k with
  | zero => simp [sqit, pw]
  | succ k ih =>
    show sqit x k * sqit x k = _
    rw [ih, pw_add]
    congr 1
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega

theorem sqit_succ' (m : A) (k : ℕ) : sqit m (k + 1) = sqit (m * m) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show sqit m (k + 1) * sqit m (k + 1) = sqit (m * m) k * sqit (m * m) k
    rw [ih]

theorem star_sqit (a : A) (k : ℕ) : star (sqit a k) = sqit (star a) k := by
  induction k with
  | zero => rfl
  | succ k ih => show star (sqit a k * sqit a k) = sqit (star a) k * sqit (star a) k; rw [star_mul, ih]

/-- A tracial functional: cyclic, `*`-invariant and positive. -/
structure IsTrace (τ : A →ₗ[ℝ] ℝ) : Prop where
  cyc : ∀ a b, τ (a * b) = τ (b * a)
  star_inv : ∀ a, τ (star a) = τ a
  nonneg : ∀ a, 0 ≤ τ (a * star a)

variable {τ : A →ₗ[ℝ] ℝ}

theorem IsTrace.pw_cyc (hτ : IsTrace τ) (a b : A) (n : ℕ) : τ (pw (a * b) n) = τ (pw (b * a) n) := by
  have key : ∀ n, pw (a * b) (n + 1) = a * pw (b * a) n * b := by
    intro n
    induction n with
    | zero => show a * b * (a * b) = a * (b * a) * b; simp only [mul_assoc]
    | succ n ih =>
      show a * b * pw (a * b) (n + 1) = a * (b * a * pw (b * a) n) * b
      rw [ih]; simp only [mul_assoc]
  cases n with
  | zero => exact hτ.cyc a b
  | succ n =>
    rw [key n]
    calc τ (a * pw (b * a) n * b) = τ (b * (a * pw (b * a) n)) := hτ.cyc _ _
      _ = τ (pw (b * a) (n + 1)) := by show τ (b * (a * pw (b * a) n)) = τ (b * a * pw (b * a) n); rw [mul_assoc]

theorem IsTrace.sqit_cyc (hτ : IsTrace τ) (a b : A) (k : ℕ) : τ (sqit (a * b) k) = τ (sqit (b * a) k) := by
  rw [sqit_eq_pw, sqit_eq_pw]; exact hτ.pw_cyc a b _

theorem IsTrace.sqit_star (hτ : IsTrace τ) (a : A) (k : ℕ) : τ (sqit (star a) k) = τ (sqit a k) := by
  rw [← star_sqit, hτ.star_inv]

/-- Cauchy–Schwarz. -/
theorem IsTrace.cs (hτ : IsTrace τ) (a b : A) : τ (a * star b) ^ 2 ≤ τ (a * star a) * τ (b * star b) := by
  have h1 : τ (b * star a) = τ (a * star b) := by
    rw [← hτ.star_inv (a * star b), star_mul, star_star]
  have h2 : ∀ t : ℝ, 0 ≤ τ (b * star b) * (t * t) + (-2 * τ (a * star b)) * t + τ (a * star a) := by
    intro t
    have := hτ.nonneg (a - t • b)
    have e : (a - t • b) * star (a - t • b) =
        a * star a - t • (a * star b) - t • (b * star a) + (t * t) • (b * star b) := by
      rw [star_sub, star_smul, star_trivial t]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_smul, smul_sub]
      module
    rw [e] at this
    simp only [map_add, map_sub, map_smul, smul_eq_mul, h1] at this
    linarith
  have := discrim_le_zero h2
  unfold discrim at this
  nlinarith

theorem IsTrace.abs_sq (hτ : IsTrace τ) (m : A) : |τ (m * m)| ≤ τ (m * star m) := by
  have h := hτ.cs m (star m)
  rw [star_star] at h
  have e : τ (star m * m) = τ (m * star m) := hτ.cyc _ _
  rw [e] at h
  exact abs_le_of_sq_le_sq (by nlinarith) (hτ.nonneg m)

theorem sqit_sa {x : A} (h : star x = x) (k : ℕ) : star (sqit x k) = sqit x k := by
  rw [star_sqit, h]

theorem sqit_succ_sa {x : A} (h : star x = x) (k : ℕ) : sqit x (k + 1) = sqit x k * star (sqit x k) := by
  rw [sqit_sa h]; rfl

/-- Golden's inequality at level `k`. -/
def Gold (τ : A →ₗ[ℝ] ℝ) (k : ℕ) : Prop := ∀ m : A, |τ (sqit m (k + 1))| ≤ τ (sqit (m * star m) k)

/-- Products of self-adjoint elements: descend one level at a time. -/
theorem IsTrace.chain (hτ : IsTrace τ) {k : ℕ} (IH : ∀ j < k, Gold τ j) {P Q : A} (hP : star P = P)
    (hQ : star Q = Q) : ∀ t ≤ k,
    τ (sqit (P * Q) k) ≤ τ (sqit (sqit P t * sqit Q t) (k - t)) := by
  intro t
  induction t with
  | zero => intro _; simp [sqit]
  | succ t ih =>
    intro ht
    have h0 := ih (by omega)
    refine h0.trans ?_
    set P' := sqit P t with hP'
    set Q' := sqit Q t with hQ'
    have hP'a : star P' = P' := sqit_sa hP t
    have hQ'a : star Q' = Q' := sqit_sa hQ t
    obtain ⟨n, hn⟩ : ∃ n, k - t = n + 1 := ⟨k - t - 1, by omega⟩
    have hn' : k - (t + 1) = n := by omega
    rw [hn, hn']
    have g := IH n (by omega) (P' * Q')
    refine (le_abs_self _).trans (g.trans ?_)
    have e1 : P' * Q' * star (P' * Q') = P' * (Q' * Q' * P') := by
      rw [star_mul, hP'a, hQ'a]; simp only [mul_assoc]
    rw [e1, hτ.sqit_cyc]
    have e2 : Q' * Q' * P' * P' = sqit Q (t + 1) * sqit P (t + 1) := by rw [mul_assoc]; rfl
    rw [e2]
    have e3 : sqit Q (t + 1) * sqit P (t + 1) = star (sqit P (t + 1) * sqit Q (t + 1)) := by
      rw [star_mul, sqit_sa hP, sqit_sa hQ]
    rw [e3, hτ.sqit_star]

/-- **Golden's inequality**: `|τ(m^[k+1])| ≤ τ((m m*)^[k])`. -/
theorem IsTrace.golden (hτ : IsTrace τ) : ∀ k, Gold τ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro m
    cases k with
    | zero => exact hτ.abs_sq m
    | succ k =>
      rw [sqit_succ' m (k + 1)]
      refine (IH k (by omega) (m * m)).trans ?_
      obtain ⟨P, hPdef⟩ : ∃ P, P = star m * m := ⟨_, rfl⟩
      obtain ⟨Q, hQdef⟩ : ∃ Q, Q = m * star m := ⟨_, rfl⟩
      have hP : star P = P := by rw [hPdef, star_mul, star_star]
      have hQ : star Q = Q := by rw [hQdef, star_mul, star_star]
      have e1 : m * m * star (m * m) = m * (m * star m * star m) := by
        rw [star_mul]; simp only [mul_assoc]
      have e2 : m * star m * star m * m = star (P * Q) := by
        rw [star_mul, hP, hQ, hPdef, hQdef]; simp only [mul_assoc]
      rw [e1, hτ.sqit_cyc, e2, hτ.sqit_star, ← hQdef]
      -- chain down to level 0
      have c := hτ.chain (k := k) (fun j hj => IH j (by omega)) hP hQ k le_rfl
      rw [Nat.sub_self] at c
      have c' : τ (sqit (P * Q) k) ≤ τ (sqit P k * sqit Q k) := c
      refine c'.trans ?_
      -- Cauchy–Schwarz
      have hPk : star (sqit P k) = sqit P k := sqit_sa hP k
      have hQk : star (sqit Q k) = sqit Q k := sqit_sa hQ k
      have cs := hτ.cs (sqit P k) (sqit Q k)
      have eP : sqit P k * star (sqit P k) = sqit P (k + 1) := (sqit_succ_sa hP k).symm
      have eQ : sqit Q k * star (sqit Q k) = sqit Q (k + 1) := (sqit_succ_sa hQ k).symm
      rw [eP, eQ, hQk] at cs
      have ePQ : τ (sqit P (k + 1)) = τ (sqit Q (k + 1)) := by
        rw [hPdef, hQdef]; exact hτ.sqit_cyc (star m) m (k + 1)
      rw [ePQ] at cs
      have hnn : 0 ≤ τ (sqit Q (k + 1)) := by
        rw [sqit_succ_sa hQ k]; exact hτ.nonneg _
      have : τ (sqit P k * sqit Q k) ^ 2 ≤ τ (sqit Q (k + 1)) ^ 2 := by nlinarith
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq this hnn)

end
end UVLean

#print axioms UVLean.IsTrace.golden
