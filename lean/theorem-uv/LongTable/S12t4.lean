/- Reply 29, `Num_sat`, part 1: "eventually" and "polylogarithmic" in `a`, and the size of `N = NN a`.  No `sorry`. -/
import LongTable.S12t3
import LongTable.Params

open scoped Classical

namespace UVLean
namespace NumSat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `a` is small enough: `log (1/a) ≥ L0` (and `0 < a < 1`) -/
def Ev (P : ℝ → Prop) : Prop := ∃ L0 : ℝ, ∀ a : ℝ, 0 < a → a < 1 → L0 ≤ Real.log (1 / a) → P a

theorem Ev.mono {P Q : ℝ → Prop} (h : Ev P) (hPQ : ∀ a, 0 < a → a < 1 → P a → Q a) : Ev Q := by
  obtain ⟨L0, h⟩ := h
  exact ⟨L0, fun a h0 h1 hl => hPQ a h0 h1 (h a h0 h1 hl)⟩

theorem Ev.and {P Q : ℝ → Prop} (hP : Ev P) (hQ : Ev Q) : Ev (fun a => P a ∧ Q a) := by
  obtain ⟨L1, h1⟩ := hP
  obtain ⟨L2, h2⟩ := hQ
  exact ⟨max L1 L2, fun a h0 h1' hl => ⟨h1 a h0 h1' (le_trans (le_max_left _ _) hl), h2 a h0 h1' (le_trans (le_max_right _ _) hl)⟩⟩

theorem Ev.of_all {P : ℝ → Prop} (h : ∀ a, 0 < a → a < 1 → P a) : Ev P := ⟨0, fun a h0 h1 _ => h a h0 h1⟩

theorem Ev.imp {P Q : ℝ → Prop} (h : Ev P) (hQ : Ev (fun a => P a → Q a)) : Ev Q := by
  have := h.and hQ
  exact this.mono (fun a _ _ ⟨hp, hq⟩ => hq hp)

/-- `L(a) = log (1/a)` is large when `a` is small -/
theorem Ev.large (L0 : ℝ) : Ev (fun a => L0 ≤ Real.log (1 / a)) := ⟨L0, fun a _ _ h => h⟩

/-- polylogarithmic in `1/a`: `|f a| ≤ a^{-δ}` for every `δ > 0` and `a` small -/
def PL (f : ℝ → ℝ) : Prop := ∀ δ : ℝ, 0 < δ → Ev (fun a => |f a| ≤ Real.exp (δ * Real.log (1 / a)))

theorem PL.const (c : ℝ) : PL (fun _ => c) := by
  intro δ hδ
  refine ⟨Real.log (|c| + 1) / δ, fun a h0 h1 hl => ?_⟩
  have h2 : Real.log (|c| + 1) ≤ δ * Real.log (1 / a) := by
    rw [div_le_iff₀ hδ] at hl; linarith
  calc |c| ≤ |c| + 1 := by linarith
    _ = Real.exp (Real.log (|c| + 1)) := (Real.exp_log (by positivity)).symm
    _ ≤ _ := Real.exp_le_exp.2 h2

theorem PL.of_le {f g : ℝ → ℝ} (hg : PL g) (h : Ev (fun a => |f a| ≤ |g a|)) : PL f := by
  intro δ hδ
  have := (hg δ hδ).and h
  exact this.mono (fun a _ _ ⟨h1, h2⟩ => h2.trans h1)

theorem PL.mul {f g : ℝ → ℝ} (hf : PL f) (hg : PL g) : PL (fun a => f a * g a) := by
  intro δ hδ
  have := (hf (δ / 2) (by linarith)).and (hg (δ / 2) (by linarith))
  refine this.mono (fun a _ _ ⟨h1, h2⟩ => ?_)
  rw [abs_mul]
  calc |f a| * |g a| ≤ Real.exp (δ / 2 * Real.log (1 / a)) * Real.exp (δ / 2 * Real.log (1 / a)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem exp_ge_two (δ : ℝ) (hδ : 0 < δ) : Ev (fun a => 2 ≤ Real.exp (δ * Real.log (1 / a))) := by
  refine ⟨Real.log 2 / δ, fun a h0 h1 hl => ?_⟩
  rw [div_le_iff₀ hδ] at hl
  calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

theorem PL.add {f g : ℝ → ℝ} (hf : PL f) (hg : PL g) : PL (fun a => f a + g a) := by
  intro δ hδ
  have h2 := exp_ge_two (δ / 2) (by linarith)
  have := ((hf (δ / 2) (by linarith)).and (hg (δ / 2) (by linarith))).and h2
  refine this.mono (fun a _ _ ⟨⟨h1, h3⟩, h4⟩ => ?_)
  calc |f a + g a| ≤ |f a| + |g a| := abs_add_le _ _
    _ ≤ 2 * Real.exp (δ / 2 * Real.log (1 / a)) := by linarith
    _ ≤ Real.exp (δ / 2 * Real.log (1 / a)) * Real.exp (δ / 2 * Real.log (1 / a)) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem PL.pow {f : ℝ → ℝ} (hf : PL f) (k : ℕ) : PL (fun a => f a ^ k) := by
  induction k with
  | zero => simpa using PL.const 1
  | succ k ih => simpa [pow_succ] using ih.mul hf

theorem PL.abs {f : ℝ → ℝ} (hf : PL f) : PL (fun a => |f a|) := fun δ hδ => (hf δ hδ).mono (fun a _ _ h => by simpa using h)

theorem PL.sum (l : List (ℝ → ℝ)) (h : ∀ f ∈ l, PL f) : PL (fun a => (l.map (fun f => f a)).sum) := by
  induction l with
  | nil => simpa using PL.const 0
  | cons f l ih =>
    have := (h f (by simp)).add (ih (fun g hg => h g (by simp [hg])))
    simpa using this

/-- `log (1/a)` itself is polylogarithmic -/
theorem PL.logInv : PL (fun a => Real.log (1 / a)) := by
  intro δ hδ
  have h2 : Ev (fun a => 2 / δ ≤ Real.exp (δ / 2 * Real.log (1 / a))) := by
    refine ⟨Real.log (2 / δ) * 2 / δ, fun a h0 h1 hl => ?_⟩
    have : Real.log (2 / δ) ≤ δ / 2 * Real.log (1 / a) := by
      rw [div_le_iff₀ hδ] at hl; linarith
    calc 2 / δ = Real.exp (Real.log (2 / δ)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.2 this
  have h3 := h2.and (Ev.large 0)
  refine h3.mono (fun a h0 h1 ⟨h2', hL⟩ => ?_)
  have hLn : 0 ≤ Real.log (1 / a) := hL
  rw [abs_of_nonneg hLn]
  have h4 : δ / 2 * Real.log (1 / a) + 1 ≤ Real.exp (δ / 2 * Real.log (1 / a)) := Real.add_one_le_exp _
  have h5 : Real.log (1 / a) ≤ 2 / δ * Real.exp (δ / 2 * Real.log (1 / a)) := by
    have : Real.log (1 / a) ≤ 2 / δ * (δ / 2 * Real.log (1 / a) + 1) := by
      field_simp; nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  calc Real.log (1 / a) ≤ 2 / δ * Real.exp (δ / 2 * Real.log (1 / a)) := h5
    _ ≤ Real.exp (δ / 2 * Real.log (1 / a)) * Real.exp (δ / 2 * Real.log (1 / a)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2' (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

open UVLean.Params in
theorem NN_bounds {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Real.exp ((nn : ℝ) * Real.log (1 / a)) ≤ (NN a : ℝ) ∧ (NN a : ℝ) ≤ 2 * Real.exp ((nn : ℝ) * Real.log (1 / a)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hell : ell a * Real.log 2 = Real.log (1 / a) := by
    unfold ell Real.logb; field_simp
  have hnn : (0 : ℝ) ≤ nn := by norm_num [nn, eps, n1]
  have hE : (2 : ℝ) ^ ((nn : ℝ) * ell a) = Real.exp ((nn : ℝ) * Real.log (1 / a)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; rw [← hell]; ring
  have hNN : (NN a : ℝ) = (2 : ℝ) ^ (rr a) := by unfold NN; push_cast; ring
  have h1 : (nn : ℝ) * ell a ≤ rr a := Nat.le_ceil _
  have h2 : (rr a : ℝ) < (nn : ℝ) * ell a + 1 := Nat.ceil_lt_add_one (by
    have := ell_pos ha ha1; positivity)
  constructor
  · rw [← hE, hNN, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  · rw [hNN, ← Real.rpow_natCast]
    calc (2 : ℝ) ^ (rr a : ℝ) ≤ (2 : ℝ) ^ ((nn : ℝ) * ell a + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2.le
      _ = 2 * Real.exp ((nn : ℝ) * Real.log (1 / a)) := by
        rw [Real.rpow_add (by norm_num), hE, Real.rpow_one]; ring

theorem nn_real : ((nn : ℚ) : ℝ) = 1 / 8000000000 := by rw [nn_val]; norm_num

/-- `N` is large for small `a` -/
theorem Ev.N_ge (c : ℝ) : Ev (fun a => c ≤ (UVLean.Params.NN a : ℝ)) := by
  refine ⟨Real.log (|c| + 1) * 8000000000, fun a h0 h1 hl => ?_⟩
  have := (NN_bounds h0 h1).1
  refine le_trans ?_ this
  calc c ≤ |c| + 1 := by linarith [le_abs_self c]
    _ = Real.exp (Real.log (|c| + 1)) := (Real.exp_log (by positivity)).symm
    _ ≤ _ := Real.exp_le_exp.2 (by rw [nn_real]; linarith)

/-- a polylogarithmic `Y ≥ 1`: `Y^500 ≤ N` for small `a` -/
theorem Ev.Y_pow {Y : ℝ → ℝ} (hY : PL Y) : Ev (fun a => |Y a| ^ 500 ≤ (UVLean.Params.NN a : ℝ)) := by
  have := hY ((nn : ℝ) / 500) (by rw [nn_real]; norm_num)
  refine this.mono (fun a h0 h1 h => ?_)
  calc |Y a| ^ 500 ≤ (Real.exp ((nn : ℝ) / 500 * Real.log (1 / a))) ^ 500 := pow_le_pow_left₀ (abs_nonneg _) h 500
    _ = Real.exp ((nn : ℝ) * Real.log (1 / a)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ _ := (NN_bounds h0 h1).1

end NumSat
end UVLean
