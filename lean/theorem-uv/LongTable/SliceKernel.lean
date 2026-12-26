/- Slice independence, generic kernel part: order on kernels, the L¹ norm `Nn`, and the telescoping
   bound for `tr(E^m) - tr(F^m)`. -/
import LongTable.ZGeneric

open MeasureTheory

namespace UVLean
namespace Ker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The `L¹` norm of a kernel. -/
def Nn (a : Ker μ) : ℝ := ∫ U, ∫ V, |a.ev (U, V)| ∂μ ∂μ

theorem Nn_nonneg (a : Ker μ) : 0 ≤ Nn a :=
  integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _

theorem cont_abs_int (a : Ker μ) : Continuous (fun U => ∫ V, |a.ev (U, V)| ∂μ) :=
  cont_param μ (fun U V => |a.ev (U, V)|) (continuous_abs.comp a.continuous_ev)

/-- A trace against a bounded nonnegative kernel. -/
theorem abs_tr_mul_le (D G : Ker μ) {K : ℝ} (hK0 : 0 ≤ K) (h0 : ∀ p, 0 ≤ G.ev p) (hK : ∀ p, G.ev p ≤ K) :
    |tr μ (D * G)| ≤ K * Nn D := by
  rw [tr_mul]
  have hc : Continuous (fun p : X × X => D.ev (p.1, p.2) * G.ev (p.2, p.1)) :=
    (D.continuous_ev.comp (by fun_prop)).mul (G.continuous_ev.comp (by fun_prop))
  have hc1 : Continuous (fun u => ∫ w, D.ev (u, w) * G.ev (w, u) ∂μ) :=
    cont_param μ (fun u w => D.ev (u, w) * G.ev (w, u)) hc
  have hpt : ∀ u, |∫ w, D.ev (u, w) * G.ev (w, u) ∂μ| ≤ K * ∫ w, |D.ev (u, w)| ∂μ := by
    intro u
    have hcw : Continuous (fun w => D.ev (u, w) * G.ev (w, u)) :=
      (D.continuous_ev.comp (by fun_prop)).mul (G.continuous_ev.comp (by fun_prop))
    calc |∫ w, D.ev (u, w) * G.ev (w, u) ∂μ| ≤ ∫ w, |D.ev (u, w) * G.ev (w, u)| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ w, K * |D.ev (u, w)| ∂μ := by
          refine integral_mono (integrable_of_cont (continuous_abs.comp hcw))
            (integrable_of_cont (continuous_const.mul (continuous_abs.comp
              (D.continuous_ev.comp (by fun_prop))))) fun w => ?_
          rw [abs_mul, abs_of_nonneg (h0 _)]
          nlinarith [abs_nonneg (D.ev (u, w)), h0 (w, u), hK (w, u)]
      _ = K * ∫ w, |D.ev (u, w)| ∂μ := integral_const_mul _ _
  calc |∫ u, ∫ w, D.ev (u, w) * G.ev (w, u) ∂μ ∂μ|
      ≤ ∫ u, |∫ w, D.ev (u, w) * G.ev (w, u) ∂μ| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ u, K * ∫ w, |D.ev (u, w)| ∂μ ∂μ :=
        integral_mono (integrable_of_cont (continuous_abs.comp hc1))
          (integrable_of_cont (continuous_const.mul (cont_abs_int D))) hpt
    _ = K * Nn D := integral_const_mul _ _

/-- Pointwise order on kernels. -/
def kle (a b : Ker μ) : Prop := ∀ p, a.ev p ≤ b.ev p
def knn (a : Ker μ) : Prop := ∀ p, 0 ≤ a.ev p

theorem mul_mono {a a' b b' : Ker μ} (ha0 : knn a) (hb0 : knn b) (ha : kle a a') (hb : kle b b') :
    kle (a * b) (a' * b') := by
  intro p
  simp only [ev_mul]
  refine integral_mono (int_ab a b _ _) (int_ab a' b' _ _) fun w => ?_
  exact mul_le_mul (ha _) (hb _) (hb0 _) ((ha0 _).trans (ha _))

theorem mul_nn {a b : Ker μ} (ha : knn a) (hb : knn b) : knn (a * b) := by
  intro p
  simp only [ev_mul]
  exact integral_nonneg fun w => mul_nonneg (ha _) (hb _)

theorem pw_nn {a : Ker μ} (ha : knn a) : ∀ n, knn (pw a n)
  | 0 => ha
  | n + 1 => mul_nn ha (pw_nn ha n)

theorem pw_mono {a a' : Ker μ} (ha0 : knn a) (ha : kle a a') : ∀ n, kle (pw a n) (pw a' n)
  | 0 => ha
  | n + 1 => mul_mono ha0 (pw_nn ha0 n) ha (pw_mono ha0 ha n)

theorem trace_diff (E F Y : Ker μ) (hE0 : knn E) (hF0 : knn F) (hEY : kle E Y) (hFY : kle F Y) :
    ∀ (n u : ℕ) (B : Ker μ), knn B → kle B (pw Y u) → ∀ K : ℝ, 0 ≤ K →
      (∀ p, (pw Y (n + u)).ev p ≤ K) →
      |tr μ (pw E n * B) - tr μ (pw F n * B)| ≤ (n + 1) * K * Nn (E - F) := by
  intro n
  induction n with
  | zero =>
    intro u B hB0 hB K hK0 hK
    have h1 : tr μ (pw E 0 * B) - tr μ (pw F 0 * B) = tr μ ((E - F) * B) := by
      show tr μ (E * B) - tr μ (F * B) = _
      rw [sub_mul, map_sub]
    rw [h1]
    have := abs_tr_mul_le (E - F) B hK0 hB0 (fun p => (hB p).trans (by simpa using hK p))
    simpa using this
  | succ n ih =>
    intro u B hB0 hB K hK0 hK
    have hFnn : knn (F * B) := mul_nn hF0 hB0
    -- split
    have hsplit : tr μ (pw E (n + 1) * B) - tr μ (pw F (n + 1) * B)
        = tr μ ((E - F) * (pw E n * B)) +
          (tr μ (pw E n * (B * F)) - tr μ (pw F n * (B * F))) := by
      have e1 : pw E (n + 1) * B = E * (pw E n * B) := by
        show (E * pw E n) * B = _; rw [mul_assoc]
      have e2 : pw F (n + 1) * B = F * (pw F n * B) := by
        show (F * pw F n) * B = _; rw [mul_assoc]
      have e3 : tr μ (F * (pw E n * B)) = tr μ (pw E n * (B * F)) := by
        rw [tr_cyc, mul_assoc]
      have e4 : tr μ (F * (pw F n * B)) = tr μ (pw F n * (B * F)) := by
        rw [tr_cyc, mul_assoc]
      rw [e1, e2, sub_mul, map_sub, e3, e4]
      ring
    rw [hsplit]
    have hM0 : knn (pw E n * B) := mul_nn (pw_nn hE0 n) hB0
    have hMY : kle (pw E n * B) (pw Y (n + 1 + u)) := by
      have := mul_mono (pw_nn hE0 n) hB0 (pw_mono hE0 hEY n) hB
      have e := pw_add Y n u
      intro p
      have h2 := this p
      rw [e] at h2
      have : n + u + 1 = n + 1 + u := by omega
      rwa [this] at h2
    have h1 := abs_tr_mul_le (E - F) (pw E n * B) hK0 hM0 (fun p => (hMY p).trans (hK p))
    have hBF0 : knn (B * F) := mul_nn hB0 hF0
    have hBF : kle (B * F) (pw Y (u + 1)) := by
      have := mul_mono hB0 hF0 hB hFY
      intro p
      have h2 := this p
      have e : pw Y u * Y = pw Y (u + 1) := by
        have := pw_add Y u 0
        simpa [pw] using this
      rw [e] at h2
      exact h2
    have h2 := ih (u + 1) (B * F) hBF0 hBF K hK0 (by
      have : n + (u + 1) = n + 1 + u := by omega
      rw [this]; exact hK)
    calc _ ≤ |tr μ ((E - F) * (pw E n * B))| +
          |tr μ (pw E n * (B * F)) - tr μ (pw F n * (B * F))| := abs_add_le _ _
      _ ≤ K * Nn (E - F) + (n + 1) * K * Nn (E - F) := add_le_add h1 h2
      _ = ((n + 1 : ℕ) + 1) * K * Nn (E - F) := by push_cast; ring

/-- `tr E^{n+2} - tr F^{n+2}`. -/
theorem trace_diff_final (E F Y : Ker μ) (hE0 : knn E) (hF0 : knn F) (hEY : kle E Y) (hFY : kle F Y)
    (n : ℕ) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ p, (pw Y n).ev p ≤ K) :
    |tr μ (pw E (n + 1)) - tr μ (pw F (n + 1))| ≤ (n + 2) * K * Nn (E - F) := by
  have e1 : pw E (n + 1) = pw E n * E := by
    have := pw_add E n 0
    simpa [pw] using this.symm
  have e2 : pw F (n + 1) = pw F n * F := by
    have := pw_add F n 0
    simpa [pw] using this.symm
  have hsplit : tr μ (pw E (n + 1)) - tr μ (pw F (n + 1))
      = tr μ (pw E n * (E - F)) + (tr μ (pw E n * F) - tr μ (pw F n * F)) := by
    rw [e1, e2, mul_sub, map_sub]; ring
  rw [hsplit]
  have hn0 : knn (pw E n) := pw_nn hE0 n
  have hnY : kle (pw E n) (pw Y n) := pw_mono hE0 hEY n
  have h1 : |tr μ (pw E n * (E - F))| ≤ K * Nn (E - F) := by
    rw [tr_cyc]
    exact abs_tr_mul_le (E - F) (pw E n) hK0 hn0 (fun p => (hnY p).trans (hK p))
  have h2 := trace_diff E F Y hE0 hF0 hEY hFY n 0 F hF0 (by
      intro p
      have e : pw Y 0 = Y := rfl
      rw [e]; exact hFY p) K hK0 (by simpa using hK)
  calc _ ≤ |tr μ (pw E n * (E - F))| + |tr μ (pw E n * F) - tr μ (pw F n * F)| := abs_add_le _ _
    _ ≤ K * Nn (E - F) + (n + 1) * K * Nn (E - F) := add_le_add h1 h2
    _ = (n + 2) * K * Nn (E - F) := by ring

end
end Ker
end UVLean
