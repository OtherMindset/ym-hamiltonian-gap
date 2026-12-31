/- Reply 30, item 1: `IsPolylog` (a fixed power of `log (1/a)`) for the parameters of `Num_sat`.  No `sorry`. -/
import LongTable.S12t24
import LongTable.Poly8a

open scoped Classical
open Filter Topology

namespace UVLean
namespace NumSat
open Lat3 Blk UVLean.Params
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

/-- `|f a| ≤ (log (1/a))^d` for small `a`, with the same meaning as `Stmt.IsPolylog` -/
def IP (f : ℝ → ℝ) : Prop := ∃ d : ℕ, Ev (fun a => |f a| ≤ (Real.log (1 / a)) ^ d)

theorem Ev_of_eventually {P : ℝ → Prop} (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), P a) : Ev P := by
  obtain ⟨a0, ha0, hh⟩ := Poly.exists_a0 h
  refine ⟨Real.log (1 / a0) + 1, fun a ha ha1 hL => hh a ha ?_⟩
  have h1 : Real.log (1 / a0) < Real.log (1 / a) := by linarith
  have := (Real.log_lt_log_iff (by positivity) (by positivity)).mp h1
  rw [div_lt_div_iff₀ ha0 ha] at this
  linarith

theorem eventually_of_Ev {P : ℝ → Prop} (h : Ev P) : ∀ᶠ a in 𝓝[>] (0 : ℝ), P a := by
  obtain ⟨a0, ha0, hh⟩ := Ev_to_a0 h
  have : Set.Ioo (0:ℝ) a0 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT ha0
  filter_upwards [this] with a ha using hh a ha.1 ha.2

theorem isPolylog_iff {f : ℝ → ℝ} : Stmt.IsPolylog f ↔ IP f := by
  constructor
  · rintro ⟨d, hd⟩; exact ⟨d, Ev_of_eventually hd⟩
  · rintro ⟨d, hd⟩; exact ⟨d, eventually_of_Ev hd⟩

theorem IP.mono {f g : ℝ → ℝ} (hg : IP g) (h : Ev (fun a => |f a| ≤ |g a|)) : IP f := by
  obtain ⟨d, hd⟩ := hg
  exact ⟨d, (hd.and h).mono (fun a _ _ ⟨h1, h2⟩ => h2.trans h1)⟩

theorem IP.abs {f : ℝ → ℝ} (hf : IP f) : IP (fun a => |f a|) :=
  hf.mono (Ev.of_all (fun a _ _ => by simp))

theorem IP.const (c : ℝ) : IP (fun _ => c) := by
  refine ⟨1, (Ev.large (|c|)).mono (fun a _ _ h => ?_)⟩
  simpa using h

theorem IP.logInv : IP (fun a => Real.log (1 / a)) := by
  refine ⟨1, (Ev.large 0).mono (fun a _ _ h => ?_)⟩
  rw [abs_of_nonneg h]; simp

theorem IP.add {f g : ℝ → ℝ} (hf : IP f) (hg : IP g) : IP (fun a => f a + g a) := by
  obtain ⟨d1, h1⟩ := hf
  obtain ⟨d2, h2⟩ := hg
  refine ⟨max d1 d2 + 1, ((h1.and h2).and (Ev.large 2)).mono (fun a _ _ ⟨⟨e1, e2⟩, hL⟩ => ?_)⟩
  have hL1 : (1:ℝ) ≤ Real.log (1 / a) := by linarith
  have a1 : (Real.log (1 / a)) ^ d1 ≤ (Real.log (1 / a)) ^ (max d1 d2) := pow_le_pow_right₀ hL1 (le_max_left _ _)
  have a2 : (Real.log (1 / a)) ^ d2 ≤ (Real.log (1 / a)) ^ (max d1 d2) := pow_le_pow_right₀ hL1 (le_max_right _ _)
  have a3 : (Real.log (1 / a)) ^ (max d1 d2 + 1) = (Real.log (1 / a)) ^ (max d1 d2) * Real.log (1 / a) := pow_succ _ _
  have a4 : 0 ≤ (Real.log (1 / a)) ^ (max d1 d2) := by positivity
  calc |f a + g a| ≤ |f a| + |g a| := abs_add_le _ _
    _ ≤ 2 * (Real.log (1 / a)) ^ (max d1 d2) := by linarith
    _ ≤ (Real.log (1 / a)) ^ (max d1 d2 + 1) := by rw [a3]; nlinarith

theorem IP.mul {f g : ℝ → ℝ} (hf : IP f) (hg : IP g) : IP (fun a => f a * g a) := by
  obtain ⟨d1, h1⟩ := hf
  obtain ⟨d2, h2⟩ := hg
  refine ⟨d1 + d2, (h1.and h2).mono (fun a _ _ ⟨e1, e2⟩ => ?_)⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul e1 e2 (abs_nonneg _) (le_trans (abs_nonneg _) e1)

theorem IP.pow {f : ℝ → ℝ} (hf : IP f) (k : ℕ) : IP (fun a => f a ^ k) := by
  obtain ⟨d, h⟩ := hf
  refine ⟨d * k, h.mono (fun a _ _ e => ?_)⟩
  rw [abs_pow, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) e k

theorem IP.sqrt {f : ℝ → ℝ} (hf : IP f) : IP (fun a => Real.sqrt (f a)) := by
  refine ((hf.abs).add (IP.const 1)).mono (Ev.of_all (fun a _ _ => ?_))
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have : Real.sqrt (f a) ≤ |f a| + 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg (f a), le_abs_self (f a)]
  exact this.trans (le_abs_self _)

theorem IP.natcast {x : ℝ → ℕ} {g : ℝ → ℝ} (hg : IP g) (h : ∀ a, 0 < a → a < 1 → (x a : ℝ) ≤ g a) :
    IP (fun a => (x a : ℝ)) :=
  hg.mono (Ev.of_all (fun a ha ha1 => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact (h a ha ha1).trans (le_abs_self _)))

/-- `IP` implies `PL` -/
theorem IP.toPL {f : ℝ → ℝ} (hf : IP f) : PL f := by
  intro δ hδ
  have hs : Stmt.IsPolylog f := isPolylog_iff.mpr hf
  have := Ev_of_eventually (Poly.polylog_le hs hδ)
  refine this.mono (fun a ha ha1 h => ?_)
  have e : a ^ (-δ) = Real.exp (δ * Real.log (1 / a)) := by
    rw [Real.rpow_def_of_pos ha, one_div, Real.log_inv]; congr 1; ring
  rwa [e] at h

theorem PL_to_IP_log2N : IP (fun a => Real.log (2 * (NN a : ℝ))) := by
  refine (IP.add (IP.const 2) IP.logInv).mono (Ev.of_all (fun a ha ha1 => ?_))
  have hn : 0 ≤ Real.log (2 * (NN a : ℝ)) := by
    apply Real.log_nonneg
    have := (NN_bounds ha ha1).1
    have h1 : (1:ℝ) ≤ Real.exp ((nn : ℝ) * Real.log (1 / a)) := by
      apply Real.one_le_exp
      have : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
      rw [nn_real]; positivity
    linarith
  have hL : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  have hb := (NN_bounds ha ha1).2
  have hE : 0 < Real.exp ((nn : ℝ) * Real.log (1 / a)) := Real.exp_pos _
  have hpos : 0 < 2 * (NN a : ℝ) := by
    have := (NN_bounds ha ha1).1; linarith
  have h4 : 2 * (NN a : ℝ) ≤ 4 * Real.exp ((nn : ℝ) * Real.log (1 / a)) := by linarith
  have hle : Real.log (2 * (NN a : ℝ)) ≤ 2 + Real.log (1 / a) := by
    calc Real.log (2 * (NN a : ℝ)) ≤ Real.log (4 * Real.exp ((nn : ℝ) * Real.log (1 / a))) := Real.log_le_log hpos h4
      _ = Real.log 4 + (nn : ℝ) * Real.log (1 / a) := by rw [Real.log_mul (by norm_num) hE.ne', Real.log_exp]
      _ ≤ 2 + Real.log (1 / a) := by
        have h1 : Real.log 4 ≤ 2 := by
          have : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          rw [this]; have := Real.log_two_lt_d9; linarith
        have h2 : (nn : ℝ) * Real.log (1 / a) ≤ Real.log (1 / a) := by
          rw [nn_real]; nlinarith
        linarith
  rw [abs_of_nonneg hn]
  exact hle.trans (le_abs_self _)

theorem IP_Whf {c : ℝ} {κ : ℝ → ℝ} (hκ : IP κ) : IP (Whf c κ) :=
  IP.mul (IP.const c) (IP.mul (IP.pow hκ 2) PL_to_IP_log2N)

theorem IP_Wf {κ : ℝ → ℝ} {R : ℝ → ℕ} (hκ : IP κ) (hR : IP (fun a => (R a : ℝ))) :
    IP (fun a => (Wf κ R a : ℝ)) := by
  have hg : IP (fun a => 24 * κ a ^ 2 * (R a : ℝ) * (3 * (2 * (R a : ℝ) + 1) ^ 3) + 2) := by
    have h1 : IP (fun a => 24 * κ a ^ 2 * (R a : ℝ)) := IP.mul (IP.mul (IP.const 24) (IP.pow hκ 2)) hR
    have h2 : IP (fun a => 3 * (2 * (R a : ℝ) + 1) ^ 3) :=
      IP.mul (IP.const 3) (IP.pow (IP.add (IP.mul (IP.const 2) hR) (IP.const 1)) 3)
    exact IP.add (IP.mul h1 h2) (IP.const 2)
  refine IP.natcast hg (fun a ha ha1 => ?_)
  unfold Wf Cov.cR
  have h0 : 0 ≤ 24 * κ a ^ 2 * (R a : ℝ) * (3 * (2 * (R a : ℝ) + 1) ^ 3) := by positivity
  have := Nat.ceil_lt_add_one h0
  push_cast
  linarith

theorem IP_rf {K0 : ℕ} {Wh : ℝ → ℝ} (hW : IP Wh) (hW0 : ∀ a, 0 < a → a < 1 → 0 ≤ Wh a) :
    IP (fun a => (rf K0 Wh a : ℝ)) := by
  have hg : IP (fun a => ((K0 : ℝ) + 1000) * Wh a * Real.log (1 / a) + 6) :=
    IP.add (IP.mul (IP.mul (IP.const _) hW) IP.logInv) (IP.const 6)
  refine IP.natcast hg (fun a ha ha1 => ?_)
  unfold rf
  have hL : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
  have h0 : 0 ≤ ((K0 : ℝ) + 1000) * Wh a * Real.log (1 / a) := by
    have := hW0 a ha ha1; positivity
  have := Nat.ceil_lt_add_one h0
  push_cast
  linarith

theorem IP_varrho {k0 : ℕ} {r : ℝ → ℕ} (hr : IP (fun a => (r a : ℝ))) :
    IP (fun a => (varrho k0 (r a) : ℝ)) := by
  have : IP (fun a => (k0 : ℝ) * (2 * (r a : ℝ) + 4) + 3 * (r a : ℝ) + 12) :=
    IP.add (IP.add (IP.mul (IP.const _) (IP.add (IP.mul (IP.const 2) hr) (IP.const 4))) (IP.mul (IP.const 3) hr)) (IP.const 12)
  refine IP.natcast this (fun a _ _ => le_of_eq ?_)
  unfold varrho; push_cast; ring

theorem IP_Hmain {dm : ℕ} {κ Wh Bh : ℝ → ℝ} (hκ : IP κ) (hW : IP Wh) (hB : IP Bh) :
    IP (fun a => Hmain dm (κ a) (Wh a) (Bh a)) := by
  unfold Hmain
  have h1 : IP (fun a => 4 * (dm : ℝ) * 810000 * (2 * κ a) ^ 4 * Wh a ^ 3 * Bh a ^ 2) :=
    IP.mul (IP.mul (IP.mul (IP.const _) (IP.pow (IP.mul (IP.const 2) hκ) 4)) (IP.pow hW 3)) (IP.pow hB 2)
  exact IP.add (IP.add h1 (IP.const _)) (IP.const 2)

theorem IP_pmin {dm K0 : ℕ} {κ Wh Bh : ℝ → ℝ} (hκ : IP κ) (hW : IP Wh) (hB : IP Bh) :
    IP (pminf dm K0 κ Wh Bh) := by
  unfold pminf
  have h1 := IP.sqrt (IP_Hmain (dm := dm) hκ hW hB)
  have h2 : IP (fun a => κ a * ((dm : ℝ) + 1) * ((K0 : ℝ) + 105) * Real.log (1 / a)) :=
    IP.mul (IP.mul (IP.mul hκ (IP.const _)) (IP.const _)) IP.logInv
  have h3 := IP.sqrt h2
  exact IP.add (IP.add (IP.mul (IP.const 4) h1) (IP.mul (IP.const 8) h3)) (IP.const 2)

theorem pmin_exists_IP (K0 dm : ℕ) (c0 c0' c1 : ℝ) (hc0 : 0 < c0) (hc0' : 0 < c0') (hc1 : 0 < c1)
    (κ pp : ℝ → ℝ) (hκ : Stmt.IsPolylog κ) (hpp : Stmt.IsPolylog pp) :
    ∃ p : ℝ → ℝ, Stmt.IsPolylog p ∧ PL p ∧ ∀ a, 0 < a → a < 1 →
      pminf dm K0 κ (Whf (1 + c0 + c0' + c1) κ) (fun a => pp a + 1) a ≤ p a := by
  have hκ' := isPolylog_iff.mp hκ
  have hpp' := isPolylog_iff.mp hpp
  have h : IP (pminf dm K0 κ (Whf (1 + c0 + c0' + c1) κ) (fun a => pp a + 1)) :=
    IP_pmin hκ' (IP_Whf hκ') (IP.add hpp' (IP.const 1))
  exact ⟨_, isPolylog_iff.mpr h, h.toPL, fun a _ _ => le_rfl⟩

end NumSat
end UVLean
