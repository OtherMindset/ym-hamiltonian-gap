/- Reply 15, job G: the finest and the first coarse torus satisfy the torus conditions (small `a`). -/
import LongTable.Module8b
import LongTable.Num8a

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt2
open UVLean.Stmt

theorem approx_congr {X : Type} [MeasurableSpace X] {η ν : Measure X} {S : Set X} {f f' : X → ℝ} {ε ε' : ℝ}
    (h : Approx η ν S f ε) (hf : ∀ x ∈ S, f x = f' x) (hε : ε ≤ ε') : Approx η ν S f' ε' := by
  intro A hA hAS
  obtain ⟨h1, h2⟩ := h A hA hAS
  have e : ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f' x)) ∂η = ∫⁻ x in A, ENNReal.ofReal (Real.exp (-f x)) ∂η :=
    setLIntegral_congr_fun hA (fun x hx => by rw [hf x (hAS hx)])
  rw [e]
  constructor
  · exact le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))) le_rfl) h1
  · exact le_trans h2 (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hε)) le_rfl)

theorem sqrt_range {l0 : ℝ} (hl : l0 ∈ Icc (1 : ℝ) 4) : 1 ≤ Real.sqrt l0 ∧ Real.sqrt l0 ≤ 2 := by
  constructor
  · rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hl.1
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [hl.2]⟩

theorem tau_mul {c l0 : ℝ} (hl : l0 ∈ Icc (1 : ℝ) 4) (j : ℕ) :
    (2 : ℝ) ^ j * tau c l0 j * Real.sqrt l0 = c := by
  have h0 : 0 < Real.sqrt l0 := lt_of_lt_of_le one_pos (sqrt_range hl).1
  unfold tau
  field_simp

theorem torus_head {c : ℝ} (hc : 0 < c) (L₀ M₀ : ℕ) (hL : 0 < L₀) (hM : 0 < M₀) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ → ∀ (θ : Bool) (tl : Chain.Tail) (hd : Chain.Head tl),
      HeadFor c l0 L₀ M₀ j θ hd →
      TorusOK (tau c l0 j) hd.N0 (Chain.n3 hd.L hd.Nt) (tl.m 0) ∧ TorusOK1 (tau c l0 j) (tl.m 0) := by
  have hn : 0 < 1 - (n1 : ℝ) - 26 * nn := by norm_num [n1, nn, eps]
  obtain ⟨a1, ha1, h1⟩ := Params.rpow_neg_ge (s := 1 - (n1 : ℝ) - 26 * nn) (M := 8 / c) hn
  have hP : 0 < 8 * c ^ 3 * (L₀ : ℝ) ^ 2 * M₀ := by positivity
  refine ⟨min (min a1 1) (1 / (8 * c ^ 3 * (L₀ : ℝ) ^ 2 * M₀)), by positivity, ?_⟩
  intro l0 hl j hj θ tl hd hH
  have hq := sqrt_range hl
  simp only [lt_min_iff] at hj
  obtain ⟨⟨hja1, hj1⟩, hjP⟩ := hj
  set a := tau c l0 j with hadef
  have ha : 0 < a := by
    rw [hadef]; unfold tau
    have : 0 < Real.sqrt l0 := lt_of_lt_of_le one_pos hq.1
    positivity
  have hT := tau_mul (c := c) hl j
  rw [← hadef] at hT
  set T : ℝ := (2 : ℝ) ^ j with hTdef
  have hT0 : 0 < T := by positivity
  have hTa1 : T * a ≤ c := by nlinarith [mul_pos hT0 ha]
  have hTa2 : c ≤ 2 * (T * a) := by nlinarith [mul_pos hT0 ha]
  have ht1 : θ.toNat ≤ 1 := by cases θ <;> simp
  have hp1 : T ≤ (2 : ℝ) ^ (j + θ.toNat) := by
    rw [hTdef]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp2 : (2 : ℝ) ^ (j + θ.toNat) ≤ 2 * T := by
    calc (2 : ℝ) ^ (j + θ.toNat) ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 2 * T := by rw [hTdef]; ring
  have hLr : (hd.L : ℝ) = 2 ^ (j + θ.toNat) * L₀ := by rw [hH.L_eq]; push_cast; ring
  have hNr : (hd.Nt : ℝ) = 2 ^ (j + θ.toNat) * M₀ := by rw [hH.Nt_eq]; push_cast; ring
  have hL1 : (1 : ℝ) ≤ L₀ := by exact_mod_cast hL
  have hM1 : (1 : ℝ) ≤ M₀ := by exact_mod_cast hM
  have hLge : T ≤ hd.L := by rw [hLr]; nlinarith
  have hNge : T ≤ hd.Nt := by rw [hNr]; nlinarith
  have hcells : (cells (Chain.n3 hd.L hd.Nt) : ℝ) ≤ 8 * T ^ 3 * (L₀ : ℝ) ^ 2 * M₀ := by
    have : cells (Chain.n3 hd.L hd.Nt) = hd.L * hd.L * hd.Nt := by simp [cells, Chain.n3]
    rw [this]; push_cast
    rw [hLr, hNr]
    have : (2 : ℝ) ^ (j + θ.toNat) ≤ 2 * T := hp2
    have h0 : 0 ≤ (2 : ℝ) ^ (j + θ.toNat) := by positivity
    calc (2 : ℝ) ^ (j + θ.toNat) * L₀ * (2 ^ (j + θ.toNat) * L₀) * (2 ^ (j + θ.toNat) * M₀)
        = ((2 : ℝ) ^ (j + θ.toNat)) ^ 3 * (L₀ : ℝ) ^ 2 * M₀ := by ring
      _ ≤ (2 * T) ^ 3 * (L₀ : ℝ) ^ 2 * M₀ := by gcongr
      _ = 8 * T ^ 3 * (L₀ : ℝ) ^ 2 * M₀ := by ring
  -- number of cells
  have hcellsOK : (cells (Chain.n3 hd.L hd.Nt) : ℝ) ≤ a ^ (-4 : ℤ) := by
    rw [zpow_neg, show ((4 : ℤ)) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, ← one_div,
      le_div_iff₀ (by positivity)]
    have h3 : (T * a) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by positivity) hTa1 3
    have hPa : 8 * c ^ 3 * (L₀ : ℝ) ^ 2 * M₀ * a ≤ 1 := by
      have := (le_div_iff₀ hP).1 (le_of_lt hjP)
      linarith
    calc (cells (Chain.n3 hd.L hd.Nt) : ℝ) * a ^ 4 ≤ 8 * T ^ 3 * (L₀ : ℝ) ^ 2 * M₀ * a ^ 4 := by gcongr
      _ = 8 * (T * a) ^ 3 * (L₀ : ℝ) ^ 2 * M₀ * a := by ring
      _ ≤ 8 * c ^ 3 * (L₀ : ℝ) ^ 2 * M₀ * a := by gcongr
      _ ≤ 1 := hPa
  -- sides
  have hN1 := Params.N1_le ha hj1
  have hN0 : (hd.N0 : ℝ) ≤ 4 * a ^ (-(n1 : ℝ)) := by
    rw [hH.N0_eq]; push_cast
    have hN1' : (Params.N1 a : ℝ) ≤ 2 * a ^ (-(n1 : ℝ)) := hN1
    have h0 : (0 : ℝ) ≤ Params.N1 a := Nat.cast_nonneg _
    cases θ <;> simp <;> linarith
  have hN0pos : 0 < hd.N0 := by
    rw [hH.N0_eq]; apply Nat.mul_pos; · cases θ <;> simp
    · exact Nat.two_pow_pos _
  have hy : 0 < a ^ (-(n1 : ℝ)) := Real.rpow_pos_of_pos ha _
  have hx : 0 < a ^ (-(26 * (nn : ℝ))) := Real.rpow_pos_of_pos ha _
  have hz := h1 a ha hja1
  have hzxy : a ^ (-(1 - (n1 : ℝ) - 26 * nn)) * a ^ (-(26 * (nn : ℝ))) * a ^ (-(n1 : ℝ)) = a⁻¹ := by
    rw [← Real.rpow_add ha, ← Real.rpow_add ha]
    rw [show -(1 - (n1 : ℝ) - 26 * nn) + -(26 * (nn : ℝ)) + -(n1 : ℝ) = -1 by ring, Real.rpow_neg_one]
  have hside : ∀ k, a ^ (-(26 * (nn : ℝ))) ≤ ((tl.m 0 k : ℕ) : ℝ) := by
    intro k
    have hk : ((Chain.n3 hd.L hd.Nt k : ℕ) : ℝ) = (hd.N0 : ℝ) * (tl.m 0 k : ℝ) := by
      have := hd.h0 k
      rw [this]; push_cast; ring
    have hn3 : T ≤ ((Chain.n3 hd.L hd.Nt k : ℕ) : ℝ) := by
      fin_cases k <;> simp [Chain.n3] <;> assumption
    have hm0 : 0 ≤ ((tl.m 0 k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hA : c ≤ ((tl.m 0 k : ℕ) : ℝ) * (8 * a ^ (-(n1 : ℝ)) * a) := by
      have h4 : T ≤ 4 * a ^ (-(n1 : ℝ)) * ((tl.m 0 k : ℕ) : ℝ) := by
        calc T ≤ _ := hn3
          _ = (hd.N0 : ℝ) * (tl.m 0 k : ℝ) := hk
          _ ≤ (4 * a ^ (-(n1 : ℝ))) * (tl.m 0 k : ℝ) := by gcongr
      nlinarith [mul_pos ha hy]
    -- 8 x y a ≤ c
    have hB : 8 * a ^ (-(26 * (nn : ℝ))) * a ^ (-(n1 : ℝ)) * a ≤ c := by
      have hc8 : 8 / c ≤ a ^ (-(1 - (n1 : ℝ) - 26 * nn)) := hz
      have hzpos : 0 < a ^ (-(1 - (n1 : ℝ) - 26 * nn)) := Real.rpow_pos_of_pos ha _
      have hone : a ^ (-(1 - (n1 : ℝ) - 26 * nn)) * (a ^ (-(26 * (nn : ℝ))) * a ^ (-(n1 : ℝ)) * a) = 1 := by
        have := hzxy
        calc _ = (a ^ (-(1 - (n1 : ℝ) - 26 * nn)) * a ^ (-(26 * (nn : ℝ))) * a ^ (-(n1 : ℝ))) * a := by ring
          _ = 1 := by rw [this]; field_simp
      have hxya : a ^ (-(26 * (nn : ℝ))) * a ^ (-(n1 : ℝ)) * a ≤ c / 8 := by
        have hpos : 0 < a ^ (-(26 * (nn : ℝ))) * a ^ (-(n1 : ℝ)) * a := by positivity
        have : 8 / c * (a ^ (-(26 * (nn : ℝ))) * a ^ (-(n1 : ℝ)) * a) ≤ 1 := by
          calc _ ≤ a ^ (-(1 - (n1 : ℝ) - 26 * nn)) * (a ^ (-(26 * (nn : ℝ))) * a ^ (-(n1 : ℝ)) * a) := by gcongr
            _ = 1 := hone
        rw [div_mul_eq_mul_div, div_le_iff₀ hc] at this
        linarith
      linarith
    by_contra hcon
    push_neg at hcon
    have hyapos : 0 < 8 * a ^ (-(n1 : ℝ)) * a := by positivity
    have : ((tl.m 0 k : ℕ) : ℝ) * (8 * a ^ (-(n1 : ℝ)) * a) < a ^ (-(26 * (nn : ℝ))) * (8 * a ^ (-(n1 : ℝ)) * a) :=
      mul_lt_mul_of_pos_right hcon hyapos
    nlinarith
  have hle : ∀ k, tl.m 0 k ≤ Chain.n3 hd.L hd.Nt k := fun k => by
    rw [hd.h0 k]; exact Nat.le_mul_of_pos_left _ hN0pos
  have hcm : cells (tl.m 0) ≤ cells (Chain.n3 hd.L hd.Nt) := by
    unfold cells; exact Nat.mul_le_mul (Nat.mul_le_mul (hle 0) (hle 1)) (hle 2)
  exact ⟨⟨hd.h0, hcellsOK, hside⟩, ⟨le_trans (by exact_mod_cast hcm) hcellsOK, hside⟩⟩

end Stmt2
end UVLean
