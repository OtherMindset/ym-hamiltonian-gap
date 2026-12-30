/- Reply 24, job B1, general `V`: the weighted bound for `H_V` when `V` is `t`-close to `1` near
the support (hypothesis `hgood`), with an explicit smallness condition `hsmall`. No `sorry`. -/
import LongTable.S11i4
import LongTable.S11h5

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

set_option maxHeartbeats 3000000 in
/-- **B1 for general `V`** (in a gauge in which `V` is `t`-close to `1`). -/
theorem B1_gen (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n' : Tor) (N : ℕ) [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N →
    ∀ (κ : ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ), KernelOK κ R m →
    ∀ (Wa : ℕ), 1 ≤ Wa → 24 * κ ^ 2 * R * Cov.cR R ≤ Wa → (∀ i, Wa + R + 1 ≤ n' i) →
    ∀ (M : ℝ), 0 ≤ M → (∀ I J d, |m I J d| ≤ M) →
    ∀ (V : Conf n' G) (t : ℝ), 0 ≤ t →
    ∀ (S : Finset (Cube.CS n' N)),
    (∀ l : Link n', isFree N l → (∀ c, c ∉ S → ¬ linkInClosedCell N c l) →
      ∀ e' ∈ Bx (R + 1), ∀ ν, Lg.dist1 (V (l.1 + dsp n' e', ν)) ≤ t) →
    8 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
      (432 * M * (Bx R).card * E.C * (t + 3 * R * t)) ^ 2 * (3 * (2 * ((R : ℝ) + 2) + 1) ^ 3) ^ 2 ≤ 1 / 2 →
    ∀ (x : Link n' → Lg.𝔤),
    (∀ l, ¬ isFree N l → x l = 0) → (∀ c, c ∉ S → ∀ l, linkInClosedCell N c l → x l = 0) →
    ∀ j : Link n' → Lg.𝔤,
    (∀ y : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → y l = 0) → (∀ c, c ∉ S → ∀ l, linkInClosedCell N c l → y l = 0) →
      Ext.Hb Lg R m V x y = ∑ l, inner ℝ (y l) (j l)) →
    ∀ W : ℝ, C0 * κ ^ 2 * Real.log (2 * N) ≤ W → ∀ w : Site n' → ℝ, Cube.WeightOK N W w →
    ∑ l : Link n', w l.1 ^ 2 * ‖x l‖ ^ 2 ≤
      4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) * ∑ l : Link n', w l.1 ^ 2 * ‖j l‖ ^ 2 := by
  obtain ⟨C0', hC0', hB⟩ := B1_Lie Lg E E3 hρ
  refine ⟨C0' + 8, by positivity, ?_⟩
  intro n' N _ _ hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' M hM0 hmM V t ht S hgood hsmall x hx1 hx2 j hH W hW w hw
  have hκ := hm.one_le
  have hN0 : 0 < N := by omega
  have hRN' : R ≤ N := (Nat.le_self_pow (by norm_num) R).trans hRN
  have hn4 : ∀ i, 4 * N ≤ n' i := fun i => (Nat.le_div_iff_mul_le hN0).mp (h4 i)
  have hR2 : ∀ i, R + 2 ≤ n' i / 2 := fun i => by have := hn4 i; omega
  have hL1 : 1 ≤ Real.log (2 * N) := Cube.log_ge_one hN2
  have hW8 : 8 ≤ W := by
    have : (C0' + 8) * κ ^ 2 * Real.log (2 * N) ≥ 8 := by
      have h1 : 1 ≤ κ ^ 2 := by nlinarith
      have h2 : 8 ≤ 8 * (κ ^ 2 * Real.log (2 * N)) := by nlinarith [mul_le_mul h1 hL1 (by norm_num) (by positivity)]
      nlinarith
    linarith
  have hWB : C0' * κ ^ 2 * Real.log (2 * N) ≤ W := by
    have : 0 ≤ 8 * κ ^ 2 * Real.log (2 * N) := by positivity
    nlinarith
  set A : Link n' → Prop := fun l => isFree N l ∧ ∀ c, c ∉ S → ¬ linkInClosedCell N c l with hA
  have hxA : ∀ l, x l ≠ 0 → A l := fun l hl =>
    ⟨by by_contra h; exact hl (hx1 l h), fun c hc hcl => hl (hx2 c hc l hcl)⟩
  have hyA : ∀ y : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → y l = 0) →
      (∀ c, c ∉ S → ∀ l, linkInClosedCell N c l → y l = 0) → ∀ l, y l ≠ 0 → A l := fun y h1 h2 l hl =>
    ⟨by by_contra h; exact hl (h1 l h), fun c hc hcl => hl (h2 c hc l hcl)⟩
  set δ := Ext.delta Lg R m V x A with hδ
  -- the equation at `V = 1`
  have hH1 : ∀ y : Link n' → Lg.𝔤, (∀ l, ¬ isFree N l → y l = 0) →
      (∀ c, c ∉ S → ∀ l, linkInClosedCell N c l → y l = 0) →
      Ext.Hb Lg R m (1 : Conf n' G) x y = ∑ l, inner ℝ (y l) (j l - δ l) := by
    intro y h1 h2
    have e1 := Ext.Hb_diff_eq Lg R m V x A y (hyA y h1 h2)
    have e2 := hH y h1 h2
    have : ∑ l, inner ℝ (y l) (j l - δ l) = ∑ l, inner ℝ (y l) (j l) - ∑ l, inner ℝ (y l) (δ l) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => inner_sub_right _ _ _
    rw [this, ← e1, e2]; ring
  have hBx := hB n' N hN2 hd h4 R hR hRN κ m hm Wa hWa1 hWa hn' S x hx1 hx2 (fun l => j l - δ l) hH1 W hWB w hw
  -- weighted bound for δ
  set K0 : ℝ := 432 * M * (Bx R).card * E.C * (t + 3 * R * t) with hK0
  have hK00 : 0 ≤ K0 := by
    have := E.C_ge
    positivity
  set c4 : ℝ := 3 * (2 * ((R : ℝ) + 2) + 1) ^ 3 with hc4
  have hc40 : 0 ≤ c4 := by positivity
  set Anear : Link n' → Finset (Link n') := fun e => Finset.univ.filter (fun l : Link n' => Cube.dst l.1 e.1 ≤ R + 2) with hAn
  have hδb : ∀ e, ‖δ e‖ ≤ K0 * ∑ l ∈ Anear e, ‖x l‖ := by
    intro e
    by_cases he : A e
    · refine Ext.norm_delta Lg R m V x A e _ (by positivity) fun b => ?_
      have := Ext.fl_bound Lg R m E M hmM V x A t ht hR2 hxA
        (fun l hl e' he' ν => hgood l hl.1 hl.2 e' he' ν) e he b
      exact this
    · have h0 : δ e = 0 := by simp only [hδ, Ext.delta, if_neg he]
      rw [h0, norm_zero]
      positivity
  have hc1 : ∀ e, ((Anear e).card : ℝ) ≤ c4 := fun e => by
    have h := Cube.card_near (Finset.univ : Finset (Site n' × Fin 3)) e.1 (R + 2)
    have hs : Anear e = (Finset.univ : Finset (Site n' × Fin 3)).filter (fun v => Cube.dst e.1 v.1 ≤ R + 2) := by
      ext l; simp [hAn, Cube.dst_symm]
    rw [hs]
    have : (((Finset.univ : Finset (Site n' × Fin 3)).filter (fun v => Cube.dst e.1 v.1 ≤ R + 2)).card : ℝ) ≤
        ((3 * (2 * (R + 2) + 1) ^ 3 : ℕ) : ℝ) := by exact_mod_cast h
    simpa [hc4] using this
  have hsymmA : ∀ e l, l ∈ Anear e → e ∈ Anear l := fun e l hl => by
    simp only [hAn, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    rwa [Cube.dst_symm]
  have hω : ∀ e, ∀ l ∈ Anear e, w e.1 ≤ 2 * w l.1 := fun e l hl => by
    have hd' : Cube.dst e.1 l.1 ≤ R + 2 := by
      have := (Finset.mem_filter.mp hl).2; rwa [Cube.dst_symm] at this
    exact (w_two' hw (by omega) hW8 e.1 l.1 (R + 2) (by omega) hd').1
  clear_value δ K0 c4 Anear
  have hnb := nbhd_sq Anear hsymmA (fun l => ‖x l‖) (fun l => w l.1) c4 hc1 hω (fun l => (hw.1 _).le) hc40
  have hδsum : ∑ e : Link n', w e.1 ^ 2 * ‖δ e‖ ^ 2 ≤ K0 ^ 2 * (4 * c4 ^ 2 * ∑ l : Link n', w l.1 ^ 2 * ‖x l‖ ^ 2) := by
    calc ∑ e : Link n', w e.1 ^ 2 * ‖δ e‖ ^ 2 ≤ ∑ e : Link n', K0 ^ 2 * (w e.1 ^ 2 * (∑ l ∈ Anear e, ‖x l‖) ^ 2) := by
          refine Finset.sum_le_sum fun e _ => ?_
          have h0 : 0 ≤ ‖δ e‖ := norm_nonneg _
          have h1 : ‖δ e‖ ^ 2 ≤ (K0 * ∑ l ∈ Anear e, ‖x l‖) ^ 2 := pow_le_pow_left₀ h0 (hδb e) 2
          have h2 : 0 ≤ w e.1 ^ 2 := sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left h1 h2]
      _ = K0 ^ 2 * ∑ e : Link n', w e.1 ^ 2 * (∑ l ∈ Anear e, ‖x l‖) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ K0 ^ 2 * (4 * c4 ^ 2 * ∑ l : Link n', w l.1 ^ 2 * ‖x l‖ ^ 2) := by
          have hnb' : ∑ e : Link n', w e.1 ^ 2 * (∑ l ∈ Anear e, ‖x l‖) ^ 2 ≤
              4 * c4 ^ 2 * ∑ l : Link n', w l.1 ^ 2 * ‖x l‖ ^ 2 := hnb
          exact mul_le_mul_of_nonneg_left hnb' (sq_nonneg _)
  -- split `j - δ`
  have hjd : ∑ l : Link n', w l.1 ^ 2 * ‖j l - δ l‖ ^ 2 ≤
      2 * ∑ l : Link n', w l.1 ^ 2 * ‖j l‖ ^ 2 + 2 * ∑ l : Link n', w l.1 ^ 2 * ‖δ l‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have h1 : ‖j l - δ l‖ ≤ ‖j l‖ + ‖δ l‖ := norm_sub_le _ _
    have h2 : ‖j l - δ l‖ ^ 2 ≤ 2 * ‖j l‖ ^ 2 + 2 * ‖δ l‖ ^ 2 := by
      nlinarith [norm_nonneg (j l), norm_nonneg (δ l), norm_nonneg (j l - δ l), sq_nonneg (‖j l‖ - ‖δ l‖)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (w l.1))]
  set X := ∑ l : Link n', w l.1 ^ 2 * ‖x l‖ ^ 2 with hX
  set J := ∑ l : Link n', w l.1 ^ 2 * ‖j l‖ ^ 2 with hJ
  set Cb : ℝ := 16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4 with hCb
  have hCb0 : 0 ≤ Cb := by
    have : 0 < Lg.ρ := by linarith
    positivity
  have hsm : 8 * Cb * K0 ^ 2 * c4 ^ 2 ≤ 1 / 2 := by
    have := hsmall
    simp only [hCb, hK0, hc4] at this ⊢
    linarith
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun l _ => by positivity
  have hJ0 : 0 ≤ J := Finset.sum_nonneg fun l _ => by positivity
  have h1 : X ≤ Cb * (2 * J + 2 * (K0 ^ 2 * (4 * c4 ^ 2 * X))) := by
    refine hBx.trans (mul_le_mul_of_nonneg_left (hjd.trans ?_) hCb0)
    have := hδsum
    linarith
  have h2 : Cb * (2 * (K0 ^ 2 * (4 * c4 ^ 2 * X))) = (8 * Cb * K0 ^ 2 * c4 ^ 2) * X := by ring
  nlinarith [mul_le_mul_of_nonneg_right hsm hX0]

end Blk
end Lat3
end UVLean
