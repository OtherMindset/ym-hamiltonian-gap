/- Reply 24, B2 (gradient of `x♭`): `|(H_V x♭ + ℓ_V)_e| ≤ … e^{-(r₀-1)/W}` for the glued field `x♭_e = x^{(c(e))}_e`.
No `sorry`. -/
import LongTable.S11o1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem cdc_self {n' : Tor} (N : ℕ) [∀ i, NeZero (n' i / N)] (c : Cube.CS n' N) : Cube.cdc c c = 0 := by
  unfold Cube.cdc
  simp [Cube.cd]

theorem B2_grad (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n' : Tor) (N : ℕ) [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N → R + 2 ≤ N →
    (∀ i, R + 2 ≤ n' i / 2) →
    ∀ (κ : ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ), KernelOK κ R m →
    ∀ (Wa : ℕ), 1 ≤ Wa → 24 * κ ^ 2 * R * Cov.cR R ≤ Wa → (∀ i, Wa + R + 1 ≤ n' i) →
    ∀ (M : ℝ), 0 ≤ M → (∀ I J d, |m I J d| ≤ M) →
    ∀ (V : Conf n' G) (hh : Cube.CS n' N → Site n' → G) (t : ℝ), 0 ≤ t →
    ∀ (r0 : ℕ), 3 ≤ r0 →
    (∀ c : Cube.CS n' N, ∀ l : Link n', isFree N l → (∀ u, u ∉ Ball N r0 c → ¬ linkInClosedCell N u l) →
      ∀ e' ∈ Bx (R + 1), ∀ ν, Lg.dist1 (gact (hh c) V (l.1 + dsp n' e', ν)) ≤ t) →
    8 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
        (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
      (432 * M * (Bx R).card * E.C * (t + 3 * R * t)) ^ 2 * (3 * (2 * ((R : ℝ) + 2) + 1) ^ 3) ^ 2 ≤ 1 / 2 →
    ∀ (g : ℝ) (Cup : ℝ), 0 ≤ Cup →
    (∀ y, 0 ≤ Ext.Hb Lg R m V y y) → (∀ y, Ext.Hb Lg R m V y y ≤ Cup * ∑ l, ‖y l‖ ^ 2) →
    ∀ (X : Cube.CS n' N → Link n' → Lg.𝔤), (∀ c, DirStat Lg R m g V N (Ball N (r0 + 2) c) (X c)) →
    ∀ (Bn : ℝ), (∀ c, ∑ l, ‖X c l‖ ^ 2 ≤ Bn) →
    ∀ (cc : Link n' → Cube.CS n' N), (∀ e, linkInClosedCell N (cc e) e) →
    (∀ e e' : Link n', Cube.dst e.1 e'.1 ≤ R + 2 → Cube.cdc (cc e') (cc e) ≤ 1) →
    ∀ W : ℝ, 0 < W → C0 * κ ^ 2 * Real.log (2 * N) ≤ W →
    ∀ (e : Link n'), isFree N e → ∀ b : Lg.𝔤,
    |Ext.Hb Lg R m V (fun l => X (cc l) l) (Pi.single e b) + Ext.lb Lg R m g V (Pi.single e b)| ≤
      Cup * Real.sqrt (3 * (2 * ((R : ℝ) + 2) + 1) ^ 3 *
        (4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
          (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
        (Real.exp (2 * 2 / W) * Real.exp (-2 * ((r0 : ℝ) - 1) / W)) * (Cup ^ 2 * (4 * Bn)))) * ‖b‖ := by
  obtain ⟨C0, hC0, hB⟩ := B2_cell Lg E E3 hρ
  refine ⟨C0, hC0, ?_⟩
  intro n' N _ _ hN2 hd h4 R hR hRN hRN2 hn2 κ m hm Wa hWa1 hWa hn' M hM0 hmM V hh t ht r0 hr0 hgood hsmall
    g Cup hCup hP hUp X hX Bn hBn cc hcc1 hcc2 W hWpos hW e he b
  have hN : 0 < N := by omega
  have hρ0 : 0 < Lg.ρ := lt_of_lt_of_le one_pos hρ
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set KK : ℝ := 4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
          (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) *
        (Real.exp (2 * 2 / W) * Real.exp (-2 * ((r0 : ℝ) - 1) / W)) * (Cup ^ 2 * (4 * Bn)) with hKK
  have hBn0 : 0 ≤ Bn := le_trans (Finset.sum_nonneg fun _ _ => by positivity) (hBn (cc e))
  have hKK0 : 0 ≤ KK := by positivity
  -- y = single e b lies in 𝓧 of the ball around cc e
  have hy1 : ∀ l, ¬ isFree N l → (Pi.single e b : Link n' → Lg.𝔤) l = 0 := fun l hl => by
    have : l ≠ e := fun h => hl (h ▸ he)
    simp [Pi.single_apply, this]
  have hy2 : ∀ v, v ∉ Ball N (r0 + 2) (cc e) → ∀ l, linkInClosedCell N v l →
      (Pi.single e b : Link n' → Lg.𝔤) l = 0 := by
    intro v hv l hvl
    by_cases hle : l = e
    · subst hle
      exfalso
      rw [mem_Ball] at hv
      have h1 := cell_far N hN hd v (cc l) l hvl
      have h2 := cell_near N hN hd h4 (cc l) (cc l) (by rw [cdc_self]; omega) l (hcc1 l)
      have : N * Cube.cdc v (cc l) ≤ 3 * N := by omega
      have : Cube.cdc v (cc l) ≤ 3 := by
        by_contra hcon; push Not at hcon
        have : 4 * N ≤ N * Cube.cdc v (cc l) := by rw [mul_comm N]; exact Nat.mul_le_mul_right N hcon
        omega
      omega
    · simp [Pi.single_apply, hle]
  have hstat := (hX (cc e)).2 _ ⟨hy1, hy2⟩
  refine grad_local Lg R m V hP Cup hCup hUp hn2 (fun l => X (cc l) l) (X (cc e)) g e b hstat KK
    ?_ (3 * (2 * ((R : ℝ) + 2) + 1) ^ 3) ?_ hKK0 |>.trans (le_of_eq (by rw [hKK]))
  · intro e' he'
    have hnear := hcc2 e e' (by rw [Cube.dst_symm] at he'; rw [Cube.dst_symm]; exact he')
    have hpair := hB n' N hN2 hd h4 R hR hRN hRN2 hn2 κ m hm Wa hWa1 hWa hn' M hM0 hmM V (hh (cc e)) t ht r0 hr0 (cc e) (cc e')
      (by rw [Cube.cdc_symm]; omega) (hgood (cc e)) hsmall g Cup hCup hP hUp (X (cc e)) (X (cc e')) (hX _) (hX _)
      W hWpos hW (cc e') hnear e' (hcc1 e')
    have hsum : ∑ l, ‖(X (cc e) - X (cc e')) l‖ ^ 2 ≤ 4 * Bn := by
      have : ∀ l, ‖(X (cc e) - X (cc e')) l‖ ^ 2 ≤ 2 * ‖X (cc e) l‖ ^ 2 + 2 * ‖X (cc e') l‖ ^ 2 := fun l => by
        have h1 := norm_sub_le (X (cc e) l) (X (cc e') l)
        simp only [Pi.sub_apply]
        have h2 : ‖X (cc e) l - X (cc e') l‖ ^ 2 ≤ (‖X (cc e) l‖ + ‖X (cc e') l‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖X (cc e) l‖ - ‖X (cc e') l‖)]
      calc _ ≤ ∑ l, (2 * ‖X (cc e) l‖ ^ 2 + 2 * ‖X (cc e') l‖ ^ 2) := Finset.sum_le_sum fun l _ => this l
        _ = 2 * ∑ l, ‖X (cc e) l‖ ^ 2 + 2 * ∑ l, ‖X (cc e') l‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 4 * Bn := by linarith [hBn (cc e), hBn (cc e')]
    have hK1 : 0 ≤ 4 * (16384 * (2 * κ) ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 *
          (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 4) * (Real.exp (2 * 2 / W) * Real.exp (-2 * ((r0 : ℝ) - 1) / W)) := by
      positivity
    have h5 := hpair.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hK1)
    simp only [Pi.sub_apply] at h5 ⊢
    have e1 : X (cc e') e' - X (cc e) e' = -(X (cc e) e' - X (cc e') e') := by abel
    rw [e1, norm_neg]
    exact h5
  · have hsub : Finset.univ.filter (fun e' : Link n' => Cube.dst e.1 e'.1 ≤ R + 2) ⊆
        (Finset.univ.filter (fun z' : Site n' => Cube.dst e.1 z' ≤ R + 2)) ×ˢ (Finset.univ : Finset (Fin 3)) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hl ⊢
      exact ⟨hl, trivial⟩
    have h1 : (Finset.univ.filter (fun e' : Link n' => Cube.dst e.1 e'.1 ≤ R + 2)).card ≤
        (2 * (R + 2) + 1) ^ 3 * 3 := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right 3 (Cube.ball_card e.1 (R + 2))
    have h2 : ((Finset.univ.filter (fun e' : Link n' => Cube.dst e.1 e'.1 ≤ R + 2)).card : ℝ) ≤
        ((2 * (R + 2) + 1) ^ 3 * 3 : ℕ) := by exact_mod_cast h1
    push_cast at h2
    linarith

end Blk
end Lat3
end UVLean
