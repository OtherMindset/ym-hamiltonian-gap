/- Reply 29, T6: the site remainders `r_z` and `r̃_z` of two tori agree at chart points for matching data.
No `sorry`. -/
import LongTable.S12g4
import LongTable.S12i2
import LongTable.S11w5

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov UVLean.Lat3.Blk

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G)
variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)]

theorem hol_chart (x₁ : Site n₁) (x₂ : Site n₂) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G) (W : ℕ)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (x₁ + dsp n₁ p, μ) = U₂ (x₂ + dsp n₂ p, μ))
    (p : ZP) (I : Fin 3) (hp : ∀ i, 0 ≤ p i ∧ p i + 2 ≤ W) :
    hol U₁ (x₁ + dsp n₁ p) I = hol U₂ (x₂ + dsp n₂ p) I := by
  have hI : ∀ ν : Fin 3, ∀ q : ZP, (∀ i, 0 ≤ q i ∧ q i ≤ (W : ℤ)) → q ν + 1 ≤ W → InCube (W : ℤ) q ν :=
    fun ν q h1 h2 => ⟨h1, h2⟩
  unfold hol
  simp only [shift_dsp]
  have hpμ : ∀ i, 0 ≤ p i ∧ p i ≤ (W : ℤ) := fun i => ⟨(hp i).1, by have := (hp i).2; omega⟩
  have hs : ∀ (μ : Fin 3), ∀ i, 0 ≤ (p + (Pi.single μ 1 : ZP)) i ∧ (p + (Pi.single μ 1 : ZP)) i ≤ (W : ℤ) := by
    intro μ i
    by_cases h : i = μ
    · subst h; simp; have := hp i; omega
    · simp [Pi.single_eq_of_ne h]; exact hpμ i
  have e1 := hU p (planeDirs I).1 (hI _ p hpμ (by have := (hp (planeDirs I).1).2; omega))
  have e2 := hU (p + Pi.single (planeDirs I).1 1) (planeDirs I).2 (hI _ _ (hs _)
    (by
      have h1 := hp (planeDirs I).1; have h2 := hp (planeDirs I).2
      by_cases h : (planeDirs I).2 = (planeDirs I).1
      · simp [h]; omega
      · simp [Pi.single_eq_of_ne h]; omega))
  have e3 := hU (p + Pi.single (planeDirs I).2 1) (planeDirs I).1 (hI _ _ (hs _)
    (by
      have h1 := hp (planeDirs I).1; have h2 := hp (planeDirs I).2
      by_cases h : (planeDirs I).1 = (planeDirs I).2
      · simp [h]; omega
      · simp [Pi.single_eq_of_ne h]; omega))
  have e4 := hU p (planeDirs I).2 (hI _ p hpμ (by have := (hp (planeDirs I).2).2; omega))
  rw [e1, e2, e3, e4]


theorem Fch_chart (x₁ : Site n₁) (x₂ : Site n₂) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G) (W : ℕ)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (x₁ + dsp n₁ p, μ) = U₂ (x₂ + dsp n₂ p, μ))
    (p : ZP) (I : Fin 3) (hp : ∀ i, 0 ≤ p i ∧ p i + 2 ≤ W) :
    Fch Lg U₁ (x₁ + dsp n₁ p) I = Fch Lg U₂ (x₂ + dsp n₂ p) I := by
  unfold Fch; rw [hol_chart x₁ x₂ U₁ U₂ W hU p I hp]

theorem Tst_chart (x₁ : Site n₁) (x₂ : Site n₂) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G) (W : ℕ)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (x₁ + dsp n₁ p, μ) = U₂ (x₂ + dsp n₂ p, μ))
    (w d : ZP) (h0 : PtIn (W : ℤ) w) (h1 : PtIn (W : ℤ) (w + d)) :
    Tst U₁ (x₁ + dsp n₁ w) d = Tst U₂ (x₂ + dsp n₂ w) d := by
  rw [pull_Tst, pull_Tst]
  exact TstZ_congr (W : ℤ) (pull n₁ x₁ U₁) (pull n₂ x₂ U₂) (fun p μ hp => hU p μ hp) w d h0 h1

theorem omegaAt_chart {R : ℕ} (ω : (CubeLink R → G) → ℝ) (x₁ : Site n₁) (x₂ : Site n₂)
    (U₁ : Conf n₁ G) (U₂ : Conf n₂ G) (W : ℕ)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (x₁ + dsp n₁ p, μ) = U₂ (x₂ + dsp n₂ p, μ))
    (p : ZP) (hp : ∀ i, 0 ≤ p i ∧ p i + R ≤ W) :
    omegaAt ω U₁ (x₁ + dsp n₁ p) = omegaAt ω U₂ (x₂ + dsp n₂ p) := by
  unfold omegaAt
  congr 1
  funext l
  have e : ∀ (n : Tor) (x : Site n), x + dsp n p + (fun i => ((l.1.1 i : ℕ) : ZMod (n i))) =
      x + dsp n (p + fun i => ((l.1.1 i : ℕ) : ℤ)) := by
    intro n x; funext i; simp [dsp]; ring
  rw [e, e]
  refine hU _ _ ⟨fun i => ?_, ?_⟩
  · have := l.2.1 i; have := hp i
    simp only [Pi.add_apply]; omega
  · have h1 := l.2.2; have h2 := hp l.1.2
    simp only [Pi.add_apply]; omega


variable (N : ℕ) [∀ i, NeZero (n₁ i / N)] [∀ i, NeZero (n₂ i / N)]

open Classical in
theorem rz_chart {R : ℕ} (hN : 0 < N) (hd₁ : ∀ i, N ∣ n₁ i) (hd₂ : ∀ i, N ∣ n₂ i)
    (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N) (W : ℕ)
    (jf : Lg.𝔤 → ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ) (ω : (CubeLink R → G) → ℝ) (g : ℝ)
    (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (cellRoot N o₁ + dsp n₁ p, μ) = U₂ (cellRoot N o₂ + dsp n₂ p, μ))
    (a₁ : Link n₁ → Lg.𝔤) (a₂ : Link n₂ → Lg.𝔤)
    (hx : MatchLink Lg W (cellRoot N o₁) (cellRoot N o₂) a₁ a₂)
    (p : ZP) (hp : ∀ i, (R : ℤ) + 2 ≤ p i ∧ p i + R + 2 ≤ W) :
    rz Lg N jf m ω g U₁ a₁ (cellRoot N o₁ + dsp n₁ p) = rz Lg N jf m ω g U₂ a₂ (cellRoot N o₂ + dsp n₂ p) := by
  have hUx : ∀ q μ, InCube (W : ℤ) q μ →
      Uxv Lg g U₁ a₁ (cellRoot N o₁ + dsp n₁ q, μ) = Uxv Lg g U₂ a₂ (cellRoot N o₂ + dsp n₂ q, μ) := by
    intro q μ hq
    simp only [Uxv, hx q μ hq, hU q μ hq]
  have hRp : ∀ d ∈ Bx R, ∀ i, 0 ≤ (p + d) i ∧ (p + d) i + 2 ≤ W := by
    intro d hd i
    have := (mem_Bx R d).1 hd i; have := hp i
    simp only [Pi.add_apply]; omega
  have hPt : ∀ d ∈ Bx R, PtIn (W : ℤ) (p + d) := by
    intro d hd i
    have := (mem_Bx R d).1 hd i; have := hp i
    simp only [Pi.add_apply]; omega
  have hp0 : ∀ i, 0 ≤ p i ∧ p i + 2 ≤ W := fun i => by have := hp i; omega
  have hPt0 : PtIn (W : ℤ) p := fun i => by have := hp i; omega
  have hdz : ∀ (n : Tor) (x : Site n) (d : ZP), x + dsp n p + dsp n d = x + dsp n (p + d) := by
    intro n x d; rw [dsp_add', add_assoc]
  have hom := omegaAt_chart (n₁ := n₁) (n₂ := n₂) ω (cellRoot N o₁) (cellRoot N o₂) (Uxv Lg g U₁ a₁) (Uxv Lg g U₂ a₂) W hUx p
    (fun i => by have := hp i; omega)
  have hF0 := fun I => Fch_chart Lg (cellRoot N o₁) (cellRoot N o₂) (Uxv Lg g U₁ a₁) (Uxv Lg g U₂ a₂) W hUx p I hp0
  have hL0 := fun I => Lc_match Lg R W g (cellRoot N o₁) (cellRoot N o₂) U₁ U₂ hU a₁ a₂ hx p
    (fun i => by have := hp i; omega) I
  have hj : ∀ μ : Fin 3, (if Blk.isFree N (cellRoot N o₁ + dsp n₁ p, μ) then Real.log (jf (g • a₁ (cellRoot N o₁ + dsp n₁ p, μ))) else 0) =
      (if Blk.isFree N (cellRoot N o₂ + dsp n₂ p, μ) then Real.log (jf (g • a₂ (cellRoot N o₂ + dsp n₂ p, μ))) else 0) := by
    intro μ
    have hin : InCube (W : ℤ) p μ := ⟨fun i => by have := hp i; omega, by have := hp μ; omega⟩
    have f1 := Blk.isFree_chart N hN hd₁ o₁ p μ
    have f2 := Blk.isFree_chart N hN hd₂ o₂ p μ
    rw [hx p μ hin]
    by_cases hf : Blk.freeP N p μ
    · rw [if_pos (f1.2 hf), if_pos (f2.2 hf)]
    · rw [if_neg (fun h => hf (f1.1 h)), if_neg (fun h => hf (f2.1 h))]
  unfold rz
  rw [hom]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun d hd => ?_
      rw [hF0 I, hdz, hdz]
      rw [Fch_chart Lg (cellRoot N o₁) (cellRoot N o₂) (Uxv Lg g U₁ a₁) (Uxv Lg g U₂ a₂) W hUx (p + d) J (hRp d hd),
        Tst_chart (cellRoot N o₁) (cellRoot N o₂) (Uxv Lg g U₁ a₁) (Uxv Lg g U₂ a₂) W hUx p d hPt0 (hPt d hd),
        hL0 I]
      have hL1 := Lc_match Lg R W g (cellRoot N o₁) (cellRoot N o₂) U₁ U₂ hU a₁ a₂ hx (p + d)
        (fun i => by have := hRp d hd i; omega) J
      rw [hL1]
      unfold T0
      rw [Tst_chart (cellRoot N o₁) (cellRoot N o₂) U₁ U₂ W hU p d hPt0 (hPt d hd)]
  · exact Finset.sum_congr rfl fun μ _ => hj μ


open Classical in
theorem rtz_chart {R : ℕ} (hN : 0 < N) (hd₁ : ∀ i, N ∣ n₁ i) (hd₂ : ∀ i, N ∣ n₂ i)
    (o₁ : Cube.CS n₁ N) (o₂ : Cube.CS n₂ N) (W : ℕ)
    (jf : Lg.𝔤 → ℝ) (m : Fin 3 → Fin 3 → ZP → ℝ) (ω : (CubeLink R → G) → ℝ) (g : ℝ)
    (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (cellRoot N o₁ + dsp n₁ p, μ) = U₂ (cellRoot N o₂ + dsp n₂ p, μ))
    (a₁ : Link n₁ → Lg.𝔤) (a₂ : Link n₂ → Lg.𝔤)
    (hx : MatchLink Lg W (cellRoot N o₁) (cellRoot N o₂) a₁ a₂)
    (p : ZP) (hp : ∀ i, 4 * (R : ℤ) + 5 ≤ p i ∧ p i + 4 * R + 5 ≤ W) :
    rtz Lg N jf m ω g U₁ a₁ (cellRoot N o₁ + dsp n₁ p) = rtz Lg N jf m ω g U₂ a₂ (cellRoot N o₂ + dsp n₂ p) := by
  have hdz : ∀ (n : Tor) (x : Site n) (d : ZP), x + dsp n p + dsp n d = x + dsp n (p + d) := by
    intro n x d; rw [dsp_add', add_assoc]
  have hc : (∀ e ∈ Bx (4 * R + 4), ∀ ν, Blk.isFree N (cellRoot N o₁ + dsp n₁ p + dsp n₁ e, ν) →
        ‖a₁ (cellRoot N o₁ + dsp n₁ p + dsp n₁ e, ν)‖ ≤ (N : ℝ) ^ 4) ↔
      (∀ e ∈ Bx (4 * R + 4), ∀ ν, Blk.isFree N (cellRoot N o₂ + dsp n₂ p + dsp n₂ e, ν) →
        ‖a₂ (cellRoot N o₂ + dsp n₂ p + dsp n₂ e, ν)‖ ≤ (N : ℝ) ^ 4) := by
    have key : ∀ e ∈ Bx (4 * R + 4), ∀ ν, Blk.isFree N (cellRoot N o₁ + dsp n₁ p + dsp n₁ e, ν) →
        ‖a₁ (cellRoot N o₁ + dsp n₁ p + dsp n₁ e, ν)‖ ≤ (N : ℝ) ^ 4 ↔
        (Blk.isFree N (cellRoot N o₂ + dsp n₂ p + dsp n₂ e, ν) →
        ‖a₂ (cellRoot N o₂ + dsp n₂ p + dsp n₂ e, ν)‖ ≤ (N : ℝ) ^ 4) := by
      intro e he ν
      have he' := (mem_Bx (4 * R + 4) e).1 he
      have hin : InCube (W : ℤ) (p + e) ν := ⟨fun i => by have := hp i; have := he' i; simp only [Pi.add_apply]; push_cast at *; omega,
        by have := hp ν; have := he' ν; simp only [Pi.add_apply]; push_cast at *; omega⟩
      rw [hdz, hdz]
      have f1 := Blk.isFree_chart N hN hd₁ o₁ (p + e) ν
      have f2 := Blk.isFree_chart N hN hd₂ o₂ (p + e) ν
      rw [hx (p + e) ν hin]
      constructor
      · intro h hf2; exact h (f1.2 (f2.1 hf2))
      · intro h hf1; exact h (f2.2 (f1.1 hf1))
    constructor
    · intro h e he ν hf2
      have hf1 : Blk.isFree N (cellRoot N o₁ + dsp n₁ p + dsp n₁ e, ν) := by
        have he' := (mem_Bx (4 * R + 4) e).1 he
        rw [hdz]; rw [hdz] at hf2
        exact (Blk.isFree_chart N hN hd₁ o₁ (p + e) ν).2 ((Blk.isFree_chart N hN hd₂ o₂ (p + e) ν).1 hf2)
      exact (key e he ν).1 (h e he ν) hf2
    · intro h e he ν hf1
      have hf2 : Blk.isFree N (cellRoot N o₂ + dsp n₂ p + dsp n₂ e, ν) := by
        rw [hdz]; rw [hdz] at hf1
        exact (Blk.isFree_chart N hN hd₂ o₂ (p + e) ν).2 ((Blk.isFree_chart N hN hd₁ o₁ (p + e) ν).1 hf1)
      exact (key e he ν).2 (h e he ν) hf1
  unfold rtz
  by_cases h1 : (∀ e ∈ Bx (4 * R + 4), ∀ ν, Blk.isFree N (cellRoot N o₁ + dsp n₁ p + dsp n₁ e, ν) →
        ‖a₁ (cellRoot N o₁ + dsp n₁ p + dsp n₁ e, ν)‖ ≤ (N : ℝ) ^ 4)
  · rw [if_pos h1, if_pos (hc.1 h1)]
    exact rz_chart Lg N hN hd₁ hd₂ o₁ o₂ W jf m ω g U₁ U₂ hU a₁ a₂ hx p (fun i => by have := hp i; omega)
  · rw [if_neg h1, if_neg (fun h => h1 (hc.2 h))]

end Ext
end Lat3
end UVLean
