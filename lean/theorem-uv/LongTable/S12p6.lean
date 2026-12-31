/- Reply 33: outer-chart matching of `Ucfg N 1 (V_c^k)` and `Ucfg N 1 V̂_c` on the fine chart `[0, N(2ϱ+1)]³`.
No `sorry`. -/
import LongTable.S12p1
import LongTable.S12p2
import LongTable.S12p3
import LongTable.S12m7
import LongTable.S12n3
import LongTable.S12p4
import LongTable.S12p5
import LongTable.S12n6
import LongTable.S12n7
import LongTable.S12m5
import LongTable.S12m6
import LongTable.S10a6

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)
variable {n : Tor} [∀ i, NeZero (n i)] (N : ℕ) [NeZero N] [∀ i, NeZero (n i / N)]

/-- **F6 (for `Ψ`, coarse form).** -/
theorem F6_PsiK (R r k0 ϱ : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
    (hjf : ∀ h X, jf (Lg.Ad h X) = jf X) (ω : (CubeLink R → G) → ℝ)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (g s0 : ℝ) (hs0 : 0 ≤ s0)
    (hf : SmallFamK Lg R m g N r (tor0 N ϱ) s0) (hRN4 : 4 * R + 4 ≤ N) (hϱ : k0 * (2 * r + 4) + 3 * r + 12 ≤ ϱ)
    (hd : ∀ i, N ∣ n i) (hs : ∀ j, 2 * ϱ + 3 ≤ n j / N) (Vc : Conf (cn n N) G) (V : Conf n G)
    (hV : V = Ucfg N (1 : Link n → G) Vc) (PV : Pkg Lg R m g N r V)
    (o_out : Cube.CS n N)
    (hsm : Small Lg s0 (Vhat (boxLF Vc o_out) (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N)))) :
    (1 / (Fintype.card (Cube.CS n N ≃ Fin (Fintype.card (Cube.CS n N))) : ℝ)) *
      ∑ σ : Cube.CS n N ≃ Fin (Fintype.card (Cube.CS n N)),
        Acell Lg N R m V (labσ N σ) r (PV.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) hd
          (labσ_inj N σ) jf ω g (xfl Lg R m g V N r) σ k0 (cellAt N o_out (fun _ => (ϱ : ℤ))) =
    PsiK Lg N ϱ R r k0 m jf ω g s0 hf hs0 (boxLF Vc o_out) := by
  subst hV
  unfold PsiK
  rw [dif_pos hsm]
  exact F6K Lg N R r k0 ϱ m jf hjf ω hω g s0 hf hRN4 hϱ hd hs Vc PV o_out hsm

set_option maxHeartbeats 3200000 in
/-- **Theorem F (fixed `V`).**  -/
theorem theoremFK (R r k0 ϱ : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
    (hjf : ∀ h X, jf (Lg.Ad h X) = jf X) (hjm : Measurable jf) (ω : (CubeLink R → G) → ℝ)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (hωm : Measurable ω) (E2 : LieEst2 Lg)
    (g s0 : ℝ) (hs0 : 0 ≤ s0)
    (hf : SmallFamK Lg R m g N r (tor0 N ϱ) s0) (hRN4 : 4 * R + 4 ≤ N)
    (hϱ : k0 * (2 * r + 4) + 3 * r + 12 ≤ ϱ)
    (hd : ∀ i, N ∣ n i) (hs : ∀ j, 2 * ϱ + 3 ≤ n j / N)
    (Vc : Conf (cn n N) G) (V : Conf n G) (hV : V = Ucfg N (1 : Link n → G) Vc) (PV : Pkg Lg R m g N r V)
    (hsmall : ∀ c : Cube.CS n N, Small Lg s0 (Vhat (boxLF Vc (cellOut N ϱ c)) (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N))))
    {Cz : ℝ} (hCz : 0 < Cz) (hP : ∀ y, 0 ≤ Ext.Hb Lg R m V y y)
    (hCoer : ∀ x : Link n → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) →
      ∑ l, ‖x l‖ ^ 2 ≤ Cz * Ext.Hb Lg R m V x x)
    {δ0 : ℝ} (hδ0 : 0 ≤ δ0)
    (hC3 : ∀ σ : Cube.CS n N ≃ Fin (Fintype.card (Cube.CS n N)), ∀ ζ : Fr N n → Lg.𝔤,
      |Ext.Hb Lg R m V (extZ Lg N (Bmap Lg R m V N (labσ N σ) r (PV.coer _ (labσ_inj N σ)) ζ))
          (extZ Lg N (Bmap Lg R m V N (labσ N σ) r (PV.coer _ (labσ_inj N σ)) ζ)) -
        sForm Lg R m V N (labσ N σ) r ζ| ≤ δ0 * sForm Lg R m V N (labσ N σ) r ζ)
    {j2 : ℝ} (hj2 : 0 ≤ j2)
    (hJ : ∀ y : Fr N n → Lg.𝔤, (Jlin Lg R m V N g (xfl Lg R m g V N r) y) ^ 2 ≤ j2 * ∑ l, ‖extZ Lg N y l‖ ^ 2)
    {Λ T : ℝ} (hT : 0 ≤ T) {b1 : ℝ} (hb1 : 0 ≤ b1)
    (hrtb : ∀ (y : Fr N n → Lg.𝔤) (z : Site n),
      |Ext.rtz Lg N jf m ω g V (xfl Lg R m g V N r + extZ Lg N y) z| ≤ b1)
    (hΛ : (Fintype.card (Site n) : ℝ) * b1 ≤ Λ)
    (hδ : Real.sqrt (j2 * Cz * (1 + δ0)) / 2 + δ0 / 2 ≤ 1 / 8)
    (hη : (Real.sqrt 2) ^ finrank ℝ (Fr N n → Lg.𝔤) * Real.exp (2 * Λ + 1 - T / 8) ≤ 1 / 2)
    (hδ1 : (N : ℝ) ^ 3 * b1 ≤ 1 / 10)
    (hb : 3 * ((N : ℝ) ^ 3 * b1) * (((4 * r + 9) ^ 3 : ℕ) : ℝ) ^ 2 ≤ 1 / 4) :
    ∃ ε : ℝ, |ε| ≤ epsF N r k0 j2 Cz δ0 T Λ b1 (finrank ℝ (Fr N n → Lg.𝔤)) (Fintype.card (Cube.CS n N)) ∧
      -Real.log (∫ y, Real.exp (-((1 / 2) * Ext.Qf Lg R m g V (xfl Lg R m g V N r + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g V (xfl Lg R m g V N r + extZ Lg N y) z))) =
        (1 / 2) * Ext.Qf Lg R m g V (xfl Lg R m g V N r) +
          (Fintype.card (Cube.CS n N) : ℝ) * cOneK Lg N ϱ R r k0 m jf ω g s0 hs0 hf +
          ∑ c : Cube.CS n N, psiK Lg N ϱ R r k0 m jf ω g s0 hs0 hf Vc (cellOut N ϱ c) + ε := by
  classical
  set Sg := Cube.CS n N ≃ Fin (Fintype.card (Cube.CS n N)) with hSg
  have h4 : ∀ i, 4 ≤ n i / N := fun i => by have := hs i; omega
  have h2 : ∀ i, 2 ≤ n i / N := fun i => by have := hs i; omega
  have hxf : ∀ l, ¬ isFree N l → xfl Lg R m g V N r l = 0 := fun l hl => xfl_free Lg R m g N r V l hl
  have hF5 : ∀ σ : Sg, ∃ ε2 : ℝ, |ε2| ≤ epsF N r k0 j2 Cz δ0 T Λ b1 (finrank ℝ (Fr N n → Lg.𝔤)) (Fintype.card (Cube.CS n N)) ∧
      -Real.log (∫ y, Real.exp (-((1 / 2) * Ext.Qf Lg R m g V (xfl Lg R m g V N r + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g V (xfl Lg R m g V N r + extZ Lg N y) z))) =
        (1 / 2) * Ext.Qf Lg R m g V (xfl Lg R m g V N r) + ∑ c : Cube.CS n N,
          Acell Lg N R m V (labσ N σ) r (PV.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) hd
            (labσ_inj N σ) jf ω g (xfl Lg R m g V N r) σ k0 c + ε2 := by
    intro σ
    exact F5_Q Lg R m V N g (labσ N σ) r (PV.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) hd h4 h2
      (labσ_inj N σ) hRN4 σ (fun c => rfl) E2 jf hjm ω hωm (xfl Lg R m g V N r) hxf hCz hP hCoer hδ0 (hC3 σ) hj2 hJ hT hb1
      hrtb hΛ hδ hη hδ1 hb k0
  choose e2 he2b he2 using hF5
  set ncard : ℝ := (Fintype.card Sg : ℝ) with hnc
  have hncpos : 0 < ncard := by
    have : 0 < Fintype.card Sg := Fintype.card_pos_iff.2 ⟨Fintype.equivFin _⟩
    show (0 : ℝ) < (Fintype.card Sg : ℝ)
    exact_mod_cast this
  set ε : ℝ := (1 / ncard) * ∑ σ : Sg, e2 σ with hε
  refine ⟨ε, ?_, ?_⟩
  · rw [hε, abs_mul, abs_of_pos (by positivity : 0 < 1 / ncard)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => he2b σ) (by positivity)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hnc]
    rw [← mul_assoc, one_div, inv_mul_cancel₀ hncpos.ne', one_mul]
  · -- average the identity over `σ`
    set LHS := -Real.log (∫ y, Real.exp (-((1 / 2) * Ext.Qf Lg R m g V (xfl Lg R m g V N r + extZ Lg N y))) *
          Real.exp (-(∑ z, Ext.rtz Lg N jf m ω g V (xfl Lg R m g V N r + extZ Lg N y) z))) with hLHS
    have hc : ∀ c : Cube.CS n N, (1 / ncard) * ∑ σ : Sg,
          Acell Lg N R m V (labσ N σ) r (PV.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) hd
            (labσ_inj N σ) jf ω g (xfl Lg R m g V N r) σ k0 c =
        PsiK Lg N ϱ R r k0 m jf ω g s0 hf hs0 (boxLF Vc (cellOut N ϱ c)) := by
      intro c
      have := F6_PsiK Lg N R r k0 ϱ m jf hjf ω hω g s0 hs0 hf hRN4 hϱ hd hs Vc V hV PV (cellOut N ϱ c) (hsmall c)
      rw [cellAt_cellOut] at this
      rw [← this, hnc]
    have hav : (1 / ncard) * ∑ σ : Sg, (∑ c : Cube.CS n N,
          Acell Lg N R m V (labσ N σ) r (PV.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) hd
            (labσ_inj N σ) jf ω g (xfl Lg R m g V N r) σ k0 c) =
        ∑ c : Cube.CS n N, PsiK Lg N ϱ R r k0 m jf ω g s0 hf hs0 (boxLF Vc (cellOut N ϱ c)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => hc c
    have hsum : LHS = (1 / ncard) * ∑ σ : Sg, ((1 / 2) * Ext.Qf Lg R m g V (xfl Lg R m g V N r) +
        (∑ c : Cube.CS n N,
          Acell Lg N R m V (labσ N σ) r (PV.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) hd
            (labσ_inj N σ) jf ω g (xfl Lg R m g V N r) σ k0 c) + e2 σ) := by
      rw [Finset.sum_congr rfl (fun σ _ => (he2 σ).symm)]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hnc]
      field_simp
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hnc, mul_add, mul_add, hav, hε]
    have hP' : ∑ c : Cube.CS n N, PsiK Lg N ϱ R r k0 m jf ω g s0 hf hs0 (boxLF Vc (cellOut N ϱ c)) =
        (Fintype.card (Cube.CS n N) : ℝ) * cOneK Lg N ϱ R r k0 m jf ω g s0 hs0 hf +
          ∑ c : Cube.CS n N, psiK Lg N ϱ R r k0 m jf ω g s0 hs0 hf Vc (cellOut N ϱ c) := by
      unfold psiK
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [hP']
    field_simp
    ring

end Blk
end Lat3
end UVLean
