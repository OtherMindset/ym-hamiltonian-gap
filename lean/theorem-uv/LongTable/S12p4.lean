/- Reply 33: outer-chart matching of `Ucfg N 1 (V_c^k)` and `Ucfg N 1 V̂_c` on the fine chart `[0, N(2ϱ+1)]³`.
No `sorry`. -/
import LongTable.S12p1
import LongTable.S12p2
import LongTable.S12p3
import LongTable.S12m7
import LongTable.S12m5
import LongTable.S12m6
import LongTable.S10a6

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)
variable {n : Tor} [∀ i, NeZero (n i)] (N : ℕ) [NeZero N] [∀ i, NeZero (n i / N)]
set_option maxHeartbeats 1600000

theorem F6K (R r k0 ϱ : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
    (hjf : ∀ h X, jf (Lg.Ad h X) = jf X) (ω : (CubeLink R → G) → ℝ)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (g s0 : ℝ)
    (hf : SmallFamK Lg R m g N r (tor0 N ϱ) s0) (hRN4 : 4 * R + 4 ≤ N) (hϱ : k0 * (2 * r + 4) + 3 * r + 12 ≤ ϱ)
    (hd : ∀ i, N ∣ n i) (hs : ∀ j, 2 * ϱ + 3 ≤ n j / N) (Vc : Conf (cn n N) G) (PV : Pkg Lg R m g N r (Ucfg N (1 : Link n → G) Vc))
    (o_out : Cube.CS n N)
    (hsm : Small Lg s0 (Vhat (boxLF Vc o_out) (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N)))) :
    (1 / (Fintype.card (Cube.CS n N ≃ Fin (Fintype.card (Cube.CS n N))) : ℝ)) *
      ∑ σ : Cube.CS n N ≃ Fin (Fintype.card (Cube.CS n N)),
        Acell Lg N R m (Ucfg N (1 : Link n → G) Vc) (labσ N σ) r (PV.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) hd
          (labσ_inj N σ) jf ω g (xfl Lg R m g (Ucfg N (1 : Link n → G) Vc) N r) σ k0 (cellAt N o_out (fun _ => (ϱ : ℤ))) =
    PsiSmallK Lg N ϱ R r k0 m jf ω g s0 hf (Vhat (boxLF Vc o_out) (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N))) hsm := by
  set Wc := 2 * ϱ - 2 * r - 5 with hWc
  have hsW₁ : ∀ j, Wc + 2 ≤ n j / N := fun j => by have := hs j; omega
  have hsW₂ : ∀ j, Wc + 2 ≤ tor0 N ϱ j / N := fun j => by rw [tor0_div]; omega
  set o₁ : Cube.CS n N := cellAt N o_out (fun _ => ((r + 3 : ℕ) : ℤ)) with ho₁
  set o₂ : Cube.CS (tor0 N ϱ) N := cellAt N (0 : Cube.CS (tor0 N ϱ) N) (fun _ => ((r + 3 : ℕ) : ℤ)) with ho₂
  let ι : Bchart N Wc o₁ ≃ Bchart N Wc o₂ := (idxEquiv N Wc hsW₁ o₁).symm.trans (idxEquiv N Wc hsW₂ o₂)
  have hι : ∀ k : Kall Wc, ((ι (idxEquiv N Wc hsW₁ o₁ k) : Cube.CS (tor0 N ϱ) N)) = cellAt N o₂ k.1 := by
    intro k; simp [ι, idxEquiv_apply]
  have key := PermAvg.lemmaP_two (Bchart N Wc o₁) (Bchart N Wc o₂) ι
    (fun σ => Acell Lg N R m (Ucfg N (1 : Link n → G) Vc) (labσ N σ) r (PV.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) hd
          (labσ_inj N σ) jf ω g (xfl Lg R m g (Ucfg N (1 : Link n → G) Vc) N r) σ k0 (cellAt N o_out (fun _ => (ϱ : ℤ))))
    (fun σ => Acell Lg N R m (Ucfg N (1 : Link (tor0 N ϱ) → G) (Vhat (boxLF Vc o_out) (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N)))) (labσ N σ) r
        ((hf _ hsm).coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) (tor0_dvd N ϱ) (labσ_inj N σ)
        jf ω g (xfl Lg R m g (Ucfg N (1 : Link (tor0 N ϱ) → G) (Vhat (boxLF Vc o_out) (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N)))) N r) σ k0 (cen N ϱ))
    (fun σ₁ σ₂ hM => by
      refine Acell_compK Lg N R r k0 ϱ m jf hjf ω hω g s0 hf hRN4 hϱ hd hs Vc PV o_out hsm σ₁ σ₂ ?_
      intro k k' hk hk'
      have hk1 : k ∈ Kall Wc := (mem_Kall Wc k).2 hk
      have hk2 : k' ∈ Kall Wc := (mem_Kall Wc k').2 hk'
      have := hM (idxEquiv N Wc hsW₁ o₁ ⟨k, hk1⟩) (idxEquiv N Wc hsW₁ o₁ ⟨k', hk2⟩)
      rw [hι ⟨k, hk1⟩, hι ⟨k', hk2⟩] at this
      simp only [idxEquiv_apply] at this
      simp only [labσ, Nat.cast_lt]
      have e1 : cellAt N o₁ k = cellAt N o₁ k := rfl
      exact this)
  unfold PsiSmallK
  have e1 : ((Fintype.card (Cube.CS n N ≃ Fin (Fintype.card (Cube.CS n N))) : ℕ) : ℝ) = ((Fintype.card (Cube.CS n N)).factorial : ℝ) := by
    rw [Fintype.card_equiv (Fintype.equivFin _)]
  have e2 : ((Fintype.card (Cube.CS (tor0 N ϱ) N ≃ Fin (Fintype.card (Cube.CS (tor0 N ϱ) N))) : ℕ) : ℝ) = ((Fintype.card (Cube.CS (tor0 N ϱ) N)).factorial : ℝ) := by
    rw [Fintype.card_equiv (Fintype.equivFin _)]
  rw [e1, e2, one_div, inv_mul_eq_div, one_div, inv_mul_eq_div]
  exact key

end Blk
end Lat3
end UVLean
