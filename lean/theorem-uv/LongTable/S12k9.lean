/- Reply 29, T1 to T6: **transfer theorem** `A_c^{σ₁}(V₁) = A_{ιc}^{σ₂}(V₂)`.  No `sorry`. -/
import LongTable.S12k8
import LongTable.S12k7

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
variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] (N : ℕ) [∀ i, NeZero (n₁ i / N)]
  [∀ i, NeZero (n₂ i / N)]

/-- `A_c^σ(V) = -log Z_c - λ_c(P_c ∩ Ball(ϱ₁, c))` (reply 28, F5), as a definition -/
noncomputable def Acell {n' : Tor} [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ)
    (U : Conf n' G) (lab : Cube.CS n' N → ℝ) (r : ℕ)
    (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
    (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (jf : Lg.𝔤 → ℝ)
    (ω : (CubeLink R → G) → ℝ) (g : ℝ) (xf : Link n' → Lg.𝔤)
    (σ : Cube.CS n' N ≃ Fin (Fintype.card (Cube.CS n' N))) (k0 : ℕ) (c : Cube.CS n' N) : ℝ :=
  -Real.log (Zcell Lg R m U N lab r hN hd hlab c) -
    Cluster.lam (Gauss.gam MeasureTheory.volume (sForm Lg R m U N lab r))
      (tC Lg R m U N lab r hcoer jf ω g xf) c (Cluster.pred σ c ∩ ballC N r k0 c)

section tr
variable {R Wc r : ℕ} {hN : 0 < N} {m : Fin 3 → Fin 3 → ZP → ℝ} {jf : Lg.𝔤 → ℝ} {ω : (CubeLink R → G) → ℝ} {g : ℝ}
  (T : Tr (n₁ := n₁) (n₂ := n₂) Lg N R Wc r hN m jf ω g)

theorem Kl_match (k : ZP) (ρ : ℕ) (hk : ∀ j, (ρ : ℤ) ≤ k j ∧ k j + ρ ≤ (Wc : ℤ)) :
    Kl N T.lab₂ T.o₂ k ρ = Kl N T.lab₁ T.o₁ k ρ := by
  unfold Kl
  have hb : ∀ k' ∈ Fintype.piFinset (fun j : Fin 3 => Finset.Icc (k j - ρ) (k j + ρ)), IdxBox Wc k' := by
    intro k' hk' j
    simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hk'
    have := hk' j; have := hk j; omega
  have hk0 : IdxBox Wc k := fun j => by have := hk j; omega
  refine Finset.filter_congr fun k' hk' => ?_
  exact (T.hlm k' k (hb k' hk') hk0).symm

/-- **The transfer theorem.** For a cell `c = o_i + k` deep inside the chart cube (all of the cube of radius
`ϱ₁ + 2r + 4` around `k` lies in `[0, Wc]³`) and orderings `σ_i` that induce the matching label orders,
`A_{o₂+k}^{σ₂}(V₂) = A_{o₁+k}^{σ₁}(V₁)`. -/
theorem A_transfer (σ₁ : Cube.CS n₁ N ≃ Fin (Fintype.card (Cube.CS n₁ N)))
    (σ₂ : Cube.CS n₂ N ≃ Fin (Fintype.card (Cube.CS n₂ N)))
    (hσ₁ : ∀ c, T.lab₁ c = ((σ₁ c : ℕ) : ℝ)) (hσ₂ : ∀ c, T.lab₂ c = ((σ₂ c : ℕ) : ℝ)) (k0 : ℕ)
    (k : ZP) (hk : ∀ j, ((2 * r + 4 + k0 * (2 * r + 4) : ℕ) : ℤ) ≤ k j ∧
      k j + ((2 * r + 4 + k0 * (2 * r + 4) : ℕ) : ℤ) ≤ (Wc : ℤ)) :
    Acell Lg N R m T.U₂ T.lab₂ r T.hcoer₂ hN T.ch.hd₂ T.hl₂ jf ω g T.xf₂ σ₂ k0 (cellAt N T.o₂ k) =
      Acell Lg N R m T.U₁ T.lab₁ r T.hcoer₁ hN T.ch.hd₁ T.hl₁ jf ω g T.xf₁ σ₁ k0 (cellAt N T.o₁ k) := by
  have hρ' : ∀ j, (((k0 * (2 * r + 4) : ℕ)) : ℤ) ≤ k j ∧ k j + ((k0 * (2 * r + 4) : ℕ) : ℤ) ≤ (Wc : ℤ) := fun j => by
    have := hk j; push_cast at *; constructor <;> nlinarith [Nat.zero_le r, Nat.zero_le (k0 * (2 * r + 4))]
  have hρ₁ : ∀ j, k0 * (2 * r + 4) ≤ (n₁ j / N) / 2 := fun j => by
    have := hρ' j; have := T.ch.hs₁ j; omega
  have hρ₂ : ∀ j, k0 * (2 * r + 4) ≤ (n₂ j / N) / 2 := fun j => by
    have := hρ' j; have := T.ch.hs₂ j; omega
  have hd0 : (0:ℤ) ≤ (k0:ℤ) * (2 * r + 4) := by positivity
  unfold Acell
  rw [Zcell_transfer Lg N T k (fun j => by have := hk j; push_cast at this; constructor <;> omega)]
  congr 1
  unfold Cluster.lam
  rw [pred_ball_eq N r k0 hρ₁ T.lab₁ T.o₁ σ₁ hσ₁ k, pred_ball_eq N r k0 hρ₂ T.lab₂ T.o₂ σ₂ hσ₂ k,
    Kl_match Lg N T k (k0 * (2 * r + 4)) hρ']
  have hKd : ∀ k' ∈ Kl N T.lab₁ T.o₁ k (k0 * (2 * r + 4)), ∀ j, 2 * (r : ℤ) + 4 ≤ k' j ∧ k' j + 2 * r + 4 ≤ Wc := by
    intro k' hk' j
    simp only [Kl, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hk'
    have := hk'.1 j; have := hk j; push_cast at *; constructor <;> omega
  have hKd' : ∀ k' ∈ insert k (Kl N T.lab₁ T.o₁ k (k0 * (2 * r + 4))), ∀ j, 2 * (r : ℤ) + 4 ≤ k' j ∧ k' j + 2 * r + 4 ≤ Wc := by
    intro k' hk' j
    rcases Finset.mem_insert.1 hk' with rfl | h
    · have := hk j; push_cast at *; constructor <;> omega
    · exact hKd k' h j
  have h1 := ZP_transfer Lg N T _ hKd'
  have h2 := ZP_transfer Lg N T _ hKd
  convert congrArg₂ (· - ·) (congrArg Real.log h1) (congrArg Real.log h2) using 3 <;>
    first
    | (ext x; simp only [cellSet, Finset.image_insert, Finset.mem_insert]; done)
    | (simp [cellSet, Finset.image_insert]; done)
    | (simp only [cellSet, Finset.image_insert]; congr!)


end tr
end Blk
end Lat3
end UVLean
