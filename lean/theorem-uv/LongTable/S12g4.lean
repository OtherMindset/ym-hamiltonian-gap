/- Reply 29, T2 (part 4): `lb` and `Lc` for fields supported in the box agree on two tori. No `sorry`. -/
import LongTable.S12g3

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G)

variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)]

/-- the `L0` agreement at all chart points `[0,W-2]³` -/
theorem L0_agree (R W : ℕ) (hW1 : ∀ i, W < n₁ i) (hW2 : ∀ i, W < n₂ i) (x₁ : Site n₁) (x₂ : Site n₂)
    (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (x₁ + dsp n₁ p, μ) = U₂ (x₂ + dsp n₂ p, μ))
    (a₁ : Link n₁ → Lg.𝔤) (a₂ : Link n₂ → Lg.𝔤) (s₁ : SuppBox Lg R W x₁ a₁) (s₂ : SuppBox Lg R W x₂ a₂)
    (hm : MatchLink Lg W x₁ x₂ a₁ a₂) (p : ZP) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ (W : ℤ) - 2) (I : Fin 3) :
    L0 Lg U₁ a₁ (x₁ + dsp n₁ p) I = L0 Lg U₂ a₂ (x₂ + dsp n₂ p) I :=
  L0_match Lg W x₁ x₂ U₁ U₂ a₁ a₂ hU hm p hp I

/-- **T2 (Lc).** `L_c` agrees at chart points `[0,W-2]³`. -/
theorem Lc_match (R W : ℕ) (g : ℝ) (x₁ : Site n₁) (x₂ : Site n₂)
    (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (x₁ + dsp n₁ p, μ) = U₂ (x₂ + dsp n₂ p, μ))
    (a₁ : Link n₁ → Lg.𝔤) (a₂ : Link n₂ → Lg.𝔤) (hm : MatchLink Lg W x₁ x₂ a₁ a₂)
    (p : ZP) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ (W : ℤ) - 2) (I : Fin 3) :
    Lc Lg g U₁ a₁ (x₁ + dsp n₁ p) I = Lc Lg g U₂ a₂ (x₂ + dsp n₂ p) I := by
  unfold Lc
  rw [L0_match Lg W x₁ x₂ U₁ U₂ a₁ a₂ hU hm p hp I, phiC_match Lg W g x₁ x₂ U₁ U₂ hU p hp I]

/-- **T2 (lb).** -/
theorem lb_transfer (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (W : ℕ) (hW1 : ∀ i, W < n₁ i) (hW2 : ∀ i, W < n₂ i)
    (g : ℝ) (x₁ : Site n₁) (x₂ : Site n₂) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (x₁ + dsp n₁ p, μ) = U₂ (x₂ + dsp n₂ p, μ))
    (a₁ : Link n₁ → Lg.𝔤) (a₂ : Link n₂ → Lg.𝔤) (s₁ : SuppBox Lg R W x₁ a₁) (s₂ : SuppBox Lg R W x₂ a₂)
    (hm : MatchLink Lg W x₁ x₂ a₁ a₂) :
    lb Lg R m g U₁ a₁ = lb Lg R m g U₂ a₂ := by
  unfold lb
  have q1 := qb_transfer Lg R m W hW1 hW2 x₁ x₂ U₁ U₂ hU (L0 Lg U₁ a₁) (phiC Lg g U₁)
    (L0 Lg U₂ a₂) (phiC Lg g U₂) (fun z I => L0_supp Lg R W x₁ U₁ a₁ s₁ z I) (fun z I => L0_supp Lg R W x₂ U₂ a₂ s₂ z I)
    (fun p hp I => L0_match Lg W x₁ x₂ U₁ U₂ a₁ a₂ hU hm p hp I) (fun p hp I => phiC_match Lg W g x₁ x₂ U₁ U₂ hU p hp I)
  have q2 := qb_transfer_r Lg R m W hW1 hW2 x₁ x₂ U₁ U₂ hU (phiC Lg g U₁) (L0 Lg U₁ a₁)
    (phiC Lg g U₂) (L0 Lg U₂ a₂) (fun z I => L0_supp Lg R W x₁ U₁ a₁ s₁ z I) (fun z I => L0_supp Lg R W x₂ U₂ a₂ s₂ z I)
    (fun p hp I => phiC_match Lg W g x₁ x₂ U₁ U₂ hU p hp I) (fun p hp I => L0_match Lg W x₁ x₂ U₁ U₂ a₁ a₂ hU hm p hp I)
  rw [q1, q2]

end Ext
end Lat3
end UVLean
