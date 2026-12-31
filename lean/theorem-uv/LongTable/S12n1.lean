/- Reply 30, F6 in terms of `Ψ`, and F7: `c₁ = Ψ(1)`, `ψ_c(V) = Ψ(V∘ι_c) − c₁`. No `sorry`. -/
import LongTable.S12m7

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

/-- **F6 (for `Ψ`).** The average over orderings of `A_c^σ(V)` equals `Ψ(V∘ι_c)` whenever `V̂(V∘ι_c)` is small. -/
theorem F6_Psi (R r k0 ϱ : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
    (hjf : ∀ h X, jf (Lg.Ad h X) = jf X) (ω : (CubeLink R → G) → ℝ)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (g s0 : ℝ) (hs0 : 0 ≤ s0)
    (hf : SmallFam Lg R m g N r (tor0 N ϱ) s0) (hRN4 : 4 * R + 4 ≤ N) (hϱ : k0 * (2 * r + 4) + 3 * r + 12 ≤ ϱ)
    (hd : ∀ i, N ∣ n i) (hs : ∀ j, 2 * ϱ + 3 ≤ n j / N) (V : Conf n G) (PV : Pkg Lg R m g N r V)
    (o_out : Cube.CS n N)
    (hsm : Small Lg s0 (Vhat (boxLF V (cellRoot N o_out)) (boxW N ϱ) (0 : Site (tor0 N ϱ)))) :
    (1 / (Fintype.card (Cube.CS n N ≃ Fin (Fintype.card (Cube.CS n N))) : ℝ)) *
      ∑ σ : Cube.CS n N ≃ Fin (Fintype.card (Cube.CS n N)),
        Acell Lg N R m V (labσ N σ) r (PV.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) hd
          (labσ_inj N σ) jf ω g (xfl Lg R m g V N r) σ k0 (cellAt N o_out (fun _ => (ϱ : ℤ))) =
    Psi Lg N ϱ R r k0 m jf ω g s0 hf hs0 (boxLF V (cellRoot N o_out)) := by
  unfold Psi
  rw [dif_pos hsm]
  exact F6 Lg N R r k0 ϱ m jf hjf ω hω g s0 hf hRN4 hϱ hd hs V PV o_out hsm

/-- `c₁ = Ψ(1)` -/
noncomputable def cOne (ϱ R r k0 : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
    (ω : (CubeLink R → G) → ℝ) (g s0 : ℝ) (hs0 : 0 ≤ s0) (hf : SmallFam Lg R m g N r (tor0 N ϱ) s0) : ℝ :=
  Psi Lg N ϱ R r k0 m jf ω g s0 hf hs0 (fun _ _ _ _ => (1 : G))

/-- `ψ_c(V) = Ψ(V∘ι_c) − c₁` -/
noncomputable def psiC (ϱ R r k0 : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
    (ω : (CubeLink R → G) → ℝ) (g s0 : ℝ) (hs0 : 0 ≤ s0) (hf : SmallFam Lg R m g N r (tor0 N ϱ) s0)
    (V : Conf n G) (o_out : Cube.CS n N) : ℝ :=
  Psi Lg N ϱ R r k0 m jf ω g s0 hf hs0 (boxLF V (cellRoot N o_out)) -
    cOne Lg N ϱ R r k0 m jf ω g s0 hs0 hf

end Blk
end Lat3
end UVLean
