/- Reply 33 (user's message of 30 Dec, item 3): the statement of Theorem K, as a `Prop`, stated for `psiK` exactly as it
occurs in `FConclP_exp`.  The statement is type-checked here; it is NOT proved.  No `sorry`, no theorem. -/
import LongTable.S13a7

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace NumSat
open Lat3 Blk UVLean.Params UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)

/-- the absolute exponent `C` of Theorem K -/
def CK : ℕ := 100

/-- everything in `theoremF_block_ev` after `0 < C0 ∧ 0 < C0' ∧ 0 < C1` -/
def BodyF (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (E2 : LieEst2 Lg) (C0 C0' C1 : ℝ) : Prop :=
    ∀ (K0 : ℕ) (κ pp p : ℝ → ℝ) (R : ℝ → ℕ),
      IsPolylog κ → IsPolylog (fun a => (R a : ℝ)) → IsPolylog pp → IsPolylog p →
      (∃ a1 : ℝ, 0 < a1 ∧ ∀ a : ℝ, 0 < a → a < a1 →
        1 ≤ κ a ∧ 1 ≤ R a ∧ 0 ≤ pp a ∧
        pminf (finrank ℝ Lg.𝔤) K0 κ (Whf (1 + C0 + C0' + C1) κ) (fun a => pp a + 1) a ≤ p a) →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
        (kap1 κ a = κ a ∧ Rp R a = R a ∧ ppp pp a = pp a ∧
          pEv (finrank ℝ Lg.𝔤) K0 (1 + C0 + C0' + C1) κ pp p a = p a) ∧
        ∀ (n' n : Tor) [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / NN a)], TorusOK a (NN a) n' n →
        ∀ m : Fin 3 → Fin 3 → ZP → ℝ, KernelOK (kap1 κ a) (Rp R a) m →
        ∀ (jf : Lg.𝔤 → ℝ) (hjf : ∀ h X, jf (Lg.Ad h X) = jf X) (hjm : Measurable jf)
          (hj : ∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → |Real.log (jf y)| ≤ ‖y‖ ^ 2)
          (ω : (CubeLink (Rp R a) → G) → ℝ) (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (hωm : Measurable ω)
          (η₀ : ℝ) (hη₀ : 0 ≤ η₀) (hωb : ∀ c, |ω c| ≤ η₀)
          (g : ℝ), 0 < g → (NN a : ℝ) ^ 2000 * (g + η₀) ≤ a ^ thetaOf a (NN a) →
        ∀ Vc : Conf (cn n' (NN a)) G, Vc ∈ Dgood Lg (cn n' (NN a)) (ppp pp a) (Real.sqrt (NN a) * g) →
        ∃ (Ns : NumS Lg E E3 hρ (Rp R a) m (NN a) (1 * (ppp pp a * Real.sqrt (NN a) * g)))
          (hns0 : NumSReal Lg.ρ Ns.E.C Ns.κ Ns.W (Rp R a) (NN a)
            (4 * (2 * ((2 * varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) (kap1 κ)) a) + 1 : ℕ) : ℝ) *
              (1 * (ppp pp a * Real.sqrt (NN a) * g)))))
          (hWN : Ns.W + Rp R a + 1 ≤ NN a),
          Ns.κ = kap1 κ a ∧ Ns.W = Wf (kap1 κ) (Rp R) a ∧
          FConclP Lg n' (NN a) (Rp R a) m (1 * (ppp pp a * Real.sqrt (NN a) * g)) Ns
            (rf K0 (Whf (1 + C0 + C0' + C1) (kap1 κ)) a) (k0f K0 ((eps : ℝ) / 5))
            (varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) (kap1 κ)) a)) g (pEv (finrank ℝ Lg.𝔤) K0 (1 + C0 + C0' + C1) κ pp p a) hns0 hWN Vc jf ω
            (a ^ (K0 + 1)) 

/-- **Theorem K (statement), body.**  The constants `C0 C0' C1` are parameters, shared with `BodyF`.  Same hypotheses and same objects (`Ns`, `r`, `k0`, `ϱ`, `g`, `s0`, `hf`) as
`theoremF_block_ev`/`FConclP_exp`.  `P₁` is chosen after `K0, κ, pp, R` and before `p, a, n', n, m, ω, g, η₀, V_c, c`;
`CK` is a fixed number.  Extra hypothesis on `ω`: if `G` is commutative then `ω(c⁻¹) = ω(c)`. -/
def BodyK (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (E2 : LieEst2 Lg) (C0 C0' C1 : ℝ) : Prop :=
    ∀ (K0 : ℕ) (κ pp : ℝ → ℝ) (R : ℝ → ℕ),
      IsPolylog κ → IsPolylog (fun a => (R a : ℝ)) → IsPolylog pp →
      ∃ P₁ : ℝ → ℝ, IsPolylog P₁ ∧
      ∀ p : ℝ → ℝ, IsPolylog p →
      (∃ a1 : ℝ, 0 < a1 ∧ ∀ a : ℝ, 0 < a → a < a1 →
        1 ≤ κ a ∧ 1 ≤ R a ∧ 0 ≤ pp a ∧
        pminf (finrank ℝ Lg.𝔤) K0 κ (Whf (1 + C0 + C0' + C1) κ) (fun a => pp a + 1) a ≤ p a) →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
        ∀ (n' n : Tor) [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / NN a)], TorusOK a (NN a) n' n →
        ∀ m : Fin 3 → Fin 3 → ZP → ℝ, KernelOK (kap1 κ a) (Rp R a) m →
        ∀ (jf : Lg.𝔤 → ℝ) (hjf : ∀ h X, jf (Lg.Ad h X) = jf X) (hjm : Measurable jf)
          (hj : ∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → |Real.log (jf y)| ≤ ‖y‖ ^ 2)
          (ω : (CubeLink (Rp R a) → G) → ℝ) (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (hωm : Measurable ω)
          (hωinv : (∀ x y : G, x * y = y * x) → ∀ c : CubeLink (Rp R a) → G, ω (fun l => (c l)⁻¹) = ω c)
          (η₀ : ℝ) (hη₀ : 0 ≤ η₀) (hωb : ∀ c, |ω c| ≤ η₀)
          (g : ℝ), 0 < g → (NN a : ℝ) ^ 2000 * (g + η₀) ≤ a ^ thetaOf a (NN a) →
        ∀ Vc : Conf (cn n' (NN a)) G, Vc ∈ Dgood Lg (cn n' (NN a)) (ppp pp a) (Real.sqrt (NN a) * g) →
        ∀ (Ns : NumS Lg E E3 hρ (Rp R a) m (NN a) (1 * (ppp pp a * Real.sqrt (NN a) * g)))
          (hns0 : NumSReal Lg.ρ Ns.E.C Ns.κ Ns.W (Rp R a) (NN a)
            (4 * (2 * ((2 * varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) (kap1 κ)) a) + 1 : ℕ) : ℝ) *
              (1 * (ppp pp a * Real.sqrt (NN a) * g)))))
          (hWN : Ns.W + Rp R a + 1 ≤ NN a),
          Ns.κ = kap1 κ a → Ns.W = Wf (kap1 κ) (Rp R) a →
        ∀ c : Cube.CS n' (NN a),
          |psiK Lg (NN a) (varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) (kap1 κ)) a))
              (Rp R a) (rf K0 (Whf (1 + C0 + C0' + C1) (kap1 κ)) a) (k0f K0 ((eps : ℝ) / 5)) m jf ω g
              (2 * ((2 * varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) (kap1 κ)) a) + 1 : ℕ) : ℝ) *
                (1 * (ppp pp a * Real.sqrt (NN a) * g)))
              (by have := Ns.hs0; positivity)
              (SmallFamK_Ucfg Lg (NN a) (varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) (kap1 κ)) a))
                (Rp R a) m g _ (by have := Ns.hs0; positivity) (rf K0 (Whf (1 + C0 + C0' + C1) (kap1 κ)) a)
                (Ns.mk0 Lg _ hns0)
                (hnW0_of (NN a) (varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) (kap1 κ)) a))
                  Ns.W (Rp R a) hWN))
              Vc (cellOut (NN a) (varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) (kap1 κ)) a)) c)| ≤
            P₁ a * η₀ + (NN a : ℝ) ^ CK * (g + η₀ ^ 2)


theorem theoremF_block_ev_body (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (E2 : LieEst2 Lg) :
    ∃ C0 C0' C1 : ℝ, 0 < C0 ∧ 0 < C0' ∧ 0 < C1 ∧ BodyF Lg E E3 hρ E2 C0 C0' C1 :=
  theoremF_block_ev Lg E E3 hρ E2

/-- the combined shape of the final theorem (job M): one triple of constants for both parts -/
def FandK (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (E2 : LieEst2 Lg) : Prop :=
  ∃ C0 C0' C1 : ℝ, 0 < C0 ∧ 0 < C0' ∧ 0 < C1 ∧ BodyF Lg E E3 hρ E2 C0 C0' C1 ∧ BodyK Lg E E3 hρ E2 C0 C0' C1

end NumSat
end UVLean
