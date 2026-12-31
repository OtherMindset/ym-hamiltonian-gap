/- Reply 31, item 2: `theoremF_block` with the hypotheses `1 ≤ κ`, `1 ≤ R`, `0 ≤ pp`, `p ≥ pminf` only for small `a`,
by passing to `max (κ) 1`, `max R 1`, `max pp 0`, `max p pminf`; `a₀` makes the two agree.  No `sorry`. -/
import LongTable.S13a6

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

/-- `max κ 1` -/
def kap1 (κ : ℝ → ℝ) : ℝ → ℝ := fun a => max (κ a) 1
/-- `max R 1` -/
def Rp (R : ℝ → ℕ) : ℝ → ℕ := fun a => max (R a) 1
/-- `max pp 0` -/
def ppp (pp : ℝ → ℝ) : ℝ → ℝ := fun a => max (pp a) 0
/-- `max p pminf` for the corrected envelope -/
noncomputable def pEv (dm K0 : ℕ) (c : ℝ) (κ pp p : ℝ → ℝ) : ℝ → ℝ := fun a =>
  max (p a) (pminf dm K0 (kap1 κ) (Whf c (kap1 κ)) (fun a => ppp pp a + 1) a)

theorem IP_max {f g : ℝ → ℝ} (hf : IP f) (hg : IP g) : IP (fun a => max (f a) (g a)) := by
  refine IP.mono (IP.add hf.abs hg.abs) (Ev.of_all fun a _ _ => ?_)
  have h1 : |max (f a) (g a)| ≤ |f a| + |g a| := by
    rcases max_choice (f a) (g a) with h | h <;> rw [h]
    · linarith [abs_nonneg (g a)]
    · linarith [abs_nonneg (f a)]
  exact h1.trans (le_abs_self _)

theorem IsPolylog_kap1 {κ : ℝ → ℝ} (h : IsPolylog κ) : IsPolylog (kap1 κ) :=
  isPolylog_iff.mpr (IP_max (isPolylog_iff.mp h) (IP.const 1))

theorem IsPolylog_ppp {pp : ℝ → ℝ} (h : IsPolylog pp) : IsPolylog (ppp pp) :=
  isPolylog_iff.mpr (IP_max (isPolylog_iff.mp h) (IP.const 0))

theorem IsPolylog_Rp {R : ℝ → ℕ} (h : IsPolylog (fun a => (R a : ℝ))) : IsPolylog (fun a => (Rp R a : ℝ)) := by
  have := IP_max (isPolylog_iff.mp h) (IP.const 1)
  refine isPolylog_iff.mpr (this.mono (Ev.of_all fun a _ _ => ?_))
  simp [Rp]

theorem IsPolylog_pEv {dm K0 : ℕ} {c : ℝ} {κ pp p : ℝ → ℝ} (hκ : IsPolylog κ) (hpp : IsPolylog pp)
    (hp : IsPolylog p) : IsPolylog (pEv dm K0 c κ pp p) := by
  refine isPolylog_iff.mpr (IP_max (isPolylog_iff.mp hp) ?_)
  have hk := isPolylog_iff.mp (IsPolylog_kap1 hκ)
  have hq := isPolylog_iff.mp (IsPolylog_ppp hpp)
  exact IP_pmin hk (IP_Whf hk) (IP.add hq (IP.const 1))

theorem theoremF_block_ev (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (E2 : LieEst2 Lg) :
    ∃ C0 C0' C1 : ℝ, 0 < C0 ∧ 0 < C0' ∧ 0 < C1 ∧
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
:= by
  obtain ⟨C0, C0', C1, hC0, hC0', hC1, hB⟩ := theoremF_block_pos Lg E E3 hρ E2
  refine ⟨C0, C0', C1, hC0, hC0', hC1, ?_⟩
  intro K0 κ pp p R hκ hR hpp hp hev
  obtain ⟨a1, ha1, hev⟩ := hev
  obtain ⟨a₀, ha₀, hall⟩ := hB K0 (kap1 κ) (ppp pp) (pEv (finrank ℝ Lg.𝔤) K0 (1 + C0 + C0' + C1) κ pp p) (Rp R)
    (IsPolylog_kap1 hκ) (IsPolylog_Rp hR) (IsPolylog_ppp hpp) (IsPolylog_pEv hκ hpp hp)
    (fun a _ _ => le_max_right _ _) (fun a _ _ => le_max_right _ _) (fun a _ _ => le_max_right _ _)
    (fun a _ _ => le_max_right _ _)
  refine ⟨min a₀ a1, lt_min ha₀ ha1, fun a ha h1 => ?_⟩
  have h1a : a < a₀ := lt_of_lt_of_le h1 (min_le_left _ _)
  have h1b : a < a1 := lt_of_lt_of_le h1 (min_le_right _ _)
  obtain ⟨hk1, hR1, hpp0, hpm⟩ := hev a ha h1b
  have e1 : kap1 κ a = κ a := max_eq_left hk1
  have e2 : Rp R a = R a := max_eq_left hR1
  have e3 : ppp pp a = pp a := max_eq_left hpp0
  refine ⟨⟨e1, e2, e3, ?_⟩, hall a ha h1a⟩
  show max (p a) (pminf (finrank ℝ Lg.𝔤) K0 (kap1 κ) (Whf (1 + C0 + C0' + C1) (kap1 κ)) (fun a => ppp pp a + 1) a) = p a
  refine max_eq_left ?_
  simp only [pminf, Whf, e1, e3]
  simpa only [pminf, Whf] using hpm

end NumSat
end UVLean
