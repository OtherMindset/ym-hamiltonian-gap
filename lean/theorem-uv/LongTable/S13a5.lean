/- Reply 31, item 1: `theoremF_block` with positivity and integrability of the good-set integral.  No `sorry`. -/
import LongTable.S12t29
import LongTable.S13a4

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)

/-- `FConcl` together with integrability and positivity of the good-set integral -/
def FConclP {E : LieEst Lg} {E3 : LieEst3 Lg} {hρ : 1 ≤ Lg.ρ} (n' : Tor) [∀ i, NeZero (n' i)] (N : ℕ) [NeZero N]
    [∀ i, NeZero (n' i / N)] (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (s : ℝ) (Ns : NumS Lg E E3 hρ R m N s)
    (r k0 ϱ : ℕ) (g : ℝ) (p : ℝ)
    (hns0 : NumSReal Lg.ρ Ns.E.C Ns.κ Ns.W R N (4 * (2 * ((2 * ϱ + 1 : ℕ) : ℝ) * s)))
    (hWN : Ns.W + R + 1 ≤ N) (Vc : Conf (cn n' N) G)
    (jf : Lg.𝔤 → ℝ) (ω : (CubeLink R → G) → ℝ) (B : ℝ) : Prop :=
  GoodPos Lg R m g N r p jf ω (Ucfg N (1 : Link n' → G) Vc) Vc ∧
    FConcl Lg n' N R m s Ns r k0 ϱ g p hns0 hWN Vc jf ω B

end Blk
end Lat3
end UVLean

namespace UVLean
namespace NumSat
open Lat3 Blk UVLean.Params UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)

theorem theoremF_block_pos (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (E2 : LieEst2 Lg) :
    ∃ C0 C0' C1 : ℝ, 0 < C0 ∧ 0 < C0' ∧ 0 < C1 ∧
    ∀ (K0 : ℕ) (κ pp p : ℝ → ℝ) (R : ℝ → ℕ),
      IsPolylog κ → IsPolylog (fun a => (R a : ℝ)) → IsPolylog pp → IsPolylog p →
      (∀ a, 0 < a → a < 1 → 1 ≤ κ a) → (∀ a, 0 < a → a < 1 → 1 ≤ R a) → (∀ a, 0 < a → a < 1 → 0 ≤ pp a) →
      (∀ a, 0 < a → a < 1 →
        pminf (finrank ℝ Lg.𝔤) K0 κ (Whf (1 + C0 + C0' + C1) κ) (fun a => pp a + 1) a ≤ p a) →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
        ∀ (n' n : Tor) [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / NN a)], TorusOK a (NN a) n' n →
        ∀ m : Fin 3 → Fin 3 → ZP → ℝ, KernelOK (κ a) (R a) m →
        ∀ (jf : Lg.𝔤 → ℝ) (hjf : ∀ h X, jf (Lg.Ad h X) = jf X) (hjm : Measurable jf)
          (hj : ∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → |Real.log (jf y)| ≤ ‖y‖ ^ 2)
          (ω : (CubeLink (R a) → G) → ℝ) (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (hωm : Measurable ω)
          (η₀ : ℝ) (hη₀ : 0 ≤ η₀) (hωb : ∀ c, |ω c| ≤ η₀)
          (g : ℝ), 0 < g → (NN a : ℝ) ^ 2000 * (g + η₀) ≤ a ^ thetaOf a (NN a) →
        ∀ Vc : Conf (cn n' (NN a)) G, Vc ∈ Dgood Lg (cn n' (NN a)) (pp a) (Real.sqrt (NN a) * g) →
        ∃ (Ns : NumS Lg E E3 hρ (R a) m (NN a) (1 * (pp a * Real.sqrt (NN a) * g)))
          (hns0 : NumSReal Lg.ρ Ns.E.C Ns.κ Ns.W (R a) (NN a)
            (4 * (2 * ((2 * varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) κ) a) + 1 : ℕ) : ℝ) *
              (1 * (pp a * Real.sqrt (NN a) * g)))))
          (hWN : Ns.W + R a + 1 ≤ NN a),
          Ns.κ = κ a ∧ Ns.W = Wf κ R a ∧
          FConclP Lg n' (NN a) (R a) m (1 * (pp a * Real.sqrt (NN a) * g)) Ns
            (rf K0 (Whf (1 + C0 + C0' + C1) κ) a) (k0f K0 ((eps : ℝ) / 5))
            (varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) κ) a)) g (p a) hns0 hWN Vc jf ω
            (a ^ (K0 + 1)) := by
  obtain ⟨C0, C0', C1, hC0, hC0', hC1, hF⟩ := theoremF_num_pos Lg E E3 hρ
  refine ⟨C0, C0', C1, hC0, hC0', hC1, ?_⟩
  intro K0 κ pp p R hκ hR hpp hp hκ1 hR1 hpp0 hpmin
  have hκ' := isPolylog_iff.mp hκ
  have hR' := isPolylog_iff.mp hR
  have hpp' := isPolylog_iff.mp hpp
  have hp' := isPolylog_iff.mp hp
  have heps : (0:ℝ) < (eps : ℝ) / 5 := by norm_num [eps, n1]
  have hcc : 0 ≤ 1 + C0 + C0' + C1 := by linarith
  obtain ⟨a1, ha1, hsat⟩ := Num_sat K0 ((eps : ℝ) / 5) heps (finrank ℝ Lg.𝔤) Lg.ρ E.C 1
    ((3 * finrank ℝ Lg.𝔤 + 3 : ℕ) : ℝ) C0 C0' C1 hρ E.C_ge zero_le_one (by positivity) hC0 hC0' hC1
    κ κ pp p R hκ'.toPL hκ'.toPL hpp'.toPL hp'.toPL hR'.toPL hκ1 (fun a ha ha1 => by linarith [hκ1 a ha ha1])
    hpp0 hR1 hpmin
  have hWhIP := IP_Whf (c := 1 + C0 + C0' + C1) hκ'
  have hside := side_ev (ϱ := fun a => varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) κ) a))
    (IP_varrho (IP_rf (K0 := K0) hWhIP (fun a ha ha1 => Whf_nonneg hcc ha ha1 (one_le_two_NN ha ha1)))).toPL
  obtain ⟨a2, ha2, hs2⟩ := Ev_to_a0 hside
  refine ⟨min (min a1 a2) 1, lt_min (lt_min ha1 ha2) one_pos, ?_⟩
  intro a ha hlt n' n _ _ hT m hm jf hjf hjm hj ω hω hωm η₀ hη₀ hωb g hg hgη Vc hV
  have ha1' : a < a1 := lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_left _ _))
  have ha2' : a < a2 := lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_right _ _))
  have ha1l : a < 1 := lt_of_lt_of_le hlt (min_le_right _ _)
  have hgη' : (NN a : ℝ) ^ 2000 * (g + η₀) ≤ a ^ ((eps : ℝ) / 5) := by
    simpa [thetaOf] using hgη
  obtain ⟨hNum, hbd⟩ := hsat a ha ha1' g η₀ hg hη₀ hgη' (Wf κ R a) (rf K0 (Whf (1 + C0 + C0' + C1) κ) a)
    (k0f K0 ((eps : ℝ) / 5)) (varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) κ) a))
    (A4f ((3 * finrank ℝ Lg.𝔤 + 3 : ℕ) : ℝ) a) (Real.sqrt (NN a)) _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hcells : ((n' 0 * n' 1 * n' 2 : ℕ) : ℝ) ≤ (1 / a) ^ 4 := by
    have h := hT.2.1
    unfold cells at h
    have e : a ^ (-4 : ℤ) = (1 / a) ^ 4 := by rw [zpow_neg, one_div, inv_pow]; norm_cast
    rw [e] at h; exact h
  have hA4 : (3 * finrank ℝ Lg.𝔤 + 3) * (n' 0 * n' 1 * n' 2) ≤ A4f ((3 * finrank ℝ Lg.𝔤 + 3 : ℕ) : ℝ) a := by
    have h1 : (((3 * finrank ℝ Lg.𝔤 + 3) * (n' 0 * n' 1 * n' 2) : ℕ) : ℝ) ≤
        ((3 * finrank ℝ Lg.𝔤 + 3 : ℕ) : ℝ) * (1 / a) ^ 4 := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hcells (Nat.cast_nonneg _)
    have h2 := Nat.le_ceil (((3 * finrank ℝ Lg.𝔤 + 3 : ℕ) : ℝ) * (1 / a) ^ 4)
    exact_mod_cast h1.trans h2
  obtain ⟨hc1', hc2', hc3', hc4', hc5'⟩ := cards_le Lg n' (NN a)
  have hside' : ∀ i, NN a ∣ n' i ∧ NN a * (2 * varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) κ) a) + 3) ≤ n' i := by
    intro i
    have hni := (hT.1 i)
    refine ⟨⟨n i, hni⟩, ?_⟩
    have h1 := hs2 a ha ha2'
    have h2 := hT.2.2 i
    have h3 : (2 * varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) κ) a) + 3 : ℕ) ≤ n i := by
      have : ((2 * varrho (k0f K0 ((eps : ℝ) / 5)) (rf K0 (Whf (1 + C0 + C0' + C1) κ) a) + 3 : ℕ) : ℝ) ≤ (n i : ℝ) := by
        push_cast; exact h1.trans h2
      exact_mod_cast this
    rw [hni]; exact Nat.mul_le_mul_left _ h3
  have hsf := fun i => side_facts n' (NN a) (R a) _ _ _ hNum.hN16 hNum.hϱ hNum.hRN4 hside' i
  obtain ⟨hdg1, hdg2⟩ := dgood_hs Lg hρ hV
  have hs' : ∀ z I, Lg.dist1 (hol Vc z I) ≤ 1 * (pp a * Real.sqrt (NN a) * g) :=
    fun z I => (hdg1 z I).trans (le_of_eq (by ring))
  have hFv' : ∀ z I, ‖Fhol Lg (hol Vc z I)‖ ≤ pp a * Real.sqrt (NN a) * g :=
    fun z I => (hdg2 z I).trans (le_of_eq (by ring))
  have hs0 : (0:ℝ) ≤ 1 * (pp a * Real.sqrt (NN a) * g) := hNum.ns.hs0
  have hk := cellGauge_of Lg E (NN a) _ Vc _ hs0 hs' (fun i => (hsf i).2.2.2.2)
  set Ns := numS_of Lg E E3 hρ (R a) m (NN a) _ (κ a) (Wf κ R a) hm hNum.ns with hNs
  refine ⟨Ns, hNum.ns0, hNum.hWN, rfl, rfl, ?_⟩
  obtain ⟨hGP, ε, hε, heq⟩ := hF n' (NN a) (R a) m _ Ns (g := g) (hNum := hNum) (hside := hside')
    (hAs := hc1'.trans hA4) (hAl := hc2'.trans hA4) (hAf := hc3'.trans hA4) (hAc := hc4'.trans hA4)
    (hAd := hc5'.trans hA4) (hmM := fun I J d => Cov.abs_m_le hm I J d) (Vc := Vc) (hs := hs') (hFv := hFv')
    (hk := hk) (jf := jf) (hjf := hjf) (hjm := hjm) (hj := hj) (ω := ω) (hω := hω) (hωm := hωm) (hωb := hωb) (E2 := E2)
  exact ⟨hGP, ε, hε.trans hbd, heq⟩

end NumSat
end UVLean
