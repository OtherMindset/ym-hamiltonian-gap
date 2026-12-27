/- Section 7, job C (part 17): the new local term `ω₁` and its class data.  No `sorry`. -/
import LongTable.S7c16

open Finset MeasureTheory

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

theorem plaq_links (R : ℕ) (w : Fin 3 → ℕ) (I : Fin 3) (h : plaqInCube R w I) :
    ((∀ i, w i ≤ R) ∧ w (planeDirs I).1 < R) ∧
    ((∀ i, (w + Pi.single (planeDirs I).1 (1 : ℕ) : Fin 3 → ℕ) i ≤ R) ∧
      (w + Pi.single (planeDirs I).1 (1 : ℕ) : Fin 3 → ℕ) (planeDirs I).2 < R) ∧
    ((∀ i, (w + Pi.single (planeDirs I).2 (1 : ℕ) : Fin 3 → ℕ) i ≤ R) ∧
      (w + Pi.single (planeDirs I).2 (1 : ℕ) : Fin 3 → ℕ) (planeDirs I).1 < R) ∧
    ((∀ i, w i ≤ R) ∧ w (planeDirs I).2 < R) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hne := planeDirs_ne I
  refine ⟨⟨h1, h2⟩, ⟨fun i => ?_, ?_⟩, ⟨fun i => ?_, ?_⟩, ⟨h1, h3⟩⟩
  · have := h1 i
    simp only [Pi.add_apply, Pi.single_apply]; split_ifs with hi <;> [(subst hi; omega); omega]
  · simp only [Pi.add_apply, Pi.single_apply]; rw [if_neg (Ne.symm hne)]; omega
  · have := h1 i
    simp only [Pi.add_apply, Pi.single_apply]; split_ifs with hi <;> [(subst hi; omega); omega]
  · simp only [Pi.add_apply, Pi.single_apply]; rw [if_neg hne]; omega

/-- the restriction of a cube configuration to a smaller cube -/
def subC {R W : ℕ} (hRW : R ≤ W) (c : CubeLink W → G) : CubeLink R → G :=
  fun l => c ⟨l.1, ⟨fun i => le_trans (l.2.1 i) hRW, lt_of_lt_of_le l.2.2 hRW⟩⟩

theorem extC_subC {R W : ℕ} (hRW : R ≤ W) (c : CubeLink W → G) (p : (Fin 3 → ℕ) × Fin 3)
    (hp : (∀ i, p.1 i ≤ R) ∧ p.1 p.2 < R) : extC (subC hRW c) p = extC c p := by
  unfold extC
  have hp' : (∀ i, p.1 i ≤ W) ∧ p.1 p.2 < W := ⟨fun i => le_trans (hp.1 i) hRW, lt_of_lt_of_le hp.2 hRW⟩
  rw [dif_pos hp, dif_pos hp']
  rfl

theorem holC_subC {R W : ℕ} (hRW : R ≤ W) (c : CubeLink W → G) (w : Fin 3 → ℕ) (I : Fin 3)
    (h : plaqInCube R w I) : holC (subC hRW c) w I = holC c w I := by
  obtain ⟨a1, a2, a3, a4⟩ := plaq_links R w I h
  unfold holC
  rw [extC_subC hRW c _ a1, extC_subC hRW c _ a2, extC_subC hRW c _ a3, extC_subC hRW c _ a4]

theorem extC_gact {R : ℕ} (h : (Fin 3 → ℕ) → G) (c : CubeLink R → G) (p : (Fin 3 → ℕ) × Fin 3)
    (hp : (∀ i, p.1 i ≤ R) ∧ p.1 p.2 < R) :
    extC (gactC h c) p = h p.1 * extC c p * (h (p.1 + Pi.single p.2 (1 : ℕ) : Fin 3 → ℕ))⁻¹ := by
  unfold extC
  rw [dif_pos hp, dif_pos hp]
  rfl

theorem holC_gact {R : ℕ} (h : (Fin 3 → ℕ) → G) (c : CubeLink R → G) (w : Fin 3 → ℕ) (I : Fin 3)
    (hw : plaqInCube R w I) : holC (gactC h c) w I = h w * holC c w I * (h w)⁻¹ := by
  obtain ⟨a1, a2, a3, a4⟩ := plaq_links R w I hw
  have hne := planeDirs_ne I
  unfold holC
  rw [extC_gact h c _ a1, extC_gact h c _ a2, extC_gact h c _ a3, extC_gact h c _ a4]
  simp only
  have s1 : w + Pi.single (planeDirs I).1 (1 : ℕ) + Pi.single (planeDirs I).2 (1 : ℕ) =
      w + Pi.single (planeDirs I).2 (1 : ℕ) + Pi.single (planeDirs I).1 (1 : ℕ) := add_right_comm _ _ _
  rw [s1]
  group

theorem holC_inv {R : ℕ} (hc : ∀ a b : G, a * b = b * a) (c : CubeLink R → G) (w : Fin 3 → ℕ) (I : Fin 3) :
    holC (fun l => (c l)⁻¹) w I = (holC c w I)⁻¹ := by
  letI : CommGroup G := { ‹Group G› with mul_comm := hc }
  unfold holC
  simp only [extC_inv, mul_inv_rev, inv_inv]
  ac_rfl

theorem GoodC_gact (Lg : LieData G) {R : ℕ} (p g : ℝ) (h : (Fin 3 → ℕ) → G) (c : CubeLink R → G) :
    GoodC Lg R p g (gactC h c) ↔ GoodC Lg R p g c := by
  have key : ∀ (h : (Fin 3 → ℕ) → G) (c : CubeLink R → G), GoodC Lg R p g c → GoodC Lg R p g (gactC h c) := by
    intro h c hg w I hw
    rw [holC_gact h c w I hw, Lg.dist1_conj, Fhol_conj, LinearIsometryEquiv.norm_map]
    exact hg w I hw
  refine ⟨fun hg => ?_, key h c⟩
  have := key (fun x => (h x)⁻¹) (gactC h c) hg
  have e : gactC (fun x => (h x)⁻¹) (gactC h c) = c := by
    funext l; unfold gactC; simp only []; group
  rwa [e] at this

theorem GoodC_inv (Lg : LieData G) (hc : ∀ a b : G, a * b = b * a) {R : ℕ} (p g : ℝ) (c : CubeLink R → G) :
    GoodC Lg R p g (fun l => (c l)⁻¹) ↔ GoodC Lg R p g c := by
  have key : ∀ c : CubeLink R → G, GoodC Lg R p g c → GoodC Lg R p g (fun l => (c l)⁻¹) := by
    intro c hg w I hw
    rw [holC_inv hc, Lg.dist1_inv, Fhol_inv, norm_neg]
    exact hg w I hw
  refine ⟨fun hg => ?_, key c⟩
  have := key _ hg
  simpa using this

theorem GoodC_sub (Lg : LieData G) {R W : ℕ} (hRW : R ≤ W) (p g : ℝ) (c : CubeLink W → G)
    (hg : GoodC Lg W p g c) : GoodC Lg R p g (subC hRW c) := by
  intro w I hw
  rw [holC_subC hRW c w I hw]
  exact hg w I ⟨fun i => le_trans (hw.1 i) hRW, lt_of_lt_of_le hw.2.1 hRW, lt_of_lt_of_le hw.2.2 hRW⟩

theorem GoodC_one (Lg : LieData G) (R : ℕ) (p g : ℝ) (hpg : 0 ≤ p * g) :
    GoodC Lg R p g (fun _ => (1 : G)) := by
  intro w I hw
  have e : holC (fun _ : CubeLink R => (1 : G)) w I = 1 := by
    unfold holC
    have : ∀ q : (Fin 3 → ℕ) × Fin 3, extC (fun _ : CubeLink R => (1 : G)) q = 1 := by
      intro q; unfold extC; split_ifs <;> rfl
    simp [this]
  rw [e, Lg.dist1_one]
  have : Fhol Lg (1 : G) = 0 := by
    unfold Fhol
    rw [if_pos (by rw [Lg.dist1_one]; norm_num), Lg.Log_one]
  rw [this, norm_zero]
  exact ⟨by norm_num, hpg⟩

theorem measurableSet_good (Lg : LieData G) (W : ℕ) (p g : ℝ) :
    MeasurableSet {c : CubeLink W → G | GoodC Lg W p g c} := by
  have e : {c : CubeLink W → G | GoodC Lg W p g c} =
      ⋂ w : Fin 3 → ℕ, ⋂ I : Fin 3, {c | plaqInCube W w I → Lg.dist1 (holC c w I) < 1 / 4 ∧ ‖Fhol Lg (holC c w I)‖ ≤ p * g} := by
    ext c; simp [GoodC]
  rw [e]
  refine MeasurableSet.iInter (fun w => MeasurableSet.iInter (fun I => ?_))
  by_cases h : plaqInCube W w I
  · have hm : Measurable (fun c : CubeLink W → G => holC c w I) := by
      have : (fun c : CubeLink W → G => holC c w I) = fun c => holZ (extZ c) (fun i => (w i : ℤ)) I :=
        funext fun c => (holZ_extZ c w I).symm
      rw [this]; exact meas_holZ _ _
    have : {c : CubeLink W → G | plaqInCube W w I → Lg.dist1 (holC c w I) < 1 / 4 ∧ ‖Fhol Lg (holC c w I)‖ ≤ p * g}
        = {c | Lg.dist1 (holC c w I) < 1 / 4} ∩ {c | ‖Fhol Lg (holC c w I)‖ ≤ p * g} := by
      ext c; simp [h]
    rw [this]
    exact (measurableSet_lt (Lg.dist1_cont.measurable.comp hm) measurable_const).inter
      (measurableSet_le (((Fhol_meas Lg).comp hm).norm) measurable_const)
  · have : {c : CubeLink W → G | plaqInCube W w I → Lg.dist1 (holC c w I) < 1 / 4 ∧ ‖Fhol Lg (holC c w I)‖ ≤ p * g} = Set.univ := by
      ext c; simp [h]
    rw [this]; exact MeasurableSet.univ

open Classical in
/-- the new local term -/
noncomputable def omega1 (Lg : LieData G) {R W : ℕ} (hRW : R ≤ W) (p g : ℝ) (ω : (CubeLink R → G) → ℝ)
    (τ σ : Fin 3 → ZP → ℝ) (q : ZP) (c : CubeLink W → G) : ℝ :=
  if GoodC Lg W p g c then ω (subC hRW c) + (1 / (2 * g ^ 2)) * Ec Lg τ σ W q c else ω (fun _ => 1)

theorem omega1_one (Lg : LieData G) {R W : ℕ} (hRW : R ≤ W) (p g : ℝ) (hpg : 0 ≤ p * g)
    (ω : (CubeLink R → G) → ℝ) (τ σ : Fin 3 → ZP → ℝ) (q : ZP) :
    omega1 Lg hRW p g ω τ σ q (fun _ => 1) = ω (fun _ => 1) := by
  unfold omega1
  rw [if_pos (GoodC_one Lg W p g hpg)]
  have : subC hRW (fun _ : CubeLink W => (1 : G)) = fun _ => 1 := rfl
  rw [this]
  have : Ec Lg τ σ W q (fun _ => (1 : G)) = 0 := EZ_one Lg W τ σ q
  rw [this]; ring

end Cube7
end Lat3
end UVLean
