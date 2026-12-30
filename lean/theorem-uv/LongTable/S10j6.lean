/- Reply 22, A5, part 11: **A5**, the fibre integral. No `sorry`. -/
import LongTable.S10j5

open MeasureTheory
open scoped ENNReal

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]

open Classical in
/-- **A5** (the fibre integral).  After integrating out the tree and edge links (mass 1 each) and
changing variables `h_e = expo(g x_e)` on the free links:
`∫ 1[U(h,V) ∈ 𝒟(p g)] e^{-Φ(U(h,V))} Π dh_e
   = (c_G g^D)^{#Free} ∫_{𝒢(V)} exp(-(½ Q + Σ_z r̃_z)) dx`. -/
theorem A5 {R : ℕ} (E : LieEst Lg) (E2 : LieEst2 Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ)
    (cG : ℝ) (j : Lg.𝔤 → ℝ) (hcG : 0 < cG) (hjm : Measurable j)
    (hint : ∀ f : G → ENNReal, Measurable f →
      (∀ h, f h ≠ 0 → Lg.dist1 h < 1 / 4 ∧ ‖Lg.Log h‖ ≤ 1 / 8) →
      ∫⁻ h, f h ∂(haarP G) =
        ENNReal.ofReal cG * ∫⁻ y in {y : Lg.𝔤 | ‖y‖ ≤ 1 / 8}, f (Lg.expo y) * ENNReal.ofReal (j y))
    (hjb : ∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → 0 < j y ∧ |Real.log (j y)| ≤ ‖y‖ ^ 2)
    (κ : ℝ) (m : Fin 3 → Fin 3 → Cube7.ZP → ℝ) (hm : KernelOK κ R m)
    (ω : (CubeLink R → G) → ℝ) (hωm : Measurable ω)
    (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (V : Conf n G) (p g : ℝ) (hp : 0 ≤ p) (hg : 0 < g)
    (c1 : 16 * (N : ℝ) ^ 2 * (p * g) < 1 / 4)
    (c2 : Real.pi * Lg.ρ / 2 * (16 * (N : ℝ) ^ 2 * (p * g)) ≤ 1 / 8)
    (c3 : 8 * Real.pi * Lg.ρ * p ≤ (N : ℝ) ^ 2)
    (c4 : g * (N : ℝ) ^ 4 ≤ 1 / 8) :
    ∫⁻ hh, (Dgood Lg n' p g).indicator (fun U => ENNReal.ofReal (Real.exp (-Phi Lg g m ω U)))
        (Ucfg N hh V) ∂(eta n' G) =
      ENNReal.ofReal ((cG * g ^ Module.finrank ℝ Lg.𝔤) ^ Fintype.card (Xfree n' N)) *
        ∫⁻ x in Gset Lg N V p g,
          ENNReal.ofReal (Real.exp (-((1 / 2) * Ext.Qf Lg R m g (Ucfg N (1 : Link n' → G) V) (ext0 Lg N x) +
            ∑ z : Site n', Ext.rtz Lg N j m ω g (Ucfg N (1 : Link n' → G) V) (ext0 Lg N x) z)))
          ∂(Measure.pi fun _ : Xfree n' N => (volume : Measure Lg.𝔤)) := by
  classical
  set f : Conf n' G → ℝ≥0∞ := (Dgood Lg n' p g).indicator
    (fun U => ENNReal.ofReal (Real.exp (-Phi Lg g m ω U))) with hf
  have hfm : Measurable f :=
    Measurable.indicator (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_Phi Lg E2 g κ m hm ω hωm).neg))
      (Stmt2.measurableSet_Dgood Lg n' p g)
  rw [show ∫⁻ hh, f (Ucfg N hh V) ∂(eta n' G) = _ from A5_step1 N hN h hn V f hfm]
  set Bg : Set Lg.𝔤 := {x : Lg.𝔤 | ‖g • x‖ ≤ 1 / 8} with hBg
  have hBgm : MeasurableSet Bg := measurableSet_le (measurable_id.const_smul g).norm measurable_const
  -- support
  have hdist : ∀ hx : Xfree n' N → G, f (Ucfg N (ext1 N hx) V) ≠ 0 →
      ∀ e, Lg.dist1 (hx e) ≤ 16 * (N : ℝ) ^ 2 * (p * g) := by
    intro hx hne e
    have hmem : Ucfg N (ext1 N hx) V ∈ Dgood Lg n' p g := by
      by_contra hc; exact hne (by rw [hf, Set.indicator_of_notMem hc])
    have := free_dist_of_good Lg E hρ N hN h hn (ext1 N hx) V p g hp hg hmem e.1 e.2
    rwa [ext1_free] at this
  have hsupp : ∀ hx : Xfree n' N → G, f (Ucfg N (ext1 N hx) V) ≠ 0 → ∀ e, hx e ∈ Sexp Lg := by
    intro hx hne e
    have h1 := hdist hx hne e
    have h2 := Log_le_dist Lg (hx e) (lt_of_le_of_lt h1 c1)
    exact ⟨lt_of_le_of_lt h1 c1, h2.trans ((mul_le_mul_of_nonneg_left h1 (by
      have := Lg.ρ_pos; positivity)).trans c2)⟩
  have hmeasF : Measurable (fun hx : Xfree n' N → G => f (Ucfg N (ext1 N hx) V)) :=
    hfm.comp ((measurable_Ucfg2 (n := n) (n' := n') (G := G) N).comp
      ((measurable_ext1 (G := G) N).prodMk measurable_const))
  have hCV := haar_scaled Lg E3 cG j hcG hjm hint g hg
  have hSF : SigmaFinite (((volume : Measure Lg.𝔤).restrict Bg).withDensity
      (fun x => ENNReal.ofReal (cG * g ^ Module.finrank ℝ Lg.𝔤 * j (g • x)))) := inferInstance
  have hdm : Measurable (fun x : Lg.𝔤 => ENNReal.ofReal (cG * g ^ Module.finrank ℝ Lg.𝔤 * j (g • x))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul (hjm.comp (measurable_id.const_smul g))))
  have hΨ : Measurable (fun x : Lg.𝔤 => Lg.expo (g • x)) :=
    Lg.expo_cont.measurable.comp (measurable_id.const_smul g)
  rw [pi_CV ((volume : Measure Lg.𝔤).restrict Bg) (haarP G) (Sexp Lg) (measurableSet_Sexp Lg)
    (fun x : Lg.𝔤 => Lg.expo (g • x)) hΨ _ hdm hCV
    (fun hx : Xfree n' N → G => f (Ucfg N (ext1 N hx) V)) hmeasF hsupp]
  rw [← Measure.restrict_pi_pi (fun _ : Xfree n' N => (volume : Measure Lg.𝔤)) (fun _ => Bg)]
  set P : Set (Xfree n' N → Lg.𝔤) := Set.univ.pi (fun _ => Bg) with hP
  have hPm : MeasurableSet P := MeasurableSet.univ_pi fun _ => hBgm
  have hGm : MeasurableSet (Gset (n' := n') Lg N V p g) := measurableSet_Gset Lg N V p g
  have hgn : ∀ y : Lg.𝔤, ‖g • y‖ = g * ‖y‖ := fun y => by
    rw [norm_smul, Real.norm_of_nonneg hg.le]
  have hGP : Gset (n' := n') Lg N V p g ⊆ P := by
    intro x hx e _
    show ‖g • x e‖ ≤ 1 / 8
    rw [hgn]
    exact (mul_le_mul_of_nonneg_left (hx.1 e) hg.le).trans c4
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ x ∈ P, f (Ucfg N (ext1 N (fun i => Lg.expo (g • x i))) V) *
      ∏ i, ENNReal.ofReal (cG * g ^ Module.finrank ℝ Lg.𝔤 * j (g • x i)) =
      (Gset (n' := n') Lg N V p g).indicator (fun x =>
        ENNReal.ofReal ((cG * g ^ Module.finrank ℝ Lg.𝔤) ^ Fintype.card (Xfree n' N)) *
        ENNReal.ofReal (Real.exp (-((1 / 2) * Ext.Qf Lg R m g (Ucfg N (1 : Link n' → G) V) (ext0 Lg N x) +
            ∑ z : Site n', Ext.rtz Lg N j m ω g (Ucfg N (1 : Link n' → G) V) (ext0 Lg N x) z)))) x := by
    intro x hxP
    have hxB : ∀ e, ‖g • x e‖ ≤ 1 / 8 := fun e => hxP e (Set.mem_univ e)
    rw [Ucfg_ext Lg N g V x]
    by_cases hxG : x ∈ Gset (n' := n') Lg N V p g
    · rw [Set.indicator_of_mem hxG, hf, Set.indicator_of_mem hxG.2]
      exact A5_val Lg κ cG hcG j hjb m hm ω N V g hg x hxB hxG.1
    · rw [Set.indicator_of_notMem hxG]
      suffices hz : f (Ext.Uxv Lg g (Ucfg N (1 : Link n' → G) V) (ext0 Lg N x)) = 0 by rw [hz, zero_mul]
      by_contra hne
      apply hxG
      have hmem : Ext.Uxv Lg g (Ucfg N (1 : Link n' → G) V) (ext0 Lg N x) ∈ Dgood Lg n' p g := by
        by_contra hc; exact hne (by rw [hf, Set.indicator_of_notMem hc])
      refine ⟨fun e => ?_, hmem⟩
      have hne' : f (Ucfg N (ext1 N (fun i => Lg.expo (g • x i))) V) ≠ 0 := by
        rw [Ucfg_ext Lg N g V x]; exact hne
      have h1 := hdist _ hne' e
      have h2 := Log_le_dist Lg _ (lt_of_le_of_lt h1 c1)
      rw [E3.Log_expo _ (hxB e), hgn] at h2
      have h3 : g * ‖x e‖ ≤ g * (8 * Real.pi * Lg.ρ * p * (N : ℝ) ^ 2) := by
        refine h2.trans ?_
        calc Real.pi * Lg.ρ / 2 * Lg.dist1 (Lg.expo (g • x e))
            ≤ Real.pi * Lg.ρ / 2 * (16 * (N : ℝ) ^ 2 * (p * g)) :=
              mul_le_mul_of_nonneg_left h1 (by have := Lg.ρ_pos; positivity)
          _ = g * (8 * Real.pi * Lg.ρ * p * (N : ℝ) ^ 2) := by ring
      have h4 := le_of_mul_le_mul_left h3 hg
      calc ‖x e‖ ≤ 8 * Real.pi * Lg.ρ * p * (N : ℝ) ^ 2 := h4
        _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right c3 (by positivity)
        _ = (N : ℝ) ^ 4 := by ring
  rw [setLIntegral_congr_fun hPm key, lintegral_indicator hGm, Measure.restrict_restrict hGm,
    Set.inter_eq_left.2 hGP]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end Blk
end Lat3
end UVLean
