/- Reply 23, B2 (part 8): **B2**. No `sorry`. -/
import LongTable.S8m7

open MeasureTheory
open scoped ENNReal

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]

open Cube7

open Classical in
theorem measurable_Ucfg2 (N : ℕ) :
    Measurable (fun p : (Link n' → G) × Conf n G => Ucfg N p.1 p.2) := by
  refine measurable_pi_iff.2 (fun l => ?_)
  unfold Ucfg
  have m1 : Measurable (fun p : (Link n' → G) × Conf n G => p.1 l) :=
    (measurable_pi_apply l).comp measurable_fst
  have m2 : Measurable (fun p : (Link n' → G) × Conf n G => p.2 (cl N l)) :=
    (measurable_pi_apply (cl N l)).comp measurable_snd
  by_cases ht : isTree N l
  · simp only [if_pos ht]; exact measurable_const
  · by_cases hc : isCross N l
    · by_cases he : isEdge N l
      · simp only [if_neg ht, if_pos hc, if_pos he, one_mul]; exact m2
      · simp only [if_neg ht, if_pos hc, if_neg he]; exact m1.mul m2
    · simp only [if_neg ht, if_neg hc]; exact m1

/-- **B2** (reply 23). For measurable `φ ≥ 0` on `Conf n G` and measurable gauge-invariant `f ≥ 0`
on `Conf n' G`:
`∫ φ(dec U) f(U) dη'(U) = ∫ ∫ φ(V) f(U(h,V)) dη'(h) dη(V)`. -/
theorem B2 (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (φ : Conf n G → ℝ≥0∞) (hφ : Measurable φ) (f : Conf n' G → ℝ≥0∞) (hf : Measurable f)
    (hg : ∀ (g : Site n' → G) (U : Conf n' G), f (gact g U) = f U) :
    ∫⁻ U, φ (dec N h U) * f U ∂(eta n' G) =
      ∫⁻ V, ∫⁻ hh, φ V * f (Ucfg N hh V) ∂(eta n' G) ∂(eta n G) := by
  classical
  haveI : IsProbabilityMeasure (eta n' G) := by unfold eta; infer_instance
  haveI : IsProbabilityMeasure (eta n G) := by unfold eta; infer_instance
  let F : Conf n' G → ℝ≥0∞ := fun W =>
    φ (fun b : Link n => W (eLk N n' b)) * f (Ucfg (n := n) N W (fun b : Link n => W (eLk N n' b)))
  have mV : Measurable (fun W : Conf n' G => fun b : Link n => W (eLk N n' b)) :=
    measurable_pi_iff.2 (fun b => measurable_pi_apply _)
  have mF : Measurable F := by
    refine (hφ.comp mV).mul (hf.comp ?_)
    exact (measurable_Ucfg2 N).comp (measurable_id.prodMk mV)
  -- Step A
  have hA : ∀ U : Conf n' G, F (Theta (n := n) N h U) = φ (dec N h U) * f U := by
    intro U
    have hV : (fun b : Link n => Theta (n := n) N h U (eLk N n' b)) = dec N h U := by
      funext b
      rw [Theta_edge N hN h hn U _ (eLk_edge N hN h hn b), cl_eLk N hN h hn b]
    have hU : Ucfg N (Theta (n := n) N h U) (dec N h U) =
        gact (pathU (n := n) N U) U := by
      rw [Ucfg_congr_free N _ (hfree (n := n) N U (dec N h U)) _
        (fun l hl => Theta_free N h U l hl)]
      funext l
      exact (gauge_id N hN h hn U l).symm
    simp only [F, hV, hU, hg]
  -- Steps A, B
  have hB : ∫⁻ U, φ (dec N h U) * f U ∂(eta n' G) = ∫⁻ W, F W ∂(eta n' G) := by
    rw [← (Theta_mp (n := n) (G := G) N hN h hn).lintegral_comp mF]
    exact lintegral_congr (fun U => (hA U).symm)
  -- Step C
  have hC : ∀ (hh : Conf n' G) (V : Conf n G),
      F (Omega (n := n) N hh V) = φ V * f (Ucfg N hh V) := by
    intro hh V
    have hV : (fun b : Link n => Omega (n := n) N hh V (eLk N n' b)) = V := by
      funext b
      simp [Omega, eLk_edge N hN h hn b, cl_eLk N hN h hn b]
    have hU : Ucfg N (Omega (n := n) N hh V) V = Ucfg N hh V := by
      refine Ucfg_congr_free N _ _ V (fun l hl => ?_)
      simp [Omega, hl.2]
    simp only [F, hV, hU]
  have mpair : Measurable (fun p : Conf n' G × Conf n G => φ p.2 * f (Ucfg N p.1 p.2)) :=
    (hφ.comp measurable_snd).mul (hf.comp (measurable_Ucfg2 N))
  rw [hB, ← (Omega_mp (n := n) (G := G) N hN h hn).lintegral_comp mF]
  have : ∀ p : Conf n' G × Conf n G, F (Omega (n := n) N p.1 p.2) = φ p.2 * f (Ucfg N p.1 p.2) :=
    fun p => hC p.1 p.2
  simp only [this]
  exact lintegral_prod_symm _ mpair.aemeasurable

end Blk
end Lat3
end UVLean

#print axioms UVLean.Lat3.Blk.B2
