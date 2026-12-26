/- `GaussData`, the slab functions and their per-slab inequalities. -/
import LongTable.DoublingA
import LongTable.FreeBounds

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

/-- Distance data for Lemma SL. -/
structure GaussData (D : Gauge G) (sd : SliceData D) where
  d : G → ℝ
  cont : Continuous d
  nonneg : ∀ g, 0 ≤ d g
  dd_le : ∀ g, sd.dd g ≤ d g
  t0 : ℝ
  t0_pos : 0 < t0
  CG : ℝ
  one_le : 1 ≤ CG
  gauss : ∀ t, 0 < t → t ≤ t0 → ∀ g, D.p t g * Real.exp (d g ^ 2 / (8 * t)) ≤ CG * D.p (4 * t) g

theorem cont_Sact (D : Gauge G) (hP : PlaqFacts D) : Continuous (Sact (L := L) D) := by
  unfold Sact
  refine continuous_finsetSum _ fun x _ => hP.cont.comp ?_
  unfold plaq
  have hl : ∀ l : Link L, Continuous (fun U : Link L → G => U l) := fun l => continuous_apply l
  exact ((((hl _).mul (hl _)).mul (hl _).inv).mul (hl _).inv)

variable {D : Gauge G} {sd : SliceData D} (gd : GaussData D sd)

/-- One slab: the three functions of `p = ((U,(Y,h)),V)`. -/
noncomputable def dl (p : SlabIn L G × (Link L → G)) : ℝ :=
  ∑ e : Link L, gd.d ((p.1.1 e)⁻¹ * p.1.2.1 e)

noncomputable def w2 (t : ℝ) (p : SlabIn L G × (Link L → G)) : ℝ :=
  ∑ e : Link L, (gd.d ((p.1.1 e)⁻¹ * p.1.2.1 e) ^ 2 / (8 * t) + gd.d ((p.1.2.1 e)⁻¹ * gact p.1.2.2 p.2 e) ^ 2 / (8 * t))

theorem cont_dl : Continuous (dl (L := L) gd) := by
  unfold dl
  refine continuous_finsetSum _ fun e _ => gd.cont.comp ?_
  exact ((continuous_apply e).comp (continuous_fst.comp continuous_fst)).inv.mul
    ((continuous_apply e).comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))

theorem cont_w2 (t : ℝ) : Continuous (w2 (L := L) gd t) := by
  unfold w2
  refine continuous_finsetSum _ fun e _ => ?_
  have h1 : Continuous (fun p : SlabIn L G × (Link L → G) => gd.d ((p.1.1 e)⁻¹ * p.1.2.1 e)) :=
    gd.cont.comp (((continuous_apply e).comp (continuous_fst.comp continuous_fst)).inv.mul
      ((continuous_apply e).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))))
  have h2 : Continuous (fun p : SlabIn L G × (Link L → G) => gd.d ((p.1.2.1 e)⁻¹ * gact p.1.2.2 p.2 e)) := by
    refine gd.cont.comp ?_
    have hg : Continuous (fun p : SlabIn L G × (Link L → G) => gact p.1.2.2 p.2) :=
      continuous_gact_pair.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
    exact ((continuous_apply e).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).inv.mul
      ((continuous_apply e).comp hg)
  exact ((h1.pow 2).div_const _).add ((h2.pow 2).div_const _)

/-- Link-by-link Gauss: `q_t(U,Y) e^{Σ d²/8t} ≤ CG^{2L²} q_{4t}(U,Y)`. -/
theorem qf_gauss (D : Gauge G) (hK : KernelFacts D) (sd : SliceData D) (gd : GaussData D sd) {t : ℝ} (ht : 0 < t) (ht0 : t ≤ gd.t0) (U Y : Link L → G) :
    qf D t U Y * Real.exp (∑ e : Link L, gd.d ((U e)⁻¹ * Y e) ^ 2 / (8 * t))
      ≤ gd.CG ^ (2 * L ^ 2) * qf D (4 * t) U Y := by
  unfold qf
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun e : Link L => D.p t ((U e)⁻¹ * Y e) * Real.exp (gd.d ((U e)⁻¹ * Y e) ^ 2 / (8 * t)))
    (g := fun e : Link L => gd.CG * D.p (4 * t) ((U e)⁻¹ * Y e))
    (fun e _ => mul_nonneg (hK.pos t ht _).le (Real.exp_pos _).le)
    (fun e _ => gd.gauss t ht ht0 _)
  rw [Finset.prod_mul_distrib] at h
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_link] at h
  rw [Finset.prod_mul_distrib]
  convert h using 2

end
end UVLean
