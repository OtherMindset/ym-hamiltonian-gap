/- `Z_m > 0` (hypothesis `hpos` of `SL_U1_of_doubling`): a continuous, strictly positive integrand on a
   compact probability space. -/
import LongTable.ZGeneric

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

theorem cont_seam {m : ℕ} [NeZero m] (s : ZMod m) (e : Link L) :
    Continuous (fun p : (Sites L → G) × (ZMod m → Link L → G) => seam p.1 p.2 s e) := by
  unfold seam
  by_cases hs : s = -1
  · simp only [hs, ↓reduceIte]
    have h1 : Continuous (fun p : (Sites L → G) × (ZMod m → Link L → G) => gact p.1 (p.2 0)) :=
      continuous_gact_pair.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
    exact (continuous_apply e).comp h1
  · simp only [hs, ↓reduceIte]
    exact (continuous_apply e).comp ((continuous_apply (s + 1)).comp continuous_snd)

theorem Zm_pos (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam T : ℝ) (hT : 0 < T) (m : ℕ) [NeZero m] :
    0 < Zm D lam T L m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have ht : 0 < T / (m : ℝ) := by positivity
  set F : (Sites L → G) × (ZMod m → Link L → G) → ℝ := fun p =>
    (∏ s : ZMod m, ∏ e : Link L, D.p (T / m) ((p.2 s e)⁻¹ * seam p.1 p.2 s e)) *
      ∏ s : ZMod m, Real.exp (-(T / m) * lam * ∑ x : Sites L, D.f (plaq (p.2 s) x)) with hF
  have hcont : Continuous F := by
    refine Continuous.mul ?_ ?_
    · refine continuous_finsetProd _ fun s _ => continuous_finsetProd _ fun e _ => ?_
      have h1 : Continuous (fun p : (Sites L → G) × (ZMod m → Link L → G) => (p.2 s e)⁻¹ * seam p.1 p.2 s e) :=
        (show Continuous (fun p : (Sites L → G) × (ZMod m → Link L → G) => p.2 s e) from
          (continuous_apply e).comp ((continuous_apply s).comp continuous_snd)).inv.mul (cont_seam s e)
      exact (cont_p_slice D hK ht).comp h1
    · refine continuous_finsetProd _ fun s _ => ?_
      refine Real.continuous_exp.comp (continuous_const.mul ?_)
      refine continuous_finsetSum _ fun x _ => hP.cont.comp ?_
      have hu : Continuous (fun p : (Sites L → G) × (ZMod m → Link L → G) => p.2 s) :=
        (continuous_apply s).comp continuous_snd
      unfold plaq
      have hl : ∀ l : Link L, Continuous (fun p : (Sites L → G) × (ZMod m → Link L → G) => p.2 s l) :=
        fun l => (continuous_apply l).comp hu
      exact ((((hl _).mul (hl _)).mul (hl _).inv).mul (hl _).inv)
  have hpos : ∀ p, 0 < F p := fun p =>
    mul_pos (Finset.prod_pos fun s _ => Finset.prod_pos fun e _ => hK.pos _ ht _)
      (Finset.prod_pos fun s _ => Real.exp_pos _)
  obtain ⟨p0, -, hp0⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := (Sites L → G) × (ZMod m → Link L → G)))
    hcont.continuousOn
  obtain ⟨p1, -, hp1⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := (Sites L → G) × (ZMod m → Link L → G)))
    hcont.continuousOn
  set c := F p0
  set C := F p1
  have hc : 0 < c := hpos p0
  have hlow : ∀ p, c ≤ F p := fun p => hp0 (mem_univ p)
  have hup : ∀ p, F p ≤ C := fun p => hp1 (mem_univ p)
  set μ2 : Measure (ZMod m → Link L → G) := Measure.pi fun _ : ZMod m => Measure.pi fun _ : Link L => haarP G
  set ν2 : Measure (Sites L → G) := Measure.pi fun _ : Sites L => haarP G
  have : IsProbabilityMeasure μ2 := by infer_instance
  have : IsProbabilityMeasure ν2 := by infer_instance
  have hinner : ∀ h, c ≤ ∫ U, F (h, U) ∂μ2 := by
    intro h
    have hi : Integrable (fun U => F (h, U)) μ2 := by
      refine Integrable.mono' (integrable_const C) (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hpos _)]; exact hup _
    have := integral_mono (integrable_const c) hi (fun U => hlow (h, U))
    simpa using this
  have hI : Continuous (fun h => ∫ U, F (h, U) ∂μ2) := by
    refine continuous_parametric_integral_of_continuous (μ := μ2) (s := Set.univ)
      (f := fun (h : Sites L → G) (U : ZMod m → Link L → G) => F (h, U)) ?_ isCompact_univ |>.congr ?_
    · exact hcont.comp (continuous_fst.prodMk continuous_snd)
    · intro p; simp [μ2, Measure.restrict_univ]
  have hbd : ∀ h, ∫ U, F (h, U) ∂μ2 ≤ C := by
    intro h
    have hi : Integrable (fun U => F (h, U)) μ2 := by
      refine Integrable.mono' (integrable_const C) (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hpos _)]; exact hup _
    have := integral_mono hi (integrable_const C) (fun U => hup (h, U))
    simpa using this
  have hoi : Integrable (fun h => ∫ U, F (h, U) ∂μ2) ν2 := by
    refine Integrable.mono' (integrable_const C) hI.aestronglyMeasurable (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hc.le.trans (hinner h))]; exact hbd h
  have := integral_mono (integrable_const c) hoi hinner
  have hZ : Zm D lam T L m = ∫ h, ∫ U, F (h, U) ∂μ2 ∂ν2 := rfl
  rw [hZ]
  simp at this
  linarith

end
end UVLean
