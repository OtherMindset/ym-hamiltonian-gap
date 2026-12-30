/- Reply 21, job C (part 12): `C4`, conditioning of a Gaussian times `e^{-r}`.  No `sorry`. -/
import LongTable.S8c9

open MeasureTheory ENNReal

namespace UVLean
namespace Gauss
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
variable (H11 : E₁ →ₗ[ℝ] E₁) (H12 : E₂ →ₗ[ℝ] E₁) (H22 : E₂ →ₗ[ℝ] E₂) (l₁ : E₁) (l₂ : E₂)
  (r : E₁ × E₂ → ℝ)

/-- the conditional (unnormalised) density of `y` given `z` -/
noncomputable def gz (z : E₂) (y : E₁) : ℝ :=
  Real.exp (-(1 / 2) * qf H11 y - inner ℝ y (H12 z - l₁) - r (y, z))

/-- the marginal weight of `z` -/
noncomputable def cz (z : E₂) : ℝ :=
  Real.exp (-(1 / 2) * inner ℝ z (H22 z) + inner ℝ l₂ z)

/-- the joint unnormalised density `exp(-½⟨x,Hx⟩ + ⟨l,x⟩ - r(x))` with
`⟨x,Hx⟩ = ⟨y,H₁₁y⟩ + 2⟨y,H₁₂z⟩ + ⟨z,H₂₂z⟩` -/
noncomputable def Dj (y : E₁) (z : E₂) : ℝ :=
  Real.exp (-(1 / 2) * (qf H11 y + 2 * inner ℝ y (H12 z) + inner ℝ z (H22 z))
    + inner ℝ l₁ y + inner ℝ l₂ z - r (y, z))

theorem Dj_eq (y : E₁) (z : E₂) :
    Dj H11 H12 H22 l₁ l₂ r y z = gz H11 H12 l₁ r z y * cz H22 l₂ z := by
  unfold Dj gz cz
  rw [← Real.exp_add, inner_sub_right, real_inner_comm l₁ y]
  congr 1; ring

/-- the total mass of the joint density -/
noncomputable def Zj : ℝ≥0∞ :=
  ∫⁻ p : E₁ × E₂, ENNReal.ofReal (Dj H11 H12 H22 l₁ l₂ r p.1 p.2)

/-- the joint law `μ` -/
noncomputable def muJ : Measure (E₁ × E₂) :=
  (Zj H11 H12 H22 l₁ l₂ r)⁻¹ •
    (volume.prod volume).withDensity (fun p => ENNReal.ofReal (Dj H11 H12 H22 l₁ l₂ r p.1 p.2))

/-- the normalising constant of the conditional law of `y` given `z` -/
noncomputable def Zk (z : E₂) : ℝ≥0∞ := ∫⁻ y : E₁, ENNReal.ofReal (gz H11 H12 l₁ r z y)

/-- the conditional law `κ_z` of `y` given `z` -/
noncomputable def kap (z : E₂) : Measure E₁ :=
  (Zk H11 H12 l₁ r z)⁻¹ • volume.withDensity (fun y => ENNReal.ofReal (gz H11 H12 l₁ r z y))

variable {H11 H12 H22 l₁ l₂ r}

theorem measurable_gz (hr : Measurable r) :
    Measurable (fun p : E₁ × E₂ => gz H11 H12 l₁ r p.2 p.1) := by
  unfold gz qf
  have := measurable_qf H11
  have h2 : Measurable fun p : E₁ × E₂ => r (p.1, p.2) := hr
  fun_prop

theorem measurable_cz : Measurable (cz H22 l₂) := by unfold cz; fun_prop

theorem measurable_Dj (hr : Measurable r) :
    Measurable (fun p : E₁ × E₂ => ENNReal.ofReal (Dj H11 H12 H22 l₁ l₂ r p.1 p.2)) := by
  have : (fun p : E₁ × E₂ => Dj H11 H12 H22 l₁ l₂ r p.1 p.2) =
      fun p => gz H11 H12 l₁ r p.2 p.1 * cz H22 l₂ p.2 := funext (fun p => Dj_eq _ _ _ _ _ _ _ _)
  rw [show (fun p : E₁ × E₂ => ENNReal.ofReal (Dj H11 H12 H22 l₁ l₂ r p.1 p.2)) =
      fun p => ENNReal.ofReal (gz H11 H12 l₁ r p.2 p.1 * cz H22 l₂ p.2) by
        funext p; rw [Dj_eq]]
  exact ENNReal.measurable_ofReal.comp ((measurable_gz hr).mul (measurable_cz.comp measurable_snd))


theorem core_lintegral (hr : Measurable r) (F : E₁ × E₂ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ p, F p ∂((volume.prod volume).withDensity
        (fun p => ENNReal.ofReal (Dj H11 H12 H22 l₁ l₂ r p.1 p.2))) =
      ∫⁻ z : E₂, (∫⁻ y : E₁, F (y, z) * ENNReal.ofReal (gz H11 H12 l₁ r z y)) *
        ENNReal.ofReal (cz H22 l₂ z) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_Dj hr) hF,
    lintegral_prod_symm _ (((measurable_Dj hr).mul hF).aemeasurable)]
  refine lintegral_congr (fun z => ?_)
  rw [← lintegral_mul_const _ (by
    have : Measurable fun y : E₁ => F (y, z) * ENNReal.ofReal (gz H11 H12 l₁ r z y) := by
      have h1 : Measurable fun y : E₁ => F (y, z) := hF.comp (measurable_id.prodMk measurable_const)
      have h2 : Measurable fun y : E₁ => ENNReal.ofReal (gz H11 H12 l₁ r z y) :=
        ENNReal.measurable_ofReal.comp ((measurable_gz hr).comp (measurable_id.prodMk measurable_const))
      exact h1.mul h2
    exact this)]
  refine lintegral_congr (fun y => ?_)
  simp only [Pi.mul_apply]
  rw [Dj_eq, ENNReal.ofReal_mul (by unfold gz; positivity)]
  ring

theorem gz_gauss (z : E₂) (y : E₁) (Hi : E₁ →ₗ[ℝ] E₁) (hHi : ∀ x, H11 (Hi x) = x)
    (hS : H11.IsSymmetric) :
    ENNReal.ofReal (gz H11 H12 l₁ r z y) =
      ENNReal.ofReal (Real.exp (1 / 2 * inner ℝ (Hi (H12 z - l₁)) (H12 z - l₁) - r (y, z))) *
        dens H11 (y + Hi (H12 z - l₁)) := by
  unfold gz dens qf
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  set b := H12 z - l₁ with hb
  have e1 : inner ℝ (y + Hi b) (H11 (y + Hi b)) =
      inner ℝ y (H11 y) + 2 * inner ℝ y b + inner ℝ (Hi b) b := by
    rw [map_add, hHi, inner_add_left, inner_add_right, inner_add_right]
    have h1 : inner ℝ (Hi b) (H11 y) = inner ℝ y b := by
      rw [← hS (Hi b) y, hHi, real_inner_comm]
    rw [h1]; ring
  rw [e1]; ring


theorem measurable_Zk (hr : Measurable r) : Measurable (Zk H11 H12 l₁ r) := by
  unfold Zk
  have : Measurable fun q : E₂ × E₁ => ENNReal.ofReal (gz H11 H12 l₁ r q.1 q.2) :=
    ENNReal.measurable_ofReal.comp ((measurable_gz hr).comp measurable_swap)
  exact this.lintegral_prod_right'

theorem Zk_pos_fin (hH : PD H11) (hr : Measurable r) (R : ℝ) (hrb : ∀ p, |r p| ≤ R) (z : E₂) :
    0 < Zk H11 H12 l₁ r z ∧ Zk H11 H12 l₁ r z < ⊤ := by
  obtain ⟨Hi, hHi, -⟩ := hH.exists_inv
  obtain ⟨hp, hf⟩ := Zl_pos_fin hH
  set b := H12 z - l₁
  set a := Hi b
  set c := (1 / 2 : ℝ) * inner ℝ (Hi b) b
  have hZ : ∀ y, ENNReal.ofReal (gz H11 H12 l₁ r z y) =
      ENNReal.ofReal (Real.exp (c - r (y, z))) * dens H11 (y + a) :=
    fun y => gz_gauss z y Hi hHi hH.symm
  have hsh : ∫⁻ y, dens H11 (y + a) = Zl H11 := by
    unfold Zl; exact lintegral_add_right_eq_self (fun y => dens H11 y) a
  have hdm : Measurable fun y : E₁ => dens H11 (y + a) := (measurable_dens H11).comp (measurable_id.add_const a)
  have hup : Zk H11 H12 l₁ r z ≤ ENNReal.ofReal (Real.exp (c + R)) * Zl H11 := by
    unfold Zk
    simp_rw [hZ]
    rw [← hsh, ← lintegral_const_mul _ hdm]
    refine lintegral_mono (fun y => ?_)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (by linarith [abs_le.1 (hrb (y, z))]))) le_rfl
  have hlo : ENNReal.ofReal (Real.exp (c - R)) * Zl H11 ≤ Zk H11 H12 l₁ r z := by
    unfold Zk
    simp_rw [hZ]
    rw [← hsh, ← lintegral_const_mul _ hdm]
    refine lintegral_mono (fun y => ?_)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (by linarith [abs_le.1 (hrb (y, z))]))) le_rfl
  constructor
  · refine lt_of_lt_of_le ?_ hlo
    exact ENNReal.mul_pos (by simp [Real.exp_pos]) hp.ne'
  · exact lt_of_le_of_lt hup (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)


theorem kap_prob (hH : PD H11) (hr : Measurable r) (R : ℝ) (hrb : ∀ p, |r p| ≤ R) (z : E₂) :
    IsProbabilityMeasure (kap H11 H12 l₁ r z) := by
  obtain ⟨h0, htop⟩ := Zk_pos_fin hH hr R hrb z (H12 := H12) (l₁ := l₁)
  constructor
  unfold kap
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have : ∫⁻ y, ENNReal.ofReal (gz H11 H12 l₁ r z y) = Zk H11 H12 l₁ r z := rfl
  rw [this, smul_eq_mul, ENNReal.inv_mul_cancel h0.ne' htop.ne]

theorem muJ_prob (hr : Measurable r) (hZ : 0 < Zj H11 H12 H22 l₁ l₂ r ∧ Zj H11 H12 H22 l₁ l₂ r < ⊤) :
    IsProbabilityMeasure (muJ H11 H12 H22 l₁ l₂ r) := by
  constructor
  unfold muJ
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have : ∫⁻ p : E₁ × E₂, ENNReal.ofReal (Dj H11 H12 H22 l₁ l₂ r p.1 p.2) ∂(volume.prod volume) =
      Zj H11 H12 H22 l₁ l₂ r := rfl
  rw [this, smul_eq_mul, ENNReal.inv_mul_cancel hZ.1.ne' hZ.2.ne]

/-- the marginal of `μ` on `z`, tested against `G` -/
theorem muJ_snd (hr : Measurable r) (G : E₂ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, G z ∂((muJ H11 H12 H22 l₁ l₂ r).map Prod.snd) =
      (Zj H11 H12 H22 l₁ l₂ r)⁻¹ * ∫⁻ z : E₂, (G z * Zk H11 H12 l₁ r z) * ENNReal.ofReal (cz H22 l₂ z) := by
  rw [lintegral_map hG measurable_snd]
  unfold muJ
  rw [lintegral_smul_measure, core_lintegral hr (fun p => G p.2) (hG.comp measurable_snd)]
  congr 1
  refine lintegral_congr (fun z => ?_)
  congr 1
  unfold Zk
  exact lintegral_const_mul (G z) (ENNReal.measurable_ofReal.comp
    ((measurable_gz hr).comp (measurable_id.prodMk measurable_const)))

/-- **C4**: conditioning.  For measurable `F ≥ 0`:
`∫ F dμ = ∫ (∫ F(y,z) κ_z(dy)) μ(dy′,dz)`, with `κ_z` the conditional law. -/
theorem disintegration (hH : PD H11) (hr : Measurable r) (R : ℝ) (hrb : ∀ p, |r p| ≤ R)
    (hZ : 0 < Zj H11 H12 H22 l₁ l₂ r ∧ Zj H11 H12 H22 l₁ l₂ r < ⊤)
    (F : E₁ × E₂ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ p, F p ∂(muJ H11 H12 H22 l₁ l₂ r) =
      ∫⁻ p, (∫⁻ y, F (y, p.2) ∂(kap H11 H12 l₁ r p.2)) ∂(muJ H11 H12 H22 l₁ l₂ r) := by
  have hgm : ∀ z, Measurable fun y : E₁ => ENNReal.ofReal (gz H11 H12 l₁ r z y) := fun z =>
    ENNReal.measurable_ofReal.comp ((measurable_gz hr).comp (measurable_id.prodMk measurable_const))
  have hFm : ∀ z, Measurable fun y : E₁ => F (y, z) := fun z =>
    hF.comp (measurable_id.prodMk measurable_const)
  set Iz : E₂ → ℝ≥0∞ := fun z => ∫⁻ y, F (y, z) * ENNReal.ofReal (gz H11 H12 l₁ r z y) with hIz
  have hIm : Measurable Iz := by
    have : Measurable fun q : E₂ × E₁ => F (q.2, q.1) * ENNReal.ofReal (gz H11 H12 l₁ r q.1 q.2) :=
      (hF.comp (measurable_snd.prodMk measurable_fst)).mul
        (ENNReal.measurable_ofReal.comp ((measurable_gz hr).comp measurable_swap))
    exact this.lintegral_prod_right'
  have hZk := fun z => Zk_pos_fin hH hr R hrb z (H12 := H12) (l₁ := l₁)
  have hPhi : ∀ z, ∫⁻ y, F (y, z) ∂(kap H11 H12 l₁ r z) = (Zk H11 H12 l₁ r z)⁻¹ * Iz z := by
    intro z
    unfold kap
    rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (hgm z) (hFm z)]
    simp only [smul_eq_mul, Pi.mul_apply, hIz]
    congr 1
    exact lintegral_congr (fun y => mul_comm _ _)
  have hPm : Measurable fun z => ∫⁻ y, F (y, z) ∂(kap H11 H12 l₁ r z) := by
    simp_rw [hPhi]
    exact (measurable_Zk hr).inv.mul hIm
  rw [← lintegral_map (f := fun z => ∫⁻ y, F (y, z) ∂(kap H11 H12 l₁ r z)) hPm measurable_snd,
    muJ_snd hr _ hPm]
  have hL : ∫⁻ p, F p ∂(muJ H11 H12 H22 l₁ l₂ r) =
      (Zj H11 H12 H22 l₁ l₂ r)⁻¹ * ∫⁻ z : E₂, Iz z * ENNReal.ofReal (cz H22 l₂ z) := by
    unfold muJ
    rw [lintegral_smul_measure, core_lintegral hr F hF]
    rfl
  rw [hL]
  congr 1
  refine lintegral_congr (fun z => ?_)
  rw [hPhi z]
  calc Iz z * ENNReal.ofReal (cz H22 l₂ z)
      = ((Zk H11 H12 l₁ r z)⁻¹ * Zk H11 H12 l₁ r z) * (Iz z * ENNReal.ofReal (cz H22 l₂ z)) := by
        rw [ENNReal.inv_mul_cancel (hZk z).1.ne' (hZk z).2.ne, one_mul]
    _ = _ := by ring

end

end Gauss
end UVLean
