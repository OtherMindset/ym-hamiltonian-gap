/- Reply 33, job K3: the abstract K3. No `sorry`. -/
import LongTable.S13g5

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3
namespace K3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Lg : LieData G}
variable {Ex : Type} [Fintype Ex]

/-- **K3 (abstract)** -/
theorem K3_abstract (E : LieEst Lg) (E3 : LieEst3 Lg) (hJ : LieJac Lg)
    {a : (Ex → Lg.𝔤) → ℝ} (hPD : Gauss.PD a) {A : ℝ} (hA : 0 ≤ A)
    (haA : ∀ p q, |a p - a q| ≤ A * ‖p - q‖ * ‖p + q‖)
    {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G} (H : Hyp Lg g σ Y x v α)
    {F : (Ex → G) → ℝ} (hF : Measurable F) (hFb : ∀ k, |F k| ≤ 1)
    (hε : K3C Lg E * (A * (σ ^ 2 / g) * (Y + σ ^ 2 / g) + Fintype.card Ex * σ ^ 2) ≤ 1) :
    |Gauss.Eav volume a (fun y => F (htil Lg g x α (cEl Lg g x v α) y)) -
        Gauss.Eav volume a (fun y => F (fun e => Lg.expo (g • (y e + v e))))| ≤
      2 * (∫ y in {y : Ex → Lg.𝔤 | Y < ‖y‖}, Gauss.gw a y / Gauss.Zg volume a) +
        4 * (K3C Lg E * (A * (σ ^ 2 / g) * (Y + σ ^ 2 / g) + Fintype.card Ex * σ ^ 2)) := by
  obtain ⟨cG, j, hc, hj, hjb, hCV⟩ := CV Lg E3 Ex hJ
  have hZ := Gauss.Zg_pos' (volume : Measure (Ex → Lg.𝔤)) hPD
  obtain ⟨hpint, hpone⟩ := Gauss.normalised (volume : Measure (Ex → Lg.𝔤)) hPD
  set Z := Gauss.Zg (volume : Measure (Ex → Lg.𝔤)) a with hZdef
  set p : (Ex → Lg.𝔤) → ℝ := fun y => Gauss.gw a y / Z with hp
  have ha : Measurable a := hPD.cont.measurable
  have hp0 : ∀ y, 0 ≤ p y := fun y => by simp only [hp]; unfold Gauss.gw; positivity
  have hpm : Measurable p := by
    simp only [hp]; unfold Gauss.gw
    exact (Real.measurable_exp.comp ((ha.const_mul (1 / 2)).neg)).div_const _
  set η := etaK Lg E A σ g Y (Fintype.card Ex) with hη
  set ε := K3C Lg E * (A * (σ ^ 2 / g) * (Y + σ ^ 2 / g) + Fintype.card Ex * σ ^ 2) with hεdef
  have hη0 : 0 ≤ η := etaK_nonneg E hA H.g_pos H.Y_nonneg _
  have h2η : 2 * η ≤ ε := two_eta_le E hA H.g_pos H.Y_nonneg _
  have hη12 : η ≤ 1 / 2 := by linarith
  have hexp : Real.exp η ≤ 1 + 2 * η := exp_le_one_add_two hη0 hη12
  have hexp1 : 1 ≤ Real.exp η := Real.one_le_exp hη0
  -- the test function in [0,1]
  set u : (Ex → G) → ℝ := fun k => (F k + 1) / 2 with hu
  have hum : Measurable u := (hF.add_const 1).div_const 2
  have hu0 : ∀ k, 0 ≤ u k := fun k => by have := (abs_le.1 (hFb k)).1; simp only [hu]; linarith
  have hu1 : ∀ k, u k ≤ 1 := fun k => by have := (abs_le.1 (hFb k)).2; simp only [hu]; linarith
  have hFu : ∀ k, F k = 2 * u k - 1 := fun k => by simp only [hu]; ring
  have mE : Measurable (fun y : Ex → Lg.𝔤 => (fun e => Lg.expo (g • (v e + y e)) : Ex → G)) :=
    measurable_pi_iff.2 (fun e => Lg.expo_cont.measurable.comp
      ((measurable_const_smul g).comp ((measurable_pi_apply e).const_add _)))
  have hE2 : ∀ y : Ex → Lg.𝔤, (fun e => Lg.expo (g • (y e + v e))) = (fun e => Lg.expo (g • (v e + y e))) := by
    intro y; funext e; rw [add_comm]
  -- functions
  set f1 : (Ex → Lg.𝔤) → ℝ := fun y => u (htil Lg g x α (cEl Lg g x v α) y) * p y with hf1
  set f2 : (Ex → Lg.𝔤) → ℝ := fun y => u (fun e => Lg.expo (g • (v e + y e))) * p y with hf2
  have mf1 : Measurable f1 := (hum.comp (meas_htil g x α _)).mul hpm
  have mf2 : Measurable f2 := (hum.comp mE).mul hpm
  have n1 : ∀ y, 0 ≤ f1 y := fun y => mul_nonneg (hu0 _) (hp0 y)
  have n2 : ∀ y, 0 ≤ f2 y := fun y => mul_nonneg (hu0 _) (hp0 y)
  have b1 : ∀ y, f1 y ≤ p y := fun y => mul_le_of_le_one_left (hp0 y) (hu1 _)
  have b2 : ∀ y, f2 y ≤ p y := fun y => mul_le_of_le_one_left (hp0 y) (hu1 _)
  have i1 : Integrable f1 volume := hpint.mono' mf1.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => by rw [Real.norm_of_nonneg (n1 y)]; exact b1 y))
  have i2 : Integrable f2 volume := hpint.mono' mf2.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => by rw [Real.norm_of_nonneg (n2 y)]; exact b2 y))
  -- Eav in terms of ∫ f
  have eav1 : Gauss.Eav volume a (fun y => F (htil Lg g x α (cEl Lg g x v α) y)) =
      2 * (∫ y, f1 y) - 1 := by
    unfold Gauss.Eav
    have : ∀ y, F (htil Lg g x α (cEl Lg g x v α) y) * (Gauss.gw a y / Gauss.Zg volume a) =
        2 * f1 y - p y := by
      intro y; rw [hFu]; simp only [hf1, hp]; ring
    simp_rw [this]
    rw [integral_sub (i1.const_mul 2) hpint, integral_const_mul]
    simp only [hp] at hpone ⊢
    rw [hpone]
  have eav2 : Gauss.Eav volume a (fun y => F (fun e => Lg.expo (g • (y e + v e)))) =
      2 * (∫ y, f2 y) - 1 := by
    unfold Gauss.Eav
    have : ∀ y, F (fun e => Lg.expo (g • (y e + v e))) * (Gauss.gw a y / Gauss.Zg volume a) =
        2 * f2 y - p y := by
      intro y; rw [hE2 y, hFu]; simp only [hf2, hp]; ring
    simp_rw [this]
    rw [integral_sub (i2.const_mul 2) hpint, integral_const_mul]
    simp only [hp] at hpone ⊢
    rw [hpone]
  -- the sets
  have mR1 : MeasurableSet {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y} := measurableSet_le measurable_norm measurable_const
  have mR2 := meas_Reg2 (Lg := Lg) g Y x v α (cEl Lg g x v α)
  set R2 := Reg2 Lg g Y x v α (cEl Lg g x v α) with hR2
  -- splitting
  obtain ⟨s1a, s1b⟩ := split_bounds hpint hpone mR1 mf1 n1 b1
  obtain ⟨s2a, s2b⟩ := split_bounds hpint hpone mR2 mf2 n2 b2
  -- t
  have ht : ∫ y in {y : Ex → Lg.𝔤 | Y < ‖y‖}, p y = 1 - ∫ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, p y := by
    have e1 := integral_add_compl mR1 hpint
    have e2 : ({y : Ex → Lg.𝔤 | ‖y‖ ≤ Y})ᶜ = {y : Ex → Lg.𝔤 | Y < ‖y‖} := by ext y; simp
    rw [e2] at e1
    linarith
  -- comparison for u and for 1
  have rc := real_compare hc hj hCV hjb ha hZ hpint hA haA E E3 H hum hu0 hu1
  have rc1 := real_compare hc hj hCV hjb ha hZ hpint hA haA E E3 H
    (u := fun _ => (1 : ℝ)) measurable_const (fun _ => zero_le_one) (fun _ => le_refl _)
  simp only [one_mul] at rc1
  have q1le : ∫ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, p y ≤ 1 := by
    rw [← hpone]; exact setIntegral_le_integral hpint (Filter.Eventually.of_forall hp0)
  have q2le : ∫ y in R2, p y ≤ 1 := by
    rw [← hpone]; exact setIntegral_le_integral hpint (Filter.Eventually.of_forall hp0)
  have l1le : ∫ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, f1 y ≤ ∫ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, p y :=
    setIntegral_mono i1.integrableOn hpint.integrableOn b1
  have l2le : ∫ y in R2, f2 y ≤ ∫ y in R2, p y := setIntegral_mono i2.integrableOn hpint.integrableOn b2
  have l1nn : 0 ≤ ∫ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, f1 y := setIntegral_nonneg mR1 (fun y _ => n1 y)
  have l2nn : 0 ≤ ∫ y in R2, f2 y := setIntegral_nonneg mR2 (fun y _ => n2 y)
  have q1nn : 0 ≤ ∫ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, p y := setIntegral_nonneg mR1 (fun y _ => hp0 y)
  have q2nn : 0 ≤ ∫ y in R2, p y := setIntegral_nonneg mR2 (fun y _ => hp0 y)
  obtain ⟨c1, c2⟩ := rc
  obtain ⟨d1, d2⟩ := rc1
  set l1 := ∫ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, f1 y with hl1
  set l2 := ∫ y in R2, f2 y with hl2
  set q1 := ∫ y in {y : Ex → Lg.𝔤 | ‖y‖ ≤ Y}, p y with hq1
  set q2 := ∫ y in R2, p y with hq2
  have c1' : l1 ≤ Real.exp η * l2 := c1
  have c2' : l2 ≤ Real.exp η * l1 := c2
  have d1' : q1 ≤ Real.exp η * q2 := by simpa using d1
  have d2' : q2 ≤ Real.exp η * q1 := by simpa using d2
  have ee : Real.exp η - 1 ≤ 2 * η := by linarith
  have ee0 : 0 ≤ Real.exp η - 1 := by linarith
  -- |l1 - l2| ≤ 2η, q1 - q2 ≤ 2η
  have k1 : l1 - l2 ≤ 2 * η := by
    have : l1 - l2 ≤ (Real.exp η - 1) * l2 := by nlinarith
    have h' : (Real.exp η - 1) * l2 ≤ (Real.exp η - 1) * 1 :=
      mul_le_mul_of_nonneg_left (l2le.trans q2le) ee0
    linarith
  have k2 : l2 - l1 ≤ 2 * η := by
    have : l2 - l1 ≤ (Real.exp η - 1) * l1 := by nlinarith
    have h' : (Real.exp η - 1) * l1 ≤ (Real.exp η - 1) * 1 :=
      mul_le_mul_of_nonneg_left (l1le.trans q1le) ee0
    linarith
  have k3 : q1 - q2 ≤ 2 * η := by
    have : q1 - q2 ≤ (Real.exp η - 1) * q2 := by nlinarith
    have h' : (Real.exp η - 1) * q2 ≤ (Real.exp η - 1) * 1 :=
      mul_le_mul_of_nonneg_left q2le ee0
    linarith
  -- W1 - W2
  set W1 := ∫ y, f1 y with hW1
  set W2 := ∫ y, f2 y with hW2
  have w1 : W1 - W2 ≤ (∫ y in {y : Ex → Lg.𝔤 | Y < ‖y‖}, p y) + 2 * η := by
    linarith [s1a, s1b, s2a, s2b, k1, k2, k3, ht]
  have w2 : W2 - W1 ≤ (∫ y in {y : Ex → Lg.𝔤 | Y < ‖y‖}, p y) + 4 * η := by
    linarith [s1a, s1b, s2a, s2b, k1, k2, k3, ht]
  rw [eav1, eav2]
  have hab : |2 * W1 - 1 - (2 * W2 - 1)| ≤ 2 * ((∫ y in {y : Ex → Lg.𝔤 | Y < ‖y‖}, p y) + 4 * η) := by
    rw [abs_le]; constructor <;> linarith [w1, w2, hη0]
  have tnn : 0 ≤ ∫ y in {y : Ex → Lg.𝔤 | Y < ‖y‖}, p y := by
    linarith [ht, q1le, q1nn]
  calc _ ≤ _ := hab
    _ ≤ _ := by linarith [h2η, tnn]

end K3
end Lat3
end UVLean
