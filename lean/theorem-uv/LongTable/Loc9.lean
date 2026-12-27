/- Lemma 6.8 (i): locality of the local energy.  No `sorry`. -/
import LongTable.Loc8

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem final_alg {κ L Sall C1 Kc W : ℝ} {r : ℕ} (hκ : 1 ≤ κ) (hL : 1 ≤ L) (hW : 4 ≤ W) (hKc : 1 ≤ Kc)
    (hC1 : 0 < C1) (hS : 0 ≤ Sall) {nD nF nF' : ℝ} (h0 : 0 ≤ nD) (h1 : 0 ≤ nF) (h2 : 0 ≤ nF')
    (hD : nD ^ 2 ≤ 3 * (C1 * κ ^ 4 * (L * (69984 * Real.exp (((6 : ℝ) - r) / W) * κ ^ 4 * Sall))))
    (hF : nF ^ 2 ≤ 3 * (17496 * κ ^ 4 * Sall)) (hF' : nF' ^ 2 ≤ 3 * (17496 * κ ^ 4 * Sall))
    (hKc' : Kc = 3 * 69984 * C1 * 52488 + 1) :
    κ * nD * nF + κ * nF' * nD ≤ 6 * Kc * κ ^ 7 * L * Real.exp (-(r : ℝ) / (2 * W)) * Sall := by
  have hW0 : 0 < W := by linarith
  have hκ0 : 0 < κ := by linarith
  set E : ℝ := Real.exp (((6 : ℝ) - r) / W) with hE0
  have hEpos : 0 < E := Real.exp_pos _
  set B : ℝ := Kc * κ ^ 6 * L * Real.exp (((6 : ℝ) - r) / (2 * W)) * Sall with hB
  have hexp2 : Real.exp (((6 : ℝ) - r) / (2 * W)) ^ 2 = E := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Kc := by linarith
    positivity
  have hBB : 3 * (C1 * κ ^ 4 * (L * (69984 * E * κ ^ 4 * Sall))) * (3 * (17496 * κ ^ 4 * Sall)) ≤ B ^ 2 := by
    have e1 : B ^ 2 = Kc ^ 2 * (κ ^ 12 * L ^ 2 * E * Sall ^ 2) := by
      have : (Kc * κ ^ 6 * L * Real.exp (((6 : ℝ) - r) / (2 * W)) * Sall) ^ 2 =
          Kc ^ 2 * κ ^ 12 * L ^ 2 * Real.exp (((6 : ℝ) - r) / (2 * W)) ^ 2 * Sall ^ 2 := by ring
      rw [hB, this, hexp2]; ring
    have e2 : 3 * (C1 * κ ^ 4 * (L * (69984 * E * κ ^ 4 * Sall))) * (3 * (17496 * κ ^ 4 * Sall)) =
        (3 * 69984 * C1 * 52488) * (κ ^ 12 * L * E * Sall ^ 2) := by ring
    rw [e1, e2]
    have hM : 0 ≤ κ ^ 12 * L * E * Sall ^ 2 := by positivity
    have hK0 : 0 ≤ 3 * 69984 * C1 * 52488 := by positivity
    have hKK : 3 * 69984 * C1 * 52488 ≤ Kc ^ 2 := by nlinarith
    have hLL : κ ^ 12 * L * E * Sall ^ 2 ≤ κ ^ 12 * L ^ 2 * E * Sall ^ 2 := by
      have : 0 ≤ κ ^ 12 * E * Sall ^ 2 := by positivity
      nlinarith
    calc (3 * 69984 * C1 * 52488) * (κ ^ 12 * L * E * Sall ^ 2)
        ≤ Kc ^ 2 * (κ ^ 12 * L * E * Sall ^ 2) := by gcongr
      _ ≤ Kc ^ 2 * (κ ^ 12 * L ^ 2 * E * Sall ^ 2) := by gcongr
  have hprod1 : nD * nF ≤ B := prod_le h0 h1 hD hF hB0 hBB
  have hprod2 : nD * nF' ≤ B := prod_le h0 h2 hD hF' hB0 hBB
  have hBe : B ≤ 3 * (Kc * κ ^ 6 * L * Real.exp (-(r : ℝ) / (2 * W)) * Sall) := by
    have h1 : Real.exp (((6 : ℝ) - r) / (2 * W)) = Real.exp (3 / W) * Real.exp (-(r : ℝ) / (2 * W)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have h2 : Real.exp (3 / W) ≤ 3 := by
      apply exp_le_three; rw [div_le_one hW0]; linarith
    rw [hB, h1]
    have : 0 ≤ Kc * κ ^ 6 * L * Real.exp (-(r : ℝ) / (2 * W)) * Sall := by
      have : 0 ≤ Kc := by linarith
      positivity
    nlinarith [Real.exp_pos (-(r : ℝ) / (2 * W)), mul_le_mul_of_nonneg_right h2 this]
  have hfin : κ * nD * nF + κ * nF' * nD ≤ 2 * κ * B := by
    nlinarith [mul_le_mul_of_nonneg_left hprod1 hκ0.le, mul_le_mul_of_nonneg_left hprod2 hκ0.le]
  refine hfin.trans ?_
  have hκ7 : κ ^ 7 = κ * κ ^ 6 := by ring
  calc 2 * κ * B ≤ 2 * κ * (3 * (Kc * κ ^ 6 * L * Real.exp (-(r : ℝ) / (2 * W)) * Sall)) := by gcongr
    _ = 6 * Kc * κ ^ 7 * L * Real.exp (-(r : ℝ) / (2 * W)) * Sall := by rw [hκ7]; ring

theorem Fbound {n : Lat3.Tor} {N : ℕ} (hN : 1 ≤ N) (hd : ∀ j, N ∣ n j) (hge : ∀ j, 4 ≤ n j / N) {W : ℝ}
    (hW : 4 ≤ W) (c : CS n N) (Y₁ Y₂ : Finset (CS n N)) (hsub : Y₁ ⊆ Y₂) (hY₁ : ∀ c₁ ∈ Y₁, cdc c₁ c ≤ 1)
    (F : Lat3.Link n → ℝ) (T : ℝ)
    (hT : ∑ c₃ ∈ Y₂, ew N (2 * W) (iota N c 0) (iota N c₃ 0) ^ 2 * ∑ u ∈ plaqsOf N c₃, dT F u ^ 2 ≤ T) :
    dotP (plaqsY N Y₁) (dT F) (dT F) ≤ 3 * T := by
  have h1 : dotP (plaqsY N Y₁) (dT F) (dT F) = ∑ u ∈ plaqsY N Y₁, dT F u ^ 2 :=
    Finset.sum_congr rfl (fun u _ => by ring)
  rw [h1]
  refine (plaq_cover hN hd hge Y₁ (fun u => dT F u ^ 2) (fun _ => sq_nonneg _)).1.trans ?_
  have h2 : ∀ c₂ ∈ Y₁, ∑ u ∈ plaqsOf N c₂, dT F u ^ 2 ≤
      3 * (ew N (2 * W) (iota N c 0) (iota N c₂ 0) ^ 2 * ∑ u ∈ plaqsOf N c₂, dT F u ^ 2) := by
    intro c₂ hc₂
    have := (cell_low hN hd hge hW c c₂ (hY₁ c₂ hc₂)).1
    have h0 : 0 ≤ ∑ u ∈ plaqsOf N c₂, dT F u ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith
  calc ∑ c₂ ∈ Y₁, ∑ u ∈ plaqsOf N c₂, dT F u ^ 2
      ≤ ∑ c₂ ∈ Y₁, 3 * (ew N (2 * W) (iota N c 0) (iota N c₂ 0) ^ 2 * ∑ u ∈ plaqsOf N c₂, dT F u ^ 2) :=
        Finset.sum_le_sum h2
    _ = 3 * ∑ c₂ ∈ Y₁, ew N (2 * W) (iota N c 0) (iota N c₂ 0) ^ 2 * ∑ u ∈ plaqsOf N c₂, dT F u ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ 3 * ∑ c₂ ∈ Y₂, ew N (2 * W) (iota N c 0) (iota N c₂ 0) ^ 2 * ∑ u ∈ plaqsOf N c₂, dT F u ^ 2 := by
        gcongr
    _ ≤ 3 * T := by gcongr

/-- Lemma 6.8 (i): the local energies of two minimisers agree up to an exponentially small error
when the two cell sets agree within distance `r` of `c`. -/
theorem lemma68i : ∃ C0 C : ℝ, 0 < C0 ∧ 0 < C ∧ ∀ (n : Lat3.Tor) [∀ i, NeZero (n i)] (N : ℕ), 2 ≤ N →
    (∀ j, N ∣ n j) → (∀ j, 4 ≤ n j / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N → ∀ κ : ℝ, 1 ≤ κ →
    ∀ (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ),
    (∀ u v, m u v = m v u) → (∀ u v, R < dst u.1 v.1 → m u v = 0) →
    (∀ F, κ⁻¹ * dotP Finset.univ F F ≤ dotP Finset.univ F (mulP Finset.univ m F)) →
    (∀ F, dotP Finset.univ F (mulP Finset.univ m F) ≤ κ * dotP Finset.univ F F) →
    ∀ (A' : CS n N × Fin 3 → ℝ) (Y Y' : Finset (CS n N)) (c : CS n N), c ∈ Y → c ∈ Y' →
    ∀ r : ℕ, 8 ≤ r → (∀ c', cdc c c' ≤ r → (c' ∈ Y ↔ c' ∈ Y')) →
    ∀ (Ab Ab' : Lat3.Link n → ℝ),
    Feas N Y (fun e => Real.sqrt N * A' e) Ab → (∀ A, Feas N Y (fun e => Real.sqrt N * A' e) A → qf N Y m Ab ≤ qf N Y m A) →
    Feas N Y' (fun e => Real.sqrt N * A' e) Ab' → (∀ A, Feas N Y' (fun e => Real.sqrt N * A' e) A → qf N Y' m Ab' ≤ qf N Y' m A) →
    ∀ W : ℝ, C0 * κ ^ 2 * Real.log (2 * N) ≤ W →
    |ecell N Y m Ab c - ecell N Y' m Ab' c| ≤
      C * κ ^ 7 * Real.log (2 * N) * Real.exp (-(r : ℝ) / (2 * W)) *
        ∑ p ∈ CPY (Y ∪ Y'), Real.exp (-(cdc p.1 c : ℝ) / W) * dC A' p ^ 2 := by
  obtain ⟨C0a, C1, hC0a, hC1, Hcut⟩ := cut65b
  obtain ⟨C0b, hC0b, HT⟩ := Tbound
  set Kc : ℝ := 3 * 69984 * C1 * 52488 + 1 with hKc
  have hKc1 : 1 ≤ Kc := by have : 0 ≤ 3 * 69984 * C1 * 52488 := by positivity
                           linarith
  refine ⟨max (max C0a C0b) 4, 6 * Kc, lt_of_lt_of_le (by norm_num) (le_max_right _ _), by positivity, ?_⟩
  intro n _ N hN2 hd hge R hR hRN κ hκ m hsym hrange hlowG hupG A' Y Y' c hc hc' r hr hagree Ab Ab'
    hAb hmin hAb' hmin' W hW
  have hN1 : 1 ≤ N := by omega
  have hL1 : 1 ≤ Real.log (2 * N) := log_ge_one hN2
  set L := Real.log (2 * N) with hL
  have hκ0 : 0 < κ := by linarith
  have hκ2 : 1 ≤ κ ^ 2 := by nlinarith
  have hK : 1 ≤ κ ^ 2 * L := by nlinarith
  have hCW : (max (max C0a C0b) 4) * κ ^ 2 * L ≤ W := hW
  have hW4 : 4 ≤ W := by
    have h1 : 4 ≤ max (max C0a C0b) 4 := le_max_right _ _
    nlinarith
  have hW0 : 0 < W := by linarith
  have hWa : C0a * κ ^ 2 * L ≤ W := by
    have h1 : C0a ≤ max (max C0a C0b) 4 := (le_max_left _ _).trans (le_max_left _ _)
    have : 0 ≤ κ ^ 2 * L := by linarith
    nlinarith
  have hWb : C0b * κ ^ 2 * L ≤ W := by
    have h1 : C0b ≤ max (max C0a C0b) 4 := (le_max_right _ _).trans (le_max_left _ _)
    have : 0 ≤ κ ^ 2 * L := by linarith
    nlinarith
  have hRN' : R < N := R_lt_N hN2 hR hRN
  set a : CS n N × Fin 3 → ℝ := fun e => Real.sqrt N * A' e with ha
  have hres : ∀ P : Finset (Lat3.Site n × Fin 3),
      (∀ F, κ⁻¹ * dotP P F F ≤ dotP P F (mulP P m F)) ∧ (∀ F, dotP P F (mulP P m F) ≤ κ * dotP P F F) :=
    fun P => restrict_bounds P m κ hlowG hupG
  have hpsd : ∀ (P : Finset (Lat3.Site n × Fin 3)) F, 0 ≤ dotP P F (mulP P m F) := fun P F =>
    le_trans (mul_nonneg (inv_nonneg.mpr hκ0.le) (dotP_self_nonneg P F)) ((hres P).1 F)
  -- the cut-off region
  set Y₀ := Y.filter (fun c₁ => cdc c₁ c + 1 ≤ r) with hY₀
  have hY₀' : Y'.filter (fun c₁ => cdc c₁ c + 1 ≤ r) = Y₀ := by
    ext c₁
    simp only [hY₀, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hagree c₁ (by rw [cdc_symm]; omega)).mpr h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hagree c₁ (by rw [cdc_symm]; omega)).mp h1, h2⟩
  have hY₀Y : ∀ c₁ ∈ Y₀, c₁ ∈ Y := fun c₁ h => (Finset.mem_filter.mp h).1
  have hY₀Y' : ∀ c₁ ∈ Y₀, c₁ ∈ Y' := fun c₁ h => by
    rw [← hY₀'] at h; exact (Finset.mem_filter.mp h).1
  set S := Y₀.filter (fun c₁ => cdc c₁ c + 2 < r) with hS
  set Z := Y₀.filter (fun c₁ => ¬ (cdc c₁ c + 2 < r)) with hZ
  have hSZ : S ∪ Z = Y₀ := by
    ext x
    simp only [hS, hZ, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases h2 : cdc x c + 2 < r
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, h2⟩
  -- Euler-Lagrange equations
  have hEY : ∀ B, Adm N Y₀ S B → dotP (plaqsY N Y₀) (dT B) (mulP (plaqsY N Y₀) m (dT Ab)) = 0 :=
    E_local hN1 hd hge hRN' Y a m hsym hrange (fun F => hpsd _ F) Ab hAb hmin c r
  have hEY' : ∀ B, Adm N Y₀ S B → dotP (plaqsY N Y₀) (dT B) (mulP (plaqsY N Y₀) m (dT Ab')) = 0 := by
    have := E_local hN1 hd hge hRN' Y' a m hsym hrange (fun F => hpsd _ F) Ab' hAb' hmin' c r
    rw [hY₀'] at this
    exact this
  set X : Lat3.Link n → ℝ := fun l => Ab l - Ab' l with hX
  have hDX : ∀ u, dT X u = dT Ab u - dT Ab' u := fun u => by unfold dT; simp only [hX]; ring
  have hXadm : Adm N Y₀ (S ∪ Z) X := by
    rw [hSZ]
    exact feas_sub (fun c₁ h => hAb c₁ (hY₀Y c₁ h)) (fun c₁ h => hAb' c₁ (hY₀Y' c₁ h))
  have hE : ∀ B, Adm N Y₀ S B → dotP (plaqsY N Y₀) (dT B) (mulP (plaqsY N Y₀) m (dT X)) =
      dotP (plaqsY N Y₀) (dT B) (mulP (plaqsY N Y₀) m (fun _ => 0)) := by
    intro B hB
    have e1 : mulP (plaqsY N Y₀) m (dT X) =
        fun u => mulP (plaqsY N Y₀) m (dT Ab) u - mulP (plaqsY N Y₀) m (dT Ab') u := by
      funext u; unfold mulP
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [hDX v]; ring
    have e2 : dotP (plaqsY N Y₀) (dT B) (mulP (plaqsY N Y₀) m (fun _ => (0 : ℝ))) = 0 := by
      unfold dotP mulP; simp
    have e3 : dotP (plaqsY N Y₀) (dT B) (fun u => mulP (plaqsY N Y₀) m (dT Ab) u - mulP (plaqsY N Y₀) m (dT Ab') u) =
        dotP (plaqsY N Y₀) (dT B) (mulP (plaqsY N Y₀) m (dT Ab)) -
          dotP (plaqsY N Y₀) (dT B) (mulP (plaqsY N Y₀) m (dT Ab')) := by
      unfold dotP; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun u _ => by ring)
    rw [e2, e1, e3, hEY B hB, hEY' B hB]; ring
  have hcut := Hcut n N hN2 hd hge R hR hRN κ hκ Y₀ S Z m hsym hrange (hres _).1 (hres _).2 X hXadm
    (fun _ => 0) hE W hWa (ew N W (iota N c 0)) (ew_ok hN1 hW0 _)
  have hz : ∑ c₁ ∈ Y₀, ew N W (iota N c 0) (iota N c₁ 0) ^ 2 * ∑ u ∈ plaqsOf N c₁, (0 : ℝ) ^ 2 = 0 := by simp
  rw [hz, add_zero] at hcut
  -- the cells at distance at most one
  set Y₁ := Y.filter (fun c₁ => cdc c₁ c ≤ 1) with hY₁
  have hcc : cdc c c = 0 := by
    unfold cdc; exact Nat.le_zero.mp (Finset.sup_le (fun j _ => by simp [cd]))
  have hcY₁ : c ∈ Y₁ := Finset.mem_filter.mpr ⟨hc, by omega⟩
  have hY₁Y₀ : ∀ c₁ ∈ Y₁, c₁ ∈ Y₀ := fun c₁ h => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨h1, by omega⟩
  have hY₁eq : Y'.filter (fun c₁ => cdc c₁ c ≤ 1) = Y₁ := by
    ext c₁
    simp only [hY₁, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hagree c₁ (by rw [cdc_symm]; omega)).mpr h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hagree c₁ (by rw [cdc_symm]; omega)).mp h1, h2⟩
  have hee := ecell_eq hN1 hd hge hRN' m hrange Y c Ab
  have hee' := ecell_eq hN1 hd hge hRN' m hrange Y' c Ab'
  rw [hY₁eq] at hee'
  rw [hee, hee']
  refine (BF_diff Y₁ m κ hκ0.le hsym (hpsd _) (hres _).2 c hcY₁ (dT Ab) (dT Ab')).trans ?_
  -- the weighted coarse energy
  set Sall := ∑ p ∈ CPY (Y ∪ Y'), Real.exp (-(cdc p.1 c : ℝ) / W) * dC A' p ^ 2 with hSall
  have hSnn : ∀ Y₂ : Finset (CS n N), 0 ≤ ∑ p ∈ CPY Y₂, Real.exp (-(cdc p.1 c : ℝ) / W) * dC A' p ^ 2 :=
    fun _ => Finset.sum_nonneg (fun p _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hSall0 : 0 ≤ Sall := by
    have := hSnn (Y ∪ Y'); exact this
  have hSY : ∑ p ∈ CPY Y, Real.exp (-(cdc p.1 c : ℝ) / W) * dC A' p ^ 2 ≤ Sall :=
    Finset.sum_le_sum_of_subset_of_nonneg (CPY_mono Finset.subset_union_left)
      (fun p _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hSY' : ∑ p ∈ CPY Y', Real.exp (-(cdc p.1 c : ℝ) / W) * dC A' p ^ 2 ≤ Sall :=
    Finset.sum_le_sum_of_subset_of_nonneg (CPY_mono Finset.subset_union_right)
      (fun p _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have HTY := HT n N hN2 hd hge R hR hRN κ hκ Y m hsym hrange (hres _).1 (hres _).2 A' Ab hAb hmin c W hWb
  have HTY' := HT n N hN2 hd hge R hR hRN κ hκ Y' m hsym hrange (hres _).1 (hres _).2 A' Ab' hAb' hmin' c W hWb
  have hκ4 : 0 ≤ κ ^ 4 := by positivity
  have hF : dotP (plaqsY N Y₁) (dT Ab) (dT Ab) ≤ 3 * (17496 * κ ^ 4 * Sall) :=
    Fbound hN1 hd hge hW4 c Y₁ Y (Finset.filter_subset _ _) (fun c₁ h => (Finset.mem_filter.mp h).2) Ab _
      (HTY.trans (by gcongr))
  have hY₁Y' : Y₁ ⊆ Y' := fun c₁ h => by
    rw [← hY₁eq] at h; exact (Finset.mem_filter.mp h).1
  have hF' : dotP (plaqsY N Y₁) (dT Ab') (dT Ab') ≤ 3 * (17496 * κ ^ 4 * Sall) :=
    Fbound hN1 hd hge hW4 c Y₁ Y' hY₁Y' (fun c₁ h => (Finset.mem_filter.mp h).2) Ab' _
      (HTY'.trans (by gcongr))
  -- the energy near the outer cells
  set E : ℝ := Real.exp (((6 : ℝ) - r) / W) with hE0
  have hEpos : 0 < E := Real.exp_pos _
  have hnear : ∑ c₃ ∈ Y₀.filter (fun c₁ => ∃ c' ∈ Z, cdc c₁ c' ≤ 3),
      ew N W (iota N c 0) (iota N c₃ 0) ^ 2 * Ener N (Xc N c₃ X) ≤ 69984 * E * κ ^ 4 * Sall := by
    have hterm : ∀ c₃ ∈ Y₀.filter (fun c₁ => ∃ c' ∈ Z, cdc c₁ c' ≤ 3),
        ew N W (iota N c 0) (iota N c₃ 0) ^ 2 * Ener N (Xc N c₃ X) ≤
          2 * E * (ew N (2 * W) (iota N c 0) (iota N c₃ 0) ^ 2 * ∑ u ∈ plaqsOf N c₃, dT Ab u ^ 2 +
            ew N (2 * W) (iota N c 0) (iota N c₃ 0) ^ 2 * ∑ u ∈ plaqsOf N c₃, dT Ab' u ^ 2) := by
      intro c₃ h
      obtain ⟨h0, c', hc'Z, hc'3⟩ := Finset.mem_filter.mp h
      have hc'r : ¬ (cdc c' c + 2 < r) := (Finset.mem_filter.mp hc'Z).2
      have h1 : cdc c' c ≤ cdc c' c₃ + cdc c₃ c := cdc_tri _ _ _
      have h2 : cdc c' c₃ = cdc c₃ c' := cdc_symm _ _
      have hr5 : r ≤ cdc c₃ c + 5 := by omega
      have hw3 : ew N W (iota N c 0) (iota N c₃ 0) ≤ E := by
        refine (ew_cell_up hN1 hd hge hW0 c c₃).trans (Real.exp_le_exp.mpr ?_)
        apply div_le_div_of_nonneg_right _ hW0.le
        have : (r : ℝ) ≤ cdc c₃ c + 5 := by exact_mod_cast hr5
        linarith
      have hw3p := ew_pos N W (iota N c 0) (iota N c₃ 0)
      have hsq : ew N W (iota N c 0) (iota N c₃ 0) ^ 2 ≤ E * ew N W (iota N c 0) (iota N c₃ 0) := by
        nlinarith
      have hν : ew N (2 * W) (iota N c 0) (iota N c₃ 0) ^ 2 = ew N W (iota N c 0) (iota N c₃ 0) :=
        ew2 N hW0.ne' hN1 _ _
      have hEn := Ener_split hN1 hd hge c₃ Ab Ab'
      have hEn0 : 0 ≤ Ener N (Xc N c₃ X) := by
        rw [plaq_norm hN1 hd hge]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      calc ew N W (iota N c 0) (iota N c₃ 0) ^ 2 * Ener N (Xc N c₃ X)
          ≤ (E * ew N W (iota N c 0) (iota N c₃ 0)) * Ener N (Xc N c₃ X) := by gcongr
        _ ≤ (E * ew N W (iota N c 0) (iota N c₃ 0)) *
              (2 * ∑ u ∈ plaqsOf N c₃, dT Ab u ^ 2 + 2 * ∑ u ∈ plaqsOf N c₃, dT Ab' u ^ 2) := by
            gcongr
        _ = _ := by rw [← hν]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hsub : Y₀.filter (fun c₁ => ∃ c' ∈ Z, cdc c₁ c' ≤ 3) ⊆ Y₀ := Finset.filter_subset _ _
    have hnn : ∀ F : Lat3.Link n → ℝ, ∀ c₃ : CS n N,
        0 ≤ ew N (2 * W) (iota N c 0) (iota N c₃ 0) ^ 2 * ∑ u ∈ plaqsOf N c₃, dT F u ^ 2 :=
      fun F c₃ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have i1 : ∑ c₃ ∈ Y₀.filter (fun c₁ => ∃ c' ∈ Z, cdc c₁ c' ≤ 3),
        ew N (2 * W) (iota N c 0) (iota N c₃ 0) ^ 2 * ∑ u ∈ plaqsOf N c₃, dT Ab u ^ 2 ≤
        17496 * κ ^ 4 * Sall := by
      refine le_trans ?_ (HTY.trans (by gcongr))
      exact Finset.sum_le_sum_of_subset_of_nonneg (hsub.trans (fun c₁ h => hY₀Y c₁ h)) (fun _ _ _ => hnn Ab _)
    have i2 : ∑ c₃ ∈ Y₀.filter (fun c₁ => ∃ c' ∈ Z, cdc c₁ c' ≤ 3),
        ew N (2 * W) (iota N c 0) (iota N c₃ 0) ^ 2 * ∑ u ∈ plaqsOf N c₃, dT Ab' u ^ 2 ≤
        17496 * κ ^ 4 * Sall := by
      refine le_trans ?_ (HTY'.trans (by gcongr))
      exact Finset.sum_le_sum_of_subset_of_nonneg (hsub.trans (fun c₁ h => hY₀Y' c₁ h)) (fun _ _ _ => hnn Ab' _)
    nlinarith
  -- the difference
  have hD : dotP (plaqsY N Y₁) (fun u => dT Ab u - dT Ab' u) (fun u => dT Ab u - dT Ab' u) ≤
      3 * (C1 * κ ^ 4 * (L * (69984 * E * κ ^ 4 * Sall))) := by
    have h1 : dotP (plaqsY N Y₁) (fun u => dT Ab u - dT Ab' u) (fun u => dT Ab u - dT Ab' u) =
        ∑ u ∈ plaqsY N Y₁, dT X u ^ 2 := Finset.sum_congr rfl (fun u _ => by rw [hDX u]; ring)
    rw [h1]
    refine (plaq_cover hN1 hd hge Y₁ (fun u => dT X u ^ 2) (fun _ => sq_nonneg _)).1.trans ?_
    have h2 : ∀ c₂ ∈ Y₁, ∑ u ∈ plaqsOf N c₂, dT X u ^ 2 ≤
        3 * (ew N W (iota N c 0) (iota N c₂ 0) ^ 2 * Ener N (Xc N c₂ X)) := by
      intro c₂ hc₂
      have := (cell_low hN1 hd hge hW4 c c₂ (Finset.mem_filter.mp hc₂).2).2
      rw [plaq_norm hN1 hd hge c₂ X]
      have h0 : 0 ≤ ∑ u ∈ plaqsOf N c₂, dT X u ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      nlinarith
    have hG : Y₁ ⊆ Y₀.filter (fun c₁ => ∀ c' ∈ Z, 3 ≤ cdc c₁ c') := by
      intro c₂ hc₂
      refine Finset.mem_filter.mpr ⟨hY₁Y₀ c₂ hc₂, fun c' hc'Z => ?_⟩
      have h1 := (Finset.mem_filter.mp hc₂).2
      have hc'r : ¬ (cdc c' c + 2 < r) := (Finset.mem_filter.mp hc'Z).2
      have h3 : cdc c' c ≤ cdc c' c₂ + cdc c₂ c := cdc_tri _ _ _
      have h4 : cdc c' c₂ = cdc c₂ c' := cdc_symm _ _
      omega
    calc ∑ c₂ ∈ Y₁, ∑ u ∈ plaqsOf N c₂, dT X u ^ 2
        ≤ ∑ c₂ ∈ Y₁, 3 * (ew N W (iota N c 0) (iota N c₂ 0) ^ 2 * Ener N (Xc N c₂ X)) := Finset.sum_le_sum h2
      _ = 3 * ∑ c₂ ∈ Y₁, ew N W (iota N c 0) (iota N c₂ 0) ^ 2 * Ener N (Xc N c₂ X) := by rw [Finset.mul_sum]
      _ ≤ 3 * ∑ c₂ ∈ Y₀.filter (fun c₁ => ∀ c' ∈ Z, 3 ≤ cdc c₁ c'),
            ew N W (iota N c 0) (iota N c₂ 0) ^ 2 * Ener N (Xc N c₂ X) := by
          gcongr
          exact fun c₂ _ _ => mul_nonneg (sq_nonneg _) (by
            rw [plaq_norm hN1 hd hge]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      _ ≤ 3 * (C1 * κ ^ 4 * (L * (69984 * E * κ ^ 4 * Sall))) := by
          gcongr
          exact hcut.trans (by gcongr)
  have hnD := nrmP_sq (plaqsY N Y₁) (fun u => dT Ab u - dT Ab' u)
  have hnF := nrmP_sq (plaqsY N Y₁) (dT Ab)
  have hnF' := nrmP_sq (plaqsY N Y₁) (dT Ab')
  exact final_alg hκ hL1 hW4 hKc1 hC1 hSall0 (nrmP_nonneg _ _) (nrmP_nonneg _ _) (nrmP_nonneg _ _)
    (by rw [hnD]; exact hD) (by rw [hnF]; exact hF) (by rw [hnF']; exact hF') hKc

end
end Cube
end UVLean
