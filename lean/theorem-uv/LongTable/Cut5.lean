/- Reply 18, Lemma 6.5b: the decay estimate with cut-off (main statement). -/
import LongTable.Cut4

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem mulP_lin {ι : Type*} [DecidableEq ι] (P : Finset ι) (m : ι → ι → ℝ) (J A D a : ι → ℝ) :
    dotP P a (mulP P m (fun u => J u + (A u - D u))) =
      dotP P a (mulP P m J) + (dotP P a (mulP P m A) - dotP P a (mulP P m D)) := by
  have : ∀ u, mulP P m (fun u => J u + (A u - D u)) u = mulP P m J u + (mulP P m A u - mulP P m D u) := by
    intro u
    simp only [mulP, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  unfold dotP
  simp only [this, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Lemma 6.5b.  `C₀`, `C₁` absolute.  Hypotheses: `X` has zero coarse sums on `Y` and vanishes on
the links of the closed cells of `Y ∖ (S ∪ Z)`; (E) holds for all `S`-admissible `B`.  `Far` cells are
those with cell distance `≥ 3` from every cell of `Z`; `Near3` those with cell distance `≤ 3` from one. -/
theorem cut65b : ∃ C0 C1 : ℝ, 0 < C0 ∧ 0 < C1 ∧ ∀ (n : Lat3.Tor) [∀ i, NeZero (n i)] (N : ℕ), 2 ≤ N →
    (∀ j, N ∣ n j) → (∀ j, 4 ≤ n j / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N → ∀ κ : ℝ, 1 ≤ κ →
    ∀ (Y S Z : Finset (CS n N)) (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ),
    (∀ u v, m u v = m v u) → (∀ u v, R < dst u.1 v.1 → m u v = 0) →
    (∀ F, κ⁻¹ * dotP (plaqsY N Y) F F ≤ dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F)) →
    (∀ F, dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F) ≤ κ * dotP (plaqsY N Y) F F) →
    ∀ (X : Lat3.Link n → ℝ), Adm N Y (S ∪ Z) X → ∀ J : Lat3.Site n × Fin 3 → ℝ,
    (∀ B, Adm N Y S B → dotP (plaqsY N Y) (dT B) (mulP (plaqsY N Y) m (dT X)) =
        dotP (plaqsY N Y) (dT B) (mulP (plaqsY N Y) m J)) →
    ∀ W : ℝ, C0 * κ ^ 2 * Real.log (2 * N) ≤ W → ∀ w : Lat3.Site n → ℝ, WeightOK N W w →
    ∑ c ∈ Y.filter (fun c => ∀ c' ∈ Z, 3 ≤ cdc c c'), w (iota N c 0) ^ 2 * Ener N (Xc N c X) ≤
      C1 * κ ^ 4 * (Real.log (2 * N) *
        ∑ c ∈ Y.filter (fun c => ∃ c' ∈ Z, cdc c c' ≤ 3), w (iota N c 0) ^ 2 * Ener N (Xc N c X) +
        ∑ c ∈ Y, w (iota N c 0) ^ 2 * ∑ u ∈ plaqsOf N c, J u ^ 2) := by
  obtain ⟨C0, hC00, hdec⟩ := decay65a
  obtain ⟨Cg, hCg0, hCg⟩ := gluing_final
  refine ⟨C0 + 648, 512 * (24 + 6912 * Cg), by positivity, by positivity, ?_⟩
  intro n _ N hN2 hd hge R hR hRN κ hκ Y S Z m hsym hrange hlow hup X hX J hE W hW w hw
  set P := plaqsY N Y with hP
  set L := Real.log (2 * N) with hL
  have hL1 : 1 ≤ L := log_ge_one hN2
  have hN1 : 1 ≤ N := by omega
  have hκ0 : 0 < κ := by linarith
  have hκ2 : 1 ≤ κ ^ 2 := by nlinarith
  have hW0' : C0 * κ ^ 2 * L ≤ W := by
    have : C0 * κ ^ 2 * L ≤ (C0 + 648) * κ ^ 2 * L := by
      have : 0 ≤ 648 * κ ^ 2 * L := by positivity
      nlinarith
    linarith
  have hW4 : 4 ≤ W := by
    have : 648 * κ ^ 2 * L ≤ (C0 + 648) * κ ^ 2 * L := by
      have : 0 ≤ C0 * κ ^ 2 * L := by positivity
      nlinarith
    nlinarith
  -- the gluing field
  obtain ⟨χ, h0, h1, h2, h3⟩ := hCg N n hN2 hd hge Y X hX.1
  set Xt := addGradT X χ with hXt
  have hdT : ∀ u, dT Xt u = dT X u := fun u => dT_grad X χ u
  set ζ := zeta N Z with hζ
  have hζ0 := zeta_nonneg N Z
  have hζ1 := zeta_le_one N Z
  have hζl : ∀ z z', dst z z' ≤ 1 → |ζ z' - ζ z| ≤ 1 / N := fun z z' h => zeta_lip' hN1 Z z z' h
  set X' : Lat3.Link n → ℝ := fun l => ζ l.1 * Xt l with hX'
  -- X' is admissible
  have hA := adm_weighted hN1 hd hge Y (S ∪ Z) X χ (fun z => Real.sqrt (ζ z)) hX h1 h3
  have hsq : (fun l : Lat3.Link n => Real.sqrt (ζ l.1) ^ 2 * Xt l) = X' := by
    funext l; simp only [hX']; rw [Real.sq_sqrt (hζ0 _)]
  rw [hsq] at hA
  have hAS : Adm N Y S X' := by
    refine ⟨hA.1, fun c hc hcS l hl => ?_⟩
    by_cases hcZ : c ∈ Z
    · have hl' := (mem_linksOf c l).mpr hl
      unfold linksOf at hl'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl'
      have hpv := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      show ζ (iota N c p.1) * Xt (iota N c p.1, p.2) = 0
      rw [hζ, zeta_eq_zero hN1 Z hcZ hpv]; simp
    · exact hA.2 c hc (by simp [hcS, hcZ]) l hl
  -- the new right-hand side
  set J' : Lat3.Site n × Fin 3 → ℝ := fun u => J u + (dT X' u - dT X u) with hJ'
  have hE' : ∀ B, Adm N Y S B → dotP P (dT B) (mulP P m (dT X')) = dotP P (dT B) (mulP P m J') := by
    intro B hB
    have := hE B hB
    rw [hJ', mulP_lin, this]
    ring
  have hmain := hdec n N hN2 hd hge R hR hRN κ hκ Y S m hsym hrange hlow hup X' hAS J' hE' W hW0' w hw
  -- far cells: nothing changes
  have hfar : ∀ c ∈ Y, (∀ c' ∈ Z, 3 ≤ cdc c c') → ∀ u ∈ plaqsOf N c, dT X' u = dT X u := by
    intro c _ hc u hu
    have := cut_far ζ c Xt (fun s hs => zeta_far hN1 hd hge Z c hc hs) hu
    rw [← hdT u]; exact this
  have hwu : ∀ c, ∀ u ∈ plaqsOf N c, w u.1 ^ 2 ≤ 4 * w (iota N c 0) ^ 2 := fun c u hu =>
    wsq_le hw hN1 hW4 (plaqsOf_dst hN1 hd hge c hu)
  have hwc : ∀ c, ∀ u ∈ plaqsOf N c, w (iota N c 0) ^ 2 ≤ 4 * w u.1 ^ 2 := fun c u hu =>
    wsq_le hw hN1 hW4 (by rw [dst_symm]; exact plaqsOf_dst hN1 hd hge c hu)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN2r : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  set Far : CS n N → Prop := fun c => ∀ c' ∈ Z, 3 ≤ cdc c c' with hFar
  set NE := ∑ c ∈ Y.filter (fun c => ∃ c' ∈ Z, cdc c c' ≤ 3), w (iota N c 0) ^ 2 * Ener N (Xc N c X) with hNE
  set JS := ∑ c ∈ Y, w (iota N c 0) ^ 2 * ∑ u ∈ plaqsOf N c, J u ^ 2 with hJS
  have hEn : ∀ c, 0 ≤ w (iota N c 0) ^ 2 * Ener N (Xc N c X) := fun c =>
    mul_nonneg (sq_nonneg _) (Ener_nonneg _ _)
  have hJn : ∀ c, 0 ≤ w (iota N c 0) ^ 2 * ∑ u ∈ plaqsOf N c, J u ^ 2 := fun c =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun u _ => sq_nonneg _))
  have hNE0 : 0 ≤ NE := Finset.sum_nonneg (fun c _ => hEn c)
  have hJS0 : 0 ≤ JS := Finset.sum_nonneg (fun c _ => hJn c)
  -- (i) far cells
  have hA1 : ∑ c ∈ Y.filter Far, w (iota N c 0) ^ 2 * Ener N (Xc N c X) ≤
      8 * ∑ u ∈ P, w u.1 ^ 2 * dT X' u ^ 2 := by
    calc ∑ c ∈ Y.filter Far, w (iota N c 0) ^ 2 * Ener N (Xc N c X)
        ≤ ∑ c ∈ Y.filter Far, 4 * ∑ u ∈ plaqsOf N c, w u.1 ^ 2 * dT X' u ^ 2 := by
          refine Finset.sum_le_sum (fun c hc => ?_)
          have hc' := Finset.mem_filter.mp hc
          rw [plaq_norm hN1 hd hge, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum (fun u hu => ?_)
          rw [hfar c hc'.1 hc'.2 u hu]
          have := hwc c u hu
          nlinarith [sq_nonneg (dT X u)]
      _ ≤ ∑ c ∈ Y, 4 * ∑ u ∈ plaqsOf N c, w u.1 ^ 2 * dT X' u ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun c _ _ => by positivity)
      _ = 4 * ∑ c ∈ Y, ∑ u ∈ plaqsOf N c, w u.1 ^ 2 * dT X' u ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 4 * (2 * ∑ u ∈ P, w u.1 ^ 2 * dT X' u ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact (plaq_cover hN1 hd hge Y (fun u => w u.1 ^ 2 * dT X' u ^ 2)
            (fun a => mul_nonneg (sq_nonneg _) (sq_nonneg _))).2
      _ = _ := by ring
  -- (ii) per-cell bound for `J'`
  have hcell : ∀ c ∈ Y, ∑ u ∈ plaqsOf N c, w u.1 ^ 2 * J' u ^ 2 ≤
      8 * (w (iota N c 0) ^ 2 * ∑ u ∈ plaqsOf N c, J u ^ 2) + 16 * (w (iota N c 0) ^ 2 * Ener N (Xc N c X)) +
        64 * Cg * L * (w (iota N c 0) ^ 2 * Ssum Y X c) := by
    intro c hc
    have hcc := cell_cut hN1 hd hge ζ hζ0 hζ1 hζl c Xt
    have hEc := h2 c hc
    have hpl := plaq_norm hN1 hd hge c X
    have hS0 := Ssum_nonneg Y X c
    have e1 : ∑ u ∈ plaqsOf N c, dT Xt u ^ 2 = Ener N (Xc N c X) := by
      rw [hpl]; exact Finset.sum_congr rfl (fun u _ => by rw [hdT])
    have e2 : ∑ u ∈ plaqsOf N c, (dT (fun l => ζ l.1 * Xt l) u - dT Xt u) ^ 2 =
        ∑ u ∈ plaqsOf N c, (J' u - J u) ^ 2 := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp only [hJ', hX', hdT]; ring
    have hbd : ∑ u ∈ plaqsOf N c, (J' u - J u) ^ 2 ≤ 2 * Ener N (Xc N c X) + 8 * Cg * L * Ssum Y X c := by
      rw [← e2]
      refine hcc.trans ?_
      rw [e1]
      have : 8 / (N : ℝ) ^ 2 * ∑ μ, nsq (Xc N c Xt μ) ≤ 8 * Cg * L * Ssum Y X c := by
        calc 8 / (N : ℝ) ^ 2 * ∑ μ, nsq (Xc N c Xt μ) ≤ 8 / (N : ℝ) ^ 2 * (Cg * L * (N : ℝ) ^ 2 * Ssum Y X c) :=
            mul_le_mul_of_nonneg_left hEc (by positivity)
          _ = 8 * Cg * L * Ssum Y X c := by field_simp
      linarith
    have hJ2 : ∑ u ∈ plaqsOf N c, J' u ^ 2 ≤
        2 * ∑ u ∈ plaqsOf N c, J u ^ 2 + 2 * ∑ u ∈ plaqsOf N c, (J' u - J u) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun u _ => ?_)
      nlinarith [sq_nonneg (J' u - 2 * J u)]
    calc ∑ u ∈ plaqsOf N c, w u.1 ^ 2 * J' u ^ 2
        ≤ ∑ u ∈ plaqsOf N c, 4 * w (iota N c 0) ^ 2 * J' u ^ 2 :=
          Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_right (hwu c u hu) (sq_nonneg _))
      _ = 4 * w (iota N c 0) ^ 2 * ∑ u ∈ plaqsOf N c, J' u ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 4 * w (iota N c 0) ^ 2 * (2 * ∑ u ∈ plaqsOf N c, J u ^ 2 +
            2 * (2 * Ener N (Xc N c X) + 8 * Cg * L * Ssum Y X c)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = _ := by ring
  have hcellF : ∀ c ∈ Y, Far c → ∑ u ∈ plaqsOf N c, w u.1 ^ 2 * J' u ^ 2 ≤
      4 * (w (iota N c 0) ^ 2 * ∑ u ∈ plaqsOf N c, J u ^ 2) := by
    intro c hc hF
    calc ∑ u ∈ plaqsOf N c, w u.1 ^ 2 * J' u ^ 2
        ≤ ∑ u ∈ plaqsOf N c, 4 * w (iota N c 0) ^ 2 * J u ^ 2 := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          have : J' u = J u := by simp only [hJ', hfar c hc hF u hu]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (hwu c u hu) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  -- the sum over `T`
  have hT : ∑ u ∈ P, w u.1 ^ 2 * J' u ^ 2 ≤ 8 * JS + (16 + 6912 * Cg * L) * NE := by
    have hc1 := (plaq_cover hN1 hd hge Y (fun u => w u.1 ^ 2 * J' u ^ 2)
      (fun a => mul_nonneg (sq_nonneg _) (sq_nonneg _))).1
    refine hc1.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Y Far]
    have hF : ∑ c ∈ Y.filter Far, ∑ u ∈ plaqsOf N c, w u.1 ^ 2 * J' u ^ 2 ≤
        4 * ∑ c ∈ Y.filter Far, w (iota N c 0) ^ 2 * ∑ u ∈ plaqsOf N c, J u ^ 2 := by
      calc _ ≤ ∑ c ∈ Y.filter Far, 4 * (w (iota N c 0) ^ 2 * ∑ u ∈ plaqsOf N c, J u ^ 2) :=
            Finset.sum_le_sum (fun c hc => hcellF c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2)
        _ = _ := by rw [Finset.mul_sum]
    have hNF : ∑ c ∈ Y.filter (fun c => ¬ Far c), ∑ u ∈ plaqsOf N c, w u.1 ^ 2 * J' u ^ 2 ≤
        8 * ∑ c ∈ Y.filter (fun c => ¬ Far c), w (iota N c 0) ^ 2 * ∑ u ∈ plaqsOf N c, J u ^ 2 +
          (16 + 6912 * Cg * L) * NE := by
      have hsub : ∀ c ∈ Y.filter (fun c => ¬ Far c), c ∈ Y.filter (fun c => ∃ c' ∈ Z, cdc c c' ≤ 3) := by
        intro c hc
        have hc' := Finset.mem_filter.mp hc
        refine Finset.mem_filter.mpr ⟨hc'.1, ?_⟩
        have := hc'.2
        simp only [hFar] at this
        push Not at this
        obtain ⟨c', hc'Z, hlt⟩ := this
        exact ⟨c', hc'Z, by omega⟩
      have hs2 : ∑ c ∈ Y.filter (fun c => ¬ Far c), w (iota N c 0) ^ 2 * Ener N (Xc N c X) ≤ NE :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => hEn c)
      have hs3 : ∑ c ∈ Y.filter (fun c => ¬ Far c), w (iota N c 0) ^ 2 * Ssum Y X c ≤ 108 * NE := by
        refine (ssum_sub hw hN1 hd hge hW4 Y _ X).trans ?_
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun c _ _ => hEn c)
        intro c' hc'
        have hc'' := Finset.mem_filter.mp hc'
        obtain ⟨c, hc, ht⟩ := hc''.2
        have hcc := Finset.mem_filter.mp hc
        have hnf := hcc.2
        simp only [hFar] at hnf
        push Not at hnf
        obtain ⟨z, hz, hlt⟩ := hnf
        refine Finset.mem_filter.mpr ⟨hc''.1, z, hz, ?_⟩
        have t1 := touch_cdc hge (touch_symm ht)
        have t2 := cdc_tri c' c z
        omega
      calc ∑ c ∈ Y.filter (fun c => ¬ Far c), ∑ u ∈ plaqsOf N c, w u.1 ^ 2 * J' u ^ 2
          ≤ ∑ c ∈ Y.filter (fun c => ¬ Far c), (8 * (w (iota N c 0) ^ 2 * ∑ u ∈ plaqsOf N c, J u ^ 2) +
              16 * (w (iota N c 0) ^ 2 * Ener N (Xc N c X)) + 64 * Cg * L * (w (iota N c 0) ^ 2 * Ssum Y X c)) :=
            Finset.sum_le_sum (fun c hc => hcell c (Finset.mem_filter.mp hc).1)
        _ = 8 * ∑ c ∈ Y.filter (fun c => ¬ Far c), w (iota N c 0) ^ 2 * ∑ u ∈ plaqsOf N c, J u ^ 2 +
            16 * ∑ c ∈ Y.filter (fun c => ¬ Far c), w (iota N c 0) ^ 2 * Ener N (Xc N c X) +
            64 * Cg * L * ∑ c ∈ Y.filter (fun c => ¬ Far c), w (iota N c 0) ^ 2 * Ssum Y X c := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              ← Finset.mul_sum]
        _ ≤ 8 * ∑ c ∈ Y.filter (fun c => ¬ Far c), w (iota N c 0) ^ 2 * ∑ u ∈ plaqsOf N c, J u ^ 2 +
              16 * NE + 64 * Cg * L * (108 * NE) := by
            have hk : 0 ≤ 64 * Cg * L := by positivity
            have := mul_le_mul_of_nonneg_left hs3 hk
            nlinarith
        _ = _ := by ring
    have hsplit := Finset.sum_filter_add_sum_filter_not Y Far
      (fun c => w (iota N c 0) ^ 2 * ∑ u ∈ plaqsOf N c, J u ^ 2)
    have hJF0 : 0 ≤ ∑ c ∈ Y.filter Far, w (iota N c 0) ^ 2 * ∑ u ∈ plaqsOf N c, J u ^ 2 :=
      Finset.sum_nonneg (fun c _ => hJn c)
    rw [hJS]
    linarith
  -- assemble
  have hfinal : ∑ c ∈ Y.filter Far, w (iota N c 0) ^ 2 * Ener N (Xc N c X) ≤
      512 * κ ^ 4 * (8 * JS + (16 + 6912 * Cg * L) * NE) := by
    calc _ ≤ 8 * ∑ u ∈ P, w u.1 ^ 2 * dT X' u ^ 2 := hA1
      _ ≤ 8 * (64 * κ ^ 4 * ∑ u ∈ P, w u.1 ^ 2 * J' u ^ 2) := by
          apply mul_le_mul_of_nonneg_left hmain (by norm_num)
      _ ≤ 8 * (64 * κ ^ 4 * (8 * JS + (16 + 6912 * Cg * L) * NE)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by ring
  refine hfinal.trans ?_
  have hκ4 : 0 ≤ κ ^ 4 := by positivity
  have hb : 8 * JS + (16 + 6912 * Cg * L) * NE ≤ (24 + 6912 * Cg) * (L * NE + JS) := by
    nlinarith [mul_nonneg hNE0 (by linarith : (0:ℝ) ≤ L - 1), mul_nonneg hCg0.le (mul_nonneg hNE0 (by linarith : (0:ℝ) ≤ L))]
  calc 512 * κ ^ 4 * (8 * JS + (16 + 6912 * Cg * L) * NE)
      ≤ 512 * κ ^ 4 * ((24 + 6912 * Cg) * (L * NE + JS)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 512 * (24 + 6912 * Cg) * κ ^ 4 * (L * NE + JS) := by ring

end
end Cube
end UVLean
