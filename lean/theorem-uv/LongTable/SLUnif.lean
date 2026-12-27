/- Job A (reply 13): Lemma SL with a constant uniform for `T` in a compact interval. -/
import LongTable.SLGeneric
import LongTable.GaussU1
import LongTable.SU2Final

open MeasureTheory Set

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- Extreme values of the heat kernel over a compact time interval. -/
theorem exists_pmin_pmax_unif (D : Gauge G) (hK : KernelFacts D) {T₁ T₂ : ℝ} (h1 : 0 < T₁) (h12 : T₁ ≤ T₂) :
    (∃ a : ℝ, 0 < a ∧ ∀ T ∈ Icc T₁ T₂, ∀ g, a ≤ D.p T g) ∧
    (∃ b : ℝ, 0 < b ∧ ∀ T ∈ Icc T₁ T₂, ∀ g, D.p T g ≤ b) := by
  have hcpt : IsCompact (Icc T₁ T₂ ×ˢ (univ : Set G)) := isCompact_Icc.prod isCompact_univ
  have hsub : Icc T₁ T₂ ×ˢ (univ : Set G) ⊆ Ioi 0 ×ˢ univ := fun q hq =>
    ⟨lt_of_lt_of_le h1 hq.1.1, mem_univ _⟩
  have hc : ContinuousOn (fun q : ℝ × G => D.p q.1 q.2) (Icc T₁ T₂ ×ˢ (univ : Set G)) := hK.cont.mono hsub
  have hne : (Icc T₁ T₂ ×ˢ (univ : Set G)).Nonempty := ⟨(T₁, Classical.arbitrary G), ⟨le_rfl, h12⟩, mem_univ _⟩
  obtain ⟨q0, hq0, hmin⟩ := hcpt.exists_isMinOn hne hc
  obtain ⟨q1, hq1, hmax⟩ := hcpt.exists_isMaxOn hne hc
  refine ⟨⟨D.p q0.1 q0.2, hK.pos _ (lt_of_lt_of_le h1 hq0.1.1) _, fun T hT g => hmin (show ((T, g) : ℝ × G) ∈ Icc T₁ T₂ ×ˢ (univ : Set G) from ⟨hT, mem_univ g⟩)⟩,
    ⟨D.p q1.1 q1.2, hK.pos _ (lt_of_lt_of_le h1 hq1.1.1) _, fun T hT g => hmax (show ((T, g) : ℝ × G) ∈ Icc T₁ T₂ ×ˢ (univ : Set G) from ⟨hT, mem_univ g⟩)⟩⟩

/-- **Lemma SL, uniform in `T ∈ [T₁, T₂]`** (reply 13, Job A). -/
theorem SL_generic_unif (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
    (sd : SliceData D) (gd : GaussData D sd) {T₁ T₂ : ℝ} (h1 : 0 < T₁) (h12 : T₁ ≤ T₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ Icc T₁ T₂, ∀ (L : ℕ) [NeZero L] (lam : ℝ), 0 ≤ lam →
      ∀ m : ℕ, 2 ≤ m → T / 2 ≤ gd.t0 * m →
        |Real.log (Zn D lam T L m) - Real.log (Zfun D lam L T)| ≤
          C * lam * (L : ℝ) ^ 2 * Real.sqrt (1 + lam * T / m) / Real.sqrt m := by
  obtain ⟨⟨a0, ha0, ha0g⟩, -⟩ := exists_pmin_pmax_unif D hK h1 h12
  obtain ⟨-, ⟨b0, hb0, hb0g⟩⟩ := exists_pmin_pmax_unif D hK (show 0 < 4 * T₁ by linarith)
    (show 4 * T₁ ≤ 4 * T₂ by linarith)
  set a : ℝ := min a0 1 with ha_def
  set b : ℝ := max b0 1 with hb_def
  have ha : 0 < a := lt_min ha0 one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have hb1 : 1 ≤ b := le_max_right _ _
  set A : ℝ := Real.log gd.CG with hA
  set cT : ℝ := 2 * (Real.log b - Real.log a) with hcT_def
  have hA0 : 0 ≤ A := Real.log_nonneg gd.one_le
  have hcT : 0 ≤ cT := by
    have : Real.log a ≤ Real.log b := Real.log_le_log ha (ha1.trans hb1)
    rw [hcT_def]; linarith
  set C1 : ℝ := 4 * Real.sqrt 2 * Real.sqrt (4 * A + cT + 4) with hC1
  have hC1' : 0 ≤ C1 := by positivity
  have hT2 : 0 < T₂ := lt_of_lt_of_le h1 h12
  refine ⟨4 * C1 * T₂ ^ (3 / 2 : ℝ), by positivity, ?_⟩
  intro T hTI L _ lam hl m hm2 hmt
  have hT : 0 < T := lt_of_lt_of_le h1 hTI.1
  have haT : ∀ g, a ≤ D.p T g := fun g => (min_le_left _ _).trans (ha0g T hTI g)
  have hbT : ∀ g, D.p (4 * T) g ≤ b := fun g =>
    (hb0g (4 * T) ⟨by linarith [hTI.1], by linarith [hTI.2]⟩ g).trans (le_max_left _ _)
  set m0 : ℕ := max 2 ⌈T / (2 * gd.t0)⌉₊ with hm0_def
  have hm0 : 2 ≤ m0 := le_max_left _ _
  have hmm0 : m0 ≤ m := by
    refine max_le hm2 ?_
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ (by linarith [gd.t0_pos])]
    nlinarith [hmt]
  have hdouble : ∀ k : ℕ, m0 ≤ k → |Real.log (Zn D lam T L k) - Real.log (Zn D lam T L (2 * k))| ≤
      (C1 * lam * T ^ (3 / 2 : ℝ) * (L : ℝ) ^ 2) * Real.sqrt (1 + lam * T / (k : ℝ)) / Real.sqrt (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := hm0.trans hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have e2 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e2, Zn_eq D lam T L (n + 1), Zn_eq D lam T L (2 * n + 1 + 1), abs_sub_comm]
    have hmt' : T / 2 ≤ gd.t0 * ((n : ℝ) + 1) := by
      have h1 : T / (2 * gd.t0) ≤ ((n + 1 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
      push_cast at h1
      rw [div_le_iff₀ (by linarith [gd.t0_pos])] at h1
      nlinarith [h1]
    have hcore := doubling_core (L := L) D hK hP hC sd gd hT hl n hmt' ha haT hbT
    rw [kappa_eq hT L n] at hcore
    refine hcore.trans ?_
    have hfin := SL.arith_final (c0 := 4 * Real.sqrt 2) (lam := lam) (Tp := T ^ (3 / 2 : ℝ)) (L := (L : ℝ))
      (m := (n : ℝ) + 1) (A := A) (cT := cT) (Lg := (L : ℝ) ^ 2 * (4 * ((n : ℝ) + 1) * A + 4 * (lam * T) + cT))
      (by positivity) hl (by positivity) (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hA0 hcT
      (T := T) hT.le le_rfl
    push_cast
    convert hfin using 3
  have hmain := SL_of_doubling_gen D hK hP hC sd L hl hT (C := C1) hC1' m0 hm0 hdouble
  have hb := (hmain.2 m hmm0)
  have hT32 : T ^ (3 / 2 : ℝ) ≤ T₂ ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hT.le hTI.2 (by norm_num)
  refine hb.trans ?_
  have hnn : 0 ≤ C1 * lam * (L : ℝ) ^ 2 * Real.sqrt (1 + lam * T / m) / Real.sqrt m := by positivity
  calc 4 * (C1 * lam * T ^ (3 / 2 : ℝ) * (L : ℝ) ^ 2) * Real.sqrt (1 + lam * T / (m : ℝ)) / Real.sqrt (m : ℝ)
      = (4 * T ^ (3 / 2 : ℝ)) * (C1 * lam * (L : ℝ) ^ 2 * Real.sqrt (1 + lam * T / m) / Real.sqrt m) := by ring
    _ ≤ (4 * T₂ ^ (3 / 2 : ℝ)) * (C1 * lam * (L : ℝ) ^ 2 * Real.sqrt (1 + lam * T / m) / Real.sqrt m) :=
        mul_le_mul_of_nonneg_right (by linarith) hnn
    _ = _ := by ring

end

/-- Uniform Lemma SL for U(1), `T ∈ [T₁, T₂]`, `m ≥ 2`. -/
theorem SL_U1_unif {T₁ T₂ : ℝ} (h1 : 0 < T₁) (h12 : T₁ ≤ T₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ Icc T₁ T₂, ∀ (L : ℕ) [NeZero L] (lam : ℝ), 0 ≤ lam → ∀ m : ℕ, 2 ≤ m →
      |Real.log (Zn U1 lam T L m) - Real.log (Zfun U1 lam L T)| ≤
        C * lam * (L : ℝ) ^ 2 * Real.sqrt (1 + lam * T / m) / Real.sqrt m := by
  have hT2 : 0 < T₂ := lt_of_lt_of_le h1 h12
  obtain ⟨C, hC0, hC⟩ := SL_generic_unif U1 U1k.kernelFacts_U1 U1_plaq U1_plaqConj sliceU1 (gdU1 T₂ hT2) h1 h12
  refine ⟨C, hC0, fun T hT L _ lam hl m hm => hC T hT L lam hl m hm ?_⟩
  show T / 2 ≤ T₂ * (m : ℝ)
  have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  nlinarith [hT.2, hT.1]

/-- Uniform Lemma SL for SU(2), `T ∈ [T₁, T₂]`, `m ≥ max 2 (2 T₂)`. -/
theorem SL_SU2_unif {T₁ T₂ : ℝ} (h1 : 0 < T₁) (h12 : T₁ ≤ T₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ Icc T₁ T₂, ∀ (L : ℕ) [NeZero L] (lam : ℝ), 0 ≤ lam → ∀ m : ℕ, 2 ≤ m →
      2 * T₂ ≤ m →
      |Real.log (Zn SU2 lam T L m) - Real.log (Zfun SU2 lam L T)| ≤
        C * lam * (L : ℝ) ^ 2 * Real.sqrt (1 + lam * T / m) / Real.sqrt m := by
  obtain ⟨C, hC0, hC⟩ := SL_generic_unif SU2 SU2k.kernelFacts_SU2 SU2_plaq SU2_plaqConj sliceSU2
    (gdSU2 GaussSU2_true) h1 h12
  refine ⟨C, hC0, fun T hT L _ lam hl m hm hm2 => hC T hT L lam hl m hm ?_⟩
  show T / 2 ≤ 1 / 4 * (m : ℝ)
  linarith [hT.2]

end UVLean
