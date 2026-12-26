/- Lemma SL for a gauge group with `GaussData`. -/
import LongTable.DoublingC

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem kappa_eq {T lam : ℝ} (hT : 0 < T) (L n : ℕ) :
    (4 * lam * (T / (2 * ((n : ℝ) + 1)))) *
        Real.sqrt ((((n + 1) * (2 * L ^ 2) : ℕ) : ℝ) * (8 * (T / (2 * ((n : ℝ) + 1))))) =
      4 * Real.sqrt 2 * lam * T ^ (3 / 2 : ℝ) * L / ((n : ℝ) + 1) := by
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  have h32 : T ^ (3 / 2 : ℝ) = T * Real.sqrt T := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hT.le (by norm_num)]; norm_num
  have harg : (((n + 1) * (2 * L ^ 2) : ℕ) : ℝ) * (8 * (T / (2 * ((n : ℝ) + 1)))) =
      (2 * Real.sqrt 2 * L * Real.sqrt T) ^ 2 := by
    push_cast
    field_simp
    rw [hs2, hsT]; ring
  rw [harg, Real.sqrt_sq (by positivity), h32]
  field_simp

/-- **Lemma SL, generic**: `GaussData` replaces the group. -/
theorem SL_generic (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
    (sd : SliceData D) (gd : GaussData D sd) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (lam : ℝ), 0 ≤ lam → ∀ m : ℕ, 2 ≤ m → T / 2 ≤ gd.t0 * m →
      |Real.log (Zn D lam T L m) - Real.log (Zfun D lam L T)| ≤
        C * lam * (L : ℝ) ^ 2 * Real.sqrt (1 + lam * T / m) / Real.sqrt m := by
  obtain ⟨⟨a0, ha0, ha0g⟩, -⟩ := exists_pmin_pmax D hK hT
  obtain ⟨-, ⟨b0, hb0, hb0g⟩⟩ := exists_pmin_pmax D hK (show 0 < 4 * T by linarith)
  set a : ℝ := min a0 1 with ha_def
  set b : ℝ := max b0 1 with hb_def
  have ha : 0 < a := lt_min ha0 one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have hb1 : 1 ≤ b := le_max_right _ _
  have haT : ∀ g, a ≤ D.p T g := fun g => (min_le_left _ _).trans (ha0g g)
  have hbT : ∀ g, D.p (4 * T) g ≤ b := fun g => (hb0g g).trans (le_max_left _ _)
  set A : ℝ := Real.log gd.CG with hA
  set cT : ℝ := 2 * (Real.log b - Real.log a) with hcT_def
  have hA0 : 0 ≤ A := Real.log_nonneg gd.one_le
  have hcT : 0 ≤ cT := by
    have : Real.log a ≤ Real.log b := Real.log_le_log ha (ha1.trans hb1)
    rw [hcT_def]; linarith
  set C1 : ℝ := 4 * Real.sqrt 2 * Real.sqrt (4 * A + cT + 4) with hC1
  have hC1' : 0 ≤ C1 := by positivity
  refine ⟨4 * C1 * T ^ (3 / 2 : ℝ), by positivity, ?_⟩
  intro L _ lam hl m hm2 hmt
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
  refine hb.trans (le_of_eq ?_)
  ring

end
end UVLean
