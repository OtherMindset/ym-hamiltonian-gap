/- Slice independence, part 4: assembly. `|Z_{pm} - Z_m| ≤ K/√m`. -/
import LongTable.SlicePlaq

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

theorem KK_congr (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t t' : ℝ} (ht : 0 < t)
    (ht' : 0 < t') (h : t = t') : KK (L := L) D hK hP lam ht = KK D hK hP lam ht' := by subst h; rfl

/-- A uniform bound on `x_τ` for `τ ∈ [T/2, T]`. -/
theorem exists_x_bound (D : Gauge G) (hK : KernelFacts D) {T : ℝ} (hT : 0 < T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc (T / 2) T, ∀ U V : Link L → G, xf D τ U V ≤ M := by
  have hcomp : IsCompact (Icc (T / 2) T ×ˢ (univ : Set G)) := isCompact_Icc.prod isCompact_univ
  have hsub : Icc (T / 2) T ×ˢ (univ : Set G) ⊆ Ioi 0 ×ˢ univ := by
    intro q hq
    exact ⟨show 0 < q.1 by have := hq.1.1; linarith, mem_univ _⟩
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (hK.cont.mono hsub)
  have hC' : ∀ τ ∈ Icc (T / 2) T, ∀ g : G, D.p τ g ≤ C := by
    intro τ hτ g
    have := hC (τ, g) ⟨hτ, mem_univ _⟩
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hC0 : 0 ≤ C := by
    have := hC' (T / 2) ⟨le_refl _, by linarith⟩ 1
    exact (hK.pos (T / 2) (by linarith) 1).le.trans this
  refine ⟨C ^ (2 * L ^ 2), by positivity, fun τ hτ U V => ?_⟩
  have hτ0 : 0 < τ := by have := hτ.1; linarith
  have hq : ∀ h : Sites L → G, qf D τ U (gact h V) ≤ C ^ (2 * L ^ 2) := by
    intro h
    unfold qf
    have := Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Link L => C)
      (f := fun e : Link L => D.p τ ((U e)⁻¹ * gact h V e)) (fun e _ => (hK.pos τ hτ0 _).le)
      (fun e _ => hC' τ hτ _)
    rwa [Finset.prod_const, Finset.card_univ, card_link] at this
  unfold xf
  calc ∫ h, qf D τ U (gact h V) ∂(νL L G) ≤ ∫ h : Sites L → G, C ^ (2 * L ^ 2) ∂(νL L G) :=
        integral_mono (Ker.integrable_of_cont ((cont_qf (L := L) D hK hτ0).comp (continuous_const.prodMk
          (continuous_gact_pair.comp (continuous_id.prodMk continuous_const)))))
          (integrable_const _) hq
    _ = C ^ (2 * L ^ 2) := by simp

theorem pw_pw {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℝ A] [SMulCommClass ℝ A A]
    [IsScalarTower ℝ A A] [StarModule ℝ A] (x : A) (a : ℕ) :
    ∀ b : ℕ, pw (pw x a) b = pw x (a + (a + 1) * b)
  | 0 => by show pw x a = _; simp
  | b + 1 => by
    show pw x a * pw (pw x a) b = _
    rw [pw_pw x a b, pw_add]
    congr 1; ring

theorem Zm_slice_le (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (sd : SliceData D)
    {lam : ℝ} (hl : 0 ≤ lam) {T : ℝ} (hT : 0 < T) (n j : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ τ ∈ Icc (T / 2) T, ∀ U V : Link L → G, xf D τ U V ≤ M) :
    |Zm D lam T L ((j + 1) * (n + 2)) - Zm D lam T L (n + 2)| ≤
      8 * (L : ℝ) ^ 2 * lam * M * T * Real.sqrt T / Real.sqrt ((n : ℝ) + 2) := by
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hN : (0 : ℝ) < (((j + 1) * (n + 2) : ℕ) : ℝ) := by positivity
  set t : ℝ := T / (((j + 1) * (n + 2) : ℕ) : ℝ) with htdef
  set s : ℝ := T / (((n + 2 : ℕ) : ℝ)) with hsdef
  have ht : 0 < t := by positivity
  have hs : 0 < s := by positivity
  have hst : s = ((j : ℝ) + 1) * t := by
    rw [htdef, hsdef]; push_cast; field_simp
  have hj1 : 0 < ((j : ℝ) + 1) * t := by positivity
  -- the two traces
  have Z1 := Zm_eq_tr_of (L := L) D hK hP hC lam T hT ((j + 1) * (n + 2)) ((j + 1) * (n + 2) - 1)
    (by have : 1 ≤ (j + 1) * (n + 2) := Nat.one_le_iff_ne_zero.2 (by positivity); omega)
  have Z2 := Zm_eq_tr_of (L := L) D hK hP hC lam T hT (n + 2) (n + 1) (by omega)
  set E : Ker (μL L G) := pw (KK (L := L) D hK hP lam ht) j with hE
  set F : Ker (μL L G) := KK (L := L) D hK hP lam hs with hF
  have hF' : F = KK D hK hP lam hj1 := KK_congr D hK hP lam hs hj1 hst
  have hPE : pw (KK (L := L) D hK hP lam ht) ((j + 1) * (n + 2) - 1) = pw E (n + 1) := by
    rw [hE, pw_pw]; congr 1
    have : 1 ≤ (j + 1) * (n + 2) := Nat.one_le_iff_ne_zero.2 (by positivity)
    zify [this]; ring
  rw [Z1, Z2]
  rw [hPE]
  change |Ker.tr (μL L G) (pw E (n + 1)) - Ker.tr (μL L G) (pw F (n + 1))| ≤ _
  -- dominating kernel
  have hY : Ker.kle E (xK D hK hs) := by
    have h1 := Ker.pw_mono (knn_KK (L := L) D hK hP lam ht) (kle_KK_xK (L := L) D hK hP hl ht) j
    have h2 : pw (xK (L := L) D hK ht) j = xK D hK hs := by
      rw [pw_xK D hK ht j hj1]; exact xK_congr D hK _ _ hst.symm
    rw [h2] at h1
    exact h1
  have hFY : Ker.kle F (xK D hK hs) := kle_KK_xK (L := L) D hK hP hl hs
  have hsn : 0 < ((n : ℝ) + 1) * s := by positivity
  have hbound : ∀ p, (pw (xK (L := L) D hK hs) n).ev p ≤ M := by
    intro p
    rw [pw_xK D hK hs n hsn, ev_xK]
    have e : ((n : ℝ) + 1) * s = T - s := by
      rw [hsdef]; push_cast; field_simp; ring
    have hs2 : s ≤ T / 2 := by
      rw [hsdef]; push_cast
      exact div_le_div_of_nonneg_left hT.le (by norm_num) (by
        have := Nat.cast_nonneg (α := ℝ) n; linarith)
    refine hM _ ⟨?_, ?_⟩ _ _
    · rw [e]; linarith
    · rw [e]; linarith
  have h1 := Ker.trace_diff_final E F (xK D hK hs) (Ker.pw_nn (knn_KK (L := L) D hK hP lam ht) j) (knn_KK (L := L) D hK hP lam hs)
    hY hFY n hM0 hbound
  -- the L¹ norm
  have h2 : Ker.Nn (E - F) ≤ 8 * (L : ℝ) ^ 2 * lam * s * Real.sqrt s := by
    rw [hF']
    refine (Nn_diff_le D hK hP hl ht j).trans ?_
    have hterm : ∀ i ∈ Finset.range j, ∫ U, ∫ Z, xf D (((i : ℝ) + 1) * t) U Z * |wf D lam t Z - wf D lam t U|
        ∂(μL L G) ∂(μL L G) ≤ 8 * (L : ℝ) ^ 2 * (t * lam) * Real.sqrt s := by
      intro i hi
      have hi' : i < j := Finset.mem_range.1 hi
      have hit : 0 < ((i : ℝ) + 1) * t := by positivity
      refine (plaq_estimate_int D hK hP hC sd hl ht hit).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
      rw [hst]
      have : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by
        have : (i : ℝ) ≤ j := by exact_mod_cast hi'.le
        linarith
      exact mul_le_mul_of_nonneg_right this ht.le
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range]
    have hjt : (j : ℝ) * t ≤ s := by rw [hst]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    simp only [nsmul_eq_mul]
    have : (j : ℝ) * (8 * (L : ℝ) ^ 2 * (t * lam) * Real.sqrt s) =
        8 * (L : ℝ) ^ 2 * lam * ((j : ℝ) * t) * Real.sqrt s := by ring
    rw [this]
    have hsq := Real.sqrt_nonneg s
    have : 0 ≤ 8 * (L : ℝ) ^ 2 * lam * Real.sqrt s := by positivity
    nlinarith
  refine h1.trans ?_
  have hNn := Ker.Nn_nonneg (E - F)
  calc ((n : ℝ) + 2) * M * Ker.Nn (E - F)
      ≤ ((n : ℝ) + 2) * M * (8 * (L : ℝ) ^ 2 * lam * s * Real.sqrt s) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 8 * (L : ℝ) ^ 2 * lam * M * T * Real.sqrt T / Real.sqrt ((n : ℝ) + 2) := by
        have hs' : s = T / ((n : ℝ) + 2) := by rw [hsdef]; push_cast; ring
        have hsq : Real.sqrt s = Real.sqrt T / Real.sqrt ((n : ℝ) + 2) := by
          rw [hs', Real.sqrt_div hT.le]
        rw [hsq, hs']
        have hsn2 : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.2 hn2
        field_simp

theorem Zm_congr (D : Gauge G) (lam T : ℝ) {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) :
    Zm D lam T L a = Zm D lam T L b := by subst h; rfl

/-- Slice independence with a rate. -/
theorem slice_rate (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (sd : SliceData D)
    {lam : ℝ} (hl : 0 ≤ lam) {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, ∀ n : ℕ, |Zm D lam T L (n + 2) - Zfun D lam L T| ≤ K / Real.sqrt ((n : ℝ) + 2) := by
  obtain ⟨M, hM0, hM⟩ := exists_x_bound (L := L) D hK hT
  set K : ℝ := 8 * (L : ℝ) ^ 2 * lam * M * T * Real.sqrt T with hKdef
  refine ⟨K, fun n => ?_⟩
  have hlim := zLimit D hK hP hC lam T L hT
  have hn2 : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
  have hbound : ∀ N : ℕ, |Zm D lam T L (n + 2) - Zm D lam T L (2 ^ (N + 1))| ≤
      K / Real.sqrt ((n : ℝ) + 2) + K / Real.sqrt ((2 : ℝ) ^ (N + 1)) := by
    intro N
    have h2 : 2 ≤ 2 ^ (N + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨n', hn'⟩ : ∃ n', 2 ^ (N + 1) = n' + 2 := ⟨2 ^ (N + 1) - 2, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ (N + 1) = j + 1 := ⟨2 ^ (N + 1) - 1, by omega⟩
    have A1 := Zm_slice_le (L := L) D hK hP hC sd hl hT n j hM0 hM
    have A2 := Zm_slice_le (L := L) D hK hP hC sd hl hT n' (n + 1) hM0 hM
    have e1 : Zm D lam T L ((j + 1) * (n + 2)) = Zm D lam T L (2 ^ (N + 1) * (n + 2)) :=
      Zm_congr D lam T (by rw [hj])
    have e2 : Zm D lam T L ((n + 1 + 1) * (n' + 2)) = Zm D lam T L (2 ^ (N + 1) * (n + 2)) :=
      Zm_congr D lam T (by rw [← hn']; ring)
    have e3 : Zm D lam T L (n' + 2) = Zm D lam T L (2 ^ (N + 1)) := Zm_congr D lam T hn'.symm
    rw [e1] at A1
    rw [e2, e3] at A2
    have hc : ((n' : ℝ) + 2) = (2 : ℝ) ^ (N + 1) := by exact_mod_cast hn'.symm
    rw [hc] at A2
    calc |Zm D lam T L (n + 2) - Zm D lam T L (2 ^ (N + 1))|
        ≤ |Zm D lam T L (n + 2) - Zm D lam T L (2 ^ (N + 1) * (n + 2))| +
          |Zm D lam T L (2 ^ (N + 1) * (n + 2)) - Zm D lam T L (2 ^ (N + 1))| := abs_sub_le _ _ _
      _ ≤ _ := by
          rw [abs_sub_comm (Zm D lam T L (n + 2))]
          exact add_le_add A1 A2
  -- pass to the limit
  have hA : Tendsto (fun N : ℕ => |Zm D lam T L (n + 2) - Zm D lam T L (2 ^ (N + 1))|) atTop
      (𝓝 |Zm D lam T L (n + 2) - Zfun D lam L T|) := by
    have h1 : Tendsto (fun N : ℕ => Zm D lam T L (2 ^ (N + 1))) atTop (𝓝 (Zfun D lam L T)) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    exact (tendsto_const_nhds.sub h1).abs
  have hsq : Tendsto (fun N : ℕ => Real.sqrt ((2 : ℝ) ^ (N + 1))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1))
  have hB : Tendsto (fun N : ℕ => K / Real.sqrt ((n : ℝ) + 2) + K / Real.sqrt ((2 : ℝ) ^ (N + 1))) atTop
      (𝓝 (K / Real.sqrt ((n : ℝ) + 2) + 0)) :=
    tendsto_const_nhds.add (hsq.const_div_atTop K |> fun h => by simpa using h)
  rw [add_zero] at hB
  exact le_of_tendsto_of_tendsto hA hB (Filter.Eventually.of_forall hbound)

theorem slice_independence (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
    (sd : SliceData D) {lam : ℝ} (hl : 0 ≤ lam) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => Zm D lam T L (n + 2)) atTop (𝓝 (Zfun D lam L T)) := by
  obtain ⟨K, hK'⟩ := slice_rate (L := L) D hK hP hC sd hl hT
  have hsq : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h0 : Tendsto (fun n : ℕ => K / Real.sqrt ((n : ℝ) + 2)) atTop (𝓝 0) :=
    hsq.const_div_atTop K |> fun h => by simpa using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
  rw [Real.norm_eq_abs]; exact hK' n

end
end UVLean

#print axioms UVLean.Ker.trace_diff_final
#print axioms UVLean.err_bound
#print axioms UVLean.Nn_diff_le
#print axioms UVLean.plaq_estimate_int
#print axioms UVLean.Zm_slice_le
#print axioms UVLean.slice_rate
#print axioms UVLean.slice_independence
