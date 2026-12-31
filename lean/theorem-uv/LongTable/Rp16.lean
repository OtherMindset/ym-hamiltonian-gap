/- Session C, job C4b: the numerator bound, `w₀` integrated over "every cube has a bad face". -/
import LongTable.Rp15

open MeasureTheory Set Filter Topology

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-! ### Elementary facts -/

/-- `log(1/a)ⁿ · a → 0`. -/
theorem tendsto_log_pow_mul (n : ℕ) :
    Tendsto (fun a : ℝ => (Real.log (1 / a)) ^ n * a) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x ^ n / x) atTop (𝓝 0) :=
    Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero
  refine (h.comp tendsto_inv_nhdsGT_zero).congr fun a => ?_
  simp only [Function.comp, one_div, div_inv_eq_mul]

/-- What `P0OK` gives for small `a`. -/
theorem P0OK_small {p0 : ℝ → ℝ} (h : P0OK p0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a1 : ℝ, 0 < a1 ∧ ∀ a, 0 < a → a < a1 → 0 ≤ p0 a ∧ p0 a ^ 2 * a ≤ ε := by
  obtain ⟨hlow, d, hd⟩ := h
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  have h2 : ∀ᶠ a in 𝓝[>] (0 : ℝ), (Real.log (1 / a)) ^ (2 * d) * a ≤ ε :=
    (tendsto_log_pow_mul (2 * d)).eventually (Iic_mem_nhds hε)
  have h3 : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 ≤ p0 a ∧ p0 a ^ 2 * a ≤ ε := by
    filter_upwards [hlow, hd, h1, h2, self_mem_nhdsWithin] with a a1 a2 a3 a4 a5
    have a0 : (0 : ℝ) < a := a5
    have l0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ a0]; linarith)
    refine ⟨l0.trans a1, le_trans (mul_le_mul_of_nonneg_right ?_ a0.le) a4⟩
    have := pow_le_pow_left₀ (abs_nonneg _) a2 2
    rwa [sq_abs, ← pow_mul, mul_comm d 2] at this
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h3
  exact ⟨u, hu, fun a ha hau => hsub ⟨ha, hau⟩⟩

/-- A field outside the good set has a plaquette cost. -/
theorem bad_dist1 (Lg : Lat3.LieData G) {q : ℝ} (hq : 0 ≤ q)
    (hs : q ^ 2 / (Real.pi * Lg.ρ / 2) ^ 2 ≤ 1 / 16) {g : G} (hg : g ∉ goodSet Lg q) :
    q ^ 2 / (Real.pi * Lg.ρ / 2) ^ 2 ≤ Lg.dist1 g ^ 2 := by
  have hρ := Lg.ρ_pos
  have hpi := Real.pi_pos
  set K := Real.pi * Lg.ρ / 2 with hK
  have hK0 : 0 < K := by positivity
  by_cases h : Lg.dist1 g < 1 / 4
  · have hq' : q < ‖Lg.Log g‖ := by
      by_contra hc
      exact hg ⟨h, not_lt.1 hc⟩
    have hL := Lg.Log_le g h
    set x := ‖Lg.Log g‖ / (2 * Lg.ρ) with hx
    have x0 : 0 ≤ x := by positivity
    have x1 : x ≤ Real.pi / 2 := by
      rw [hx, div_le_iff₀ (by positivity)]
      linarith [show Real.pi / 2 * (2 * Lg.ρ) = Lg.ρ * Real.pi by ring]
    have j := Real.mul_le_sin x0 x1
    have e : ‖Lg.Log g‖ ≤ K * Lg.dist1 g := by
      rw [Lg.norm_Log g h, ← hx]
      have e1 : ‖Lg.Log g‖ = K * (2 * (2 / Real.pi * x)) := by
        rw [hx, hK]; field_simp
      rw [e1]
      exact mul_le_mul_of_nonneg_left (by linarith) hK0.le
    have : q ≤ K * Lg.dist1 g := hq'.le.trans e
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ hq this 2
    linarith [show (K * Lg.dist1 g) ^ 2 = Lg.dist1 g ^ 2 * K ^ 2 by ring]
  · have h4 : (1 : ℝ) / 4 ≤ Lg.dist1 g := not_lt.1 h
    have := pow_le_pow_left₀ (by norm_num) h4 2
    exact hs.trans (le_trans (by norm_num) this)

/-! ### An open chain of integrals -/

theorem cont_chain_prod {X : Type*} [TopologicalSpace X] (m : ℕ) (H : Fin m → X → X → ℝ)
    (hH : ∀ t, Continuous (fun p : X × X => H t p.1 p.2)) :
    Continuous (fun S : Fin (m + 1) → X => ∏ t : Fin m, H t (S t.castSucc) (S t.succ)) :=
  continuous_finsetProd _ fun t _ => by
    have h : Continuous (fun S : Fin (m + 1) → X => (S t.castSucc, S t.succ)) :=
      (continuous_apply _).prodMk (continuous_apply _)
    exact Continuous.comp (g := fun p : X × X => H t p.1 p.2) (hH t) h

theorem chain_integral {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] (μ : Measure X) [IsProbabilityMeasure μ]
    (J : ℝ) : ∀ (n : ℕ) (F : Fin n → X → X → ℝ), (∀ t, Continuous (fun p : X × X => F t p.1 p.2)) →
    (∀ t x, ∫ y, F t x y ∂μ = J) →
    ∫ S, (∏ t : Fin n, F t (S t.castSucc) (S t.succ)) ∂(Measure.pi fun _ : Fin (n + 1) => μ) = J ^ n := by
  intro n
  induction n with
  | zero => intro F _ _; simp
  | succ n ih =>
    intro F hc hJ
    have hm := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 2) => X)
      (fun _ => μ) (Fin.last (n + 1))).symm
    set Φ : (Fin (n + 2) → X) → ℝ := fun S => ∏ t : Fin (n + 1), F t (S t.castSucc) (S t.succ) with hΦ
    have i1 : Integrable Φ (Measure.pi fun _ : Fin (n + 2) => μ) := integral_contG _ (cont_chain_prod (n + 1) F hc)
    have e : ∀ (y : X) (S : Fin (n + 1) → X),
        Φ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => X) (Fin.last (n + 1))).symm (y, S))
          = (∏ t : Fin n, F t.castSucc (S t.castSucc) (S t.succ)) * F (Fin.last n) (S (Fin.last n)) y := by
      intro y S
      have e0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => X) (Fin.last (n + 1))).symm (y, S)
          = Fin.snoc (α := fun _ : Fin (n + 2) => X) S y := by
        show Fin.insertNth (α := fun _ : Fin (n + 2) => X) (Fin.last (n + 1)) y S
          = Fin.snoc (α := fun _ : Fin (n + 2) => X) S y
        rw [Fin.insertNth_last']
      rw [e0, hΦ]
      simp only []
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
    rw [← hm.integral_comp' (g := Φ), integral_prod_symm (fun z => Φ
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => X) (Fin.last (n + 1))).symm z))
      ((hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 i1)]
    simp only [e, integral_const_mul, hJ]
    rw [integral_mul_const, ih (fun t => F t.castSucc) (fun t => hc _) (fun t => hJ _), pow_succ]

/-! ### The pieces of the action -/

section Pieces
variable {L Nt : ℕ} [NeZero L] [NeZero Nt]

/-- The distance that the temporal plaquette at `(t, e)` sees. -/
def tdist (d : G → ℝ) (U : Lat3.Conf (n3 L Nt) G) (t : ZMod Nt) (e : UVLean.Link L) : ℝ :=
  d ((spat U t e)⁻¹ * gact (temp U t) (spat U (t + 1)) e)

noncomputable def Tsum (d : G → ℝ) (U : Lat3.Conf (n3 L Nt) G) : ℝ :=
  ∑ t : ZMod Nt, ∑ e : UVLean.Link L, tdist d U t e ^ 2

noncomputable def Vsum (D : Gauge G) (U : Lat3.Conf (n3 L Nt) G) : ℝ :=
  ∑ t : ZMod Nt, ∑ x : Sites L, D.f (plaq (spat U t) x)

noncomputable def Esum (D : Gauge G) (d : G → ℝ) (c τ : ℝ) (U : Lat3.Conf (n3 L Nt) G) : ℝ :=
  1 / (16 * τ) * Tsum d U + c ^ 2 / (2 * τ) * Vsum D U

theorem cont_gact_shift (t : ZMod Nt) :
    Continuous (fun U : Lat3.Conf (n3 L Nt) G => gact (temp U t) (spat U (t + 1))) := by
  have h2 : Continuous (fun U : Lat3.Conf (n3 L Nt) G => spat U (t + 1)) :=
    continuous_pi fun e => continuous_apply _
  have h3 : Continuous (fun U : Lat3.Conf (n3 L Nt) G => temp U t) :=
    continuous_pi fun e => continuous_apply _
  exact continuous_gact_pair.comp (h3.prodMk h2)

theorem cont_Tsum {d : G → ℝ} (cd : Continuous d) :
    Continuous (fun U : Lat3.Conf (n3 L Nt) G => Tsum d U) := by
  unfold Tsum tdist
  refine continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun e _ => ?_
  have h1 : Continuous (fun U : Lat3.Conf (n3 L Nt) G => spat U t e) := continuous_apply _
  exact (cd.comp (h1.inv.mul ((continuous_apply e).comp (cont_gact_shift t)))).pow 2

theorem w0_upper {D : Gauge G} {d : G → ℝ} {hK : KernelFacts D} {hP : PlaqFacts D} (hC : PlaqConj D)
    {c τ C1 lm σ : ℝ} {jj : ℕ} (hσ : 0 < σ) (hστ : τ / ((jj : ℝ) + 1) = σ) (hlam : lm = c ^ 2 / τ ^ 2)
    (step : ∀ (ht : 0 < τ / ((jj : ℝ) + 1)) (U V : UVLean.Link L → G),
      (kStepSym (L := L) D hK hP (c ^ 2 / τ ^ 2) ht jj).ev (U, V) ≤
        (C1 * D.p τ 1) ^ (2 * L ^ 2) *
          Real.exp (-(1 / (16 * τ)) * ∑ e : UVLean.Link L, d ((U e)⁻¹ * V e) ^ 2
            - (c ^ 2 / (4 * τ)) * ∑ x : Sites L, (D.f (plaq U x) + D.f (plaq V x))))
    (U : Lat3.Conf (n3 L Nt) G) :
    w0 (L := L) D hK hP lm hσ jj U ≤ (C1 * D.p τ 1) ^ (2 * L ^ 2 * Nt) * Real.exp (-Esum D d c τ U) := by
    rw [w0_eq_symprod D hK hP hC]
    have ht : 0 < τ / ((jj : ℝ) + 1) := by rw [hστ]; exact hσ
    have one : ∀ t : ZMod Nt, (kStepSym (L := L) D hK hP (lm) hσ jj).ev
          (spat U t, gact (temp U t) (spat U (t + 1)))
        ≤ (C1 * D.p τ 1) ^ (2 * L ^ 2) * Real.exp (-(1 / (16 * τ)) * ∑ e, tdist d U t e ^ 2
          - c ^ 2 / (4 * τ) * ∑ x : Sites L, (D.f (plaq (spat U t) x) + D.f (plaq (spat U (t + 1)) x))) := by
      intro t
      have h := step ht (spat U t) (gact (temp U t) (spat U (t + 1)))
      have e2 : ∀ x, D.f (plaq (gact (temp U t) (spat U (t + 1))) x) = D.f (plaq (spat U (t + 1)) x) := by
        intro x; rw [plaq_gact, hC]
      simp only [e2] at h
      have e3 : ∀ (s : ℝ) (hs : 0 < s), s = σ →
          (kStepSym (L := L) D hK hP (c ^ 2 / τ ^ 2) hs jj).ev
              (spat U t, gact (temp U t) (spat U (t + 1)))
            = (kStepSym (L := L) D hK hP (lm) hσ jj).ev
              (spat U t, gact (temp U t) (spat U (t + 1))) := by
        intro s hs e
        subst e
        rw [hlam]
      rw [e3 _ ht hστ] at h
      exact h
    refine (Finset.prod_le_prod₀ (fun t _ => ?_) (fun t _ => one t)).trans (le_of_eq ?_)
    · rw [kStepSym_path]
      refine integral_nonneg fun W => ?_
      unfold pathProd
      refine Finset.prod_nonneg fun a _ => ?_
      rw [ev_kSym]
      exact mul_nonneg (mul_nonneg (wf_pos D _ _ _).le
        (Finset.prod_nonneg fun e _ => (hK.pos _ hσ _).le)) (wf_pos D _ _ _).le
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card, ← pow_mul,
        ← Real.exp_sum]
      congr 2
      have shiftV : ∑ t : ZMod Nt, ∑ x : Sites L, D.f (plaq (spat U (t + 1)) x) = Vsum D U :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod Nt)) (fun t => ∑ x : Sites L, D.f (plaq (spat U t) x))
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [shiftV]
      simp only [Esum, Tsum, Vsum]
      ring

theorem cost_bad {D : Gauge G} {d : G → ℝ} {D0 : ℕ} (hF : HeatFacts D d D0) (hP : PlaqFacts D)
    (Lg : Lat3.LieData G) (hv : ∀ g, D.f g = Lg.dist1 g ^ 2) (hch : ∀ g, Lg.dist1 g ≤ d g)
    {c τ p q : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (τ0 : 0 < τ) (q0 : 0 ≤ q) (q2 : q ^ 2 = p ^ 2 * τ)
    (qs : q ^ 2 / (Real.pi * Lg.ρ / 2) ^ 2 ≤ 1 / 16) (U : Lat3.Conf (n3 L Nt) G)
    (hU : ∀ s : Lat3.Site (n3 L Nt), ∃ I b, Lat3.hol U (face s I b) I ∉ goodSet Lg q) :
    c ^ 2 / (16 * (Real.pi * Lg.ρ / 2) ^ 2) * p ^ 2 * (Fintype.card (Lat3.Site (n3 L Nt)) : ℝ) / 2
      ≤ Esum D d c τ U := by
  classical
  have hρ := Lg.ρ_pos
  have hpi := Real.pi_pos
  set Kl : ℝ := Real.pi * Lg.ρ / 2 with hKl
  have hKl0 : 0 < Kl := by positivity
  set κ : ℝ := c ^ 2 / (16 * Kl ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  set N := Fintype.card (Lat3.Site (n3 L Nt)) with hNd
  set site : ZMod Nt × Sites L → Lat3.Site (n3 L Nt) := fun z => mk3 L Nt z.2.1 z.2.2 z.1 with hsite
  have site_bij : Function.Bijective site := by
    constructor
    · rintro ⟨t, x, y⟩ ⟨t', x', y'⟩ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp only [hsite, mk3] at h0 h1 h2
      subst h0 h1 h2; rfl
    · intro z
      exact ⟨(z 2, (z 0, z 1)), (site_eq L Nt z).symm⟩
  set se : ZMod Nt × Sites L ≃ Lat3.Site (n3 L Nt) := Equiv.ofBijective site site_bij with hse
  set bad : Lat3.Site (n3 L Nt) → Fin 3 → ℝ := fun z I =>
    if Lat3.hol U z I ∈ goodSet Lg q then 0 else 1 with hbad
  have bad0 : ∀ z I, 0 ≤ bad z I := fun z I => by simp only [hbad]; split_ifs <;> norm_num
  have face_le : ∀ I b, ∑ z, bad (face z I b) I = ∑ z, bad z I := by
    intro I b
    cases b
    · rfl
    · simp only [face, if_true]
      exact Equiv.sum_comp (Equiv.addRight (Lat3.ee (n3 L Nt) (normal I))) (fun z => bad z I)
  have each : ∀ s : Lat3.Site (n3 L Nt), (1 : ℝ) ≤ ∑ I, ∑ b : Bool, bad (face s I b) I := by
    intro s
    obtain ⟨I, b, hIb⟩ := hU s
    have e1 : bad (face s I b) I = 1 := by simp only [hbad]; rw [if_neg hIb]
    calc (1 : ℝ) = bad (face s I b) I := e1.symm
      _ ≤ ∑ b : Bool, bad (face s I b) I :=
          Finset.single_le_sum (f := fun b => bad (face s I b) I) (fun _ _ => bad0 _ _)
            (Finset.mem_univ b)
      _ ≤ _ := Finset.single_le_sum (f := fun I => ∑ b : Bool, bad (face s I b) I)
            (fun _ _ => Finset.sum_nonneg fun _ _ => bad0 _ _) (Finset.mem_univ I)
  have count : (N : ℝ) ≤ 2 * ∑ z, ∑ I, bad z I := by
    have h1 : (N : ℝ) ≤ ∑ s, ∑ I, ∑ b : Bool, bad (face s I b) I := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun s _ => each s)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hNd]
    refine h1.trans (le_of_eq ?_)
    rw [Finset.sum_comm, Finset.sum_comm (f := fun z I => bad z I), Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_comm, Fintype.sum_bool, face_le, face_le, two_mul]
  set price : Lat3.Site (n3 L Nt) → Fin 3 → ℝ := fun z I =>
    if I = 0 then c ^ 2 / (2 * τ) * D.f (Lat3.hol U z I)
    else 1 / (16 * τ) * d (Lat3.hol U z I) ^ 2 with hprice
  have pay : ∀ z I, κ * p ^ 2 * bad z I ≤ price z I := by
    intro z I
    have pr0 : 0 ≤ price z I := by
      simp only [hprice]; split_ifs
      · exact mul_nonneg (by positivity) (hP.nonneg _)
      · positivity
    simp only [hbad]
    split_ifs with h
    · simpa using pr0
    rw [mul_one]
    have b := bad_dist1 Lg q0 qs h
    rw [← hKl, q2] at b
    have d1 := Lg.dist1_nonneg (Lat3.hol U z I)
    simp only [hprice]
    split_ifs
    · rw [hv]
      have h1 := mul_le_mul_of_nonneg_left b (show 0 ≤ c ^ 2 / (2 * τ) by positivity)
      refine le_trans ?_ h1
      have e1 : c ^ 2 / (2 * τ) * (p ^ 2 * τ / Kl ^ 2) = 8 * (κ * p ^ 2) := by
        rw [hκ]; field_simp; ring
      rw [e1]
      have : 0 ≤ κ * p ^ 2 := by positivity
      linarith
    · have h2 : p ^ 2 * τ / Kl ^ 2 ≤ d (Lat3.hol U z I) ^ 2 :=
        b.trans (pow_le_pow_left₀ d1 (hch _) 2)
      have h1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (16 * τ) by positivity)
      refine le_trans ?_ h1
      have e1 : 1 / (16 * τ) * (p ^ 2 * τ / Kl ^ 2) = p ^ 2 / (16 * Kl ^ 2) := by
        field_simp
      have e2 : κ * p ^ 2 = c ^ 2 * (p ^ 2 / (16 * Kl ^ 2)) := by rw [hκ]; ring
      rw [e1, e2]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc.le hc1)
  have total : ∑ z, ∑ I, price z I = Esum D d c τ U := by
    rw [← Equiv.sum_comp se (fun z => ∑ I, price z I), Fintype.sum_prod_type]
    have h0 : ∀ t x, Lat3.hol U (se (t, x)) 0 = plaq (spat U t) x := by
      intro t x
      show Lat3.hol U (mk3 L Nt x.1 x.2 t) 0 = _
      unfold Lat3.hol plaq spat
      simp only [Lat3.planeDirs]
      have s0 : Lat3.shift 0 (mk3 L Nt x.1 x.2 t) = mk3 L Nt (shift 0 x).1 (shift 0 x).2 t := by
        funext i; fin_cases i <;> simp [Lat3.shift, Lat3.ee, mk3, shift] <;> first | rfl | exact add_zero _
      have s1 : Lat3.shift 1 (mk3 L Nt x.1 x.2 t) = mk3 L Nt (shift 1 x).1 (shift 1 x).2 t := by
        funext i; fin_cases i <;> simp [Lat3.shift, Lat3.ee, mk3, shift] <;> first | rfl | exact add_zero _
      rw [s0, s1]; rfl
    have h12 : ∀ (t : ZMod Nt) (x : Sites L) (μ : Fin 2),
        d (Lat3.hol U (se (t, x)) μ.succ) = tdist d U t (x, μ) := by
      intro t x μ
      show d (Lat3.hol U (mk3 L Nt x.1 x.2 t) μ.succ) = _
      have s2 : Lat3.shift 2 (mk3 L Nt x.1 x.2 t) = mk3 L Nt x.1 x.2 (t + 1) := by
        funext i; fin_cases i <;> simp [Lat3.shift, Lat3.ee, mk3] <;> first | rfl | exact add_zero _
      have sμ : Lat3.shift μ.castSucc (mk3 L Nt x.1 x.2 t)
          = mk3 L Nt (shift μ x).1 (shift μ x).2 t := by
        funext i; fin_cases μ <;> fin_cases i <;> simp [Lat3.shift, Lat3.ee, mk3, shift] <;> first | rfl | exact add_zero _
      have hol : Lat3.hol U (mk3 L Nt x.1 x.2 t) μ.succ
          = spat U t (x, μ) * (gact (temp U t) (spat U (t + 1)) (x, μ))⁻¹ := by
        have p1 : Lat3.planeDirs μ.succ = (μ.castSucc, 2) := by
          fin_cases μ <;> rfl
        unfold Lat3.hol
        simp only [p1]
        rw [s2, sμ]
        simp only [gact, spat, temp, mul_inv_rev, inv_inv, mul_assoc]
      rw [hol]
      simp only [tdist]
      set u := spat U t (x, μ)
      set w := gact (temp U t) (spat U (t + 1)) (x, μ)
      have e1 : u * w⁻¹ = w * (w⁻¹ * u) * w⁻¹ := by rw [mul_inv_cancel_left]
      rw [e1, hF.d_conj, ← hF.d_inv (w⁻¹ * u), mul_inv_rev, inv_inv]
    have row : ∀ t x, ∑ I, price (se (t, x)) I
        = c ^ 2 / (2 * τ) * D.f (plaq (spat U t) x) + 1 / (16 * τ) * ∑ μ : Fin 2, tdist d U t (x, μ) ^ 2 := by
      intro t x
      rw [Fin.sum_univ_succ]
      simp only [hprice, if_true, Fin.succ_ne_zero, if_false, h0, h12]
      rw [Finset.mul_sum]
    simp only [row, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Esum, Tsum, Vsum]
    rw [add_comm]
    congr 2
    exact Finset.sum_congr rfl fun t _ => (Fintype.sum_prod_type (fun e => tdist d U t e ^ 2)).symm
  have h1 : κ * p ^ 2 * ∑ z, ∑ I, bad z I ≤ Esum D d c τ U := by
    rw [← total, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun I _ => pay z I
  have h2 := mul_le_mul_of_nonneg_left count (show 0 ≤ κ * p ^ 2 / 2 by positivity)
  linarith

/-- The temporal Gaussian factor integrated: one time step is left over. -/
theorem int_temporal {d : G → ℝ} (cd : Continuous d) (τ : ℝ) (τ0 : 0 < τ) :
    ∫ U, Real.exp (-(1 / (32 * τ)) * Tsum d U) ∂(Lat3.eta (n3 L Nt) G)
      ≤ ((∫ g, Real.exp (-(d g ^ 2 / (32 * τ))) ∂(haarP G)) ^ (2 * L ^ 2)) ^ (Nt - 1) := by
  set φ : G → ℝ := fun g => Real.exp (-(d g ^ 2 / (32 * τ))) with hφ
  have cφ : Continuous φ := by simp only [hφ]; fun_prop
  set I : ℝ := ∫ g, φ g ∂(haarP G) with hId
  have I0 : 0 ≤ I := integral_nonneg fun g => (Real.exp_pos _).le
  set F : Lat3.Conf (n3 L Nt) G → ℝ := fun U => Real.exp (-(1 / (32 * τ)) * Tsum d U) with hFd
  change ∫ U, F U ∂(Lat3.eta (n3 L Nt) G) ≤ (I ^ (2 * L ^ 2)) ^ (Nt - 1)
  obtain ⟨k, hk⟩ : ∃ k, Nt = k + 1 := ⟨Nt - 1, by have := NeZero.ne Nt; omega⟩
  subst hk
  have hPsi := mp_Psi (G := G) L (k + 1)
  set F' : (ZMod (k + 1) → UVLean.Link L → G) × (ZMod (k + 1) → Sites L → G) → ℝ :=
    fun z => Real.exp (-(1 / (32 * τ)) * ∑ t, ∑ e,
      d ((z.1 t e)⁻¹ * gact (z.2 t) (z.1 (t + 1)) e) ^ 2) with hF'
  have cF' : Continuous F' := by
    simp only [hF']
    refine (continuous_const.mul (continuous_finsetSum _ fun t _ =>
      continuous_finsetSum _ fun e _ => ?_)).rexp
    have h1 : Continuous (fun z : (ZMod (k + 1) → UVLean.Link L → G) × (ZMod (k + 1) → Sites L → G) =>
        z.1 t e) := (continuous_apply e).comp ((continuous_apply t).comp continuous_fst)
    have h3 : Continuous (fun z : (ZMod (k + 1) → UVLean.Link L → G) × (ZMod (k + 1) → Sites L → G) =>
        (z.2 t, z.1 (t + 1))) :=
      ((continuous_apply t).comp continuous_snd).prodMk ((continuous_apply (t + 1)).comp continuous_fst)
    have h2 : Continuous (fun z : (ZMod (k + 1) → UVLean.Link L → G) × (ZMod (k + 1) → Sites L → G) =>
        gact (z.2 t) (z.1 (t + 1))) :=
      Continuous.comp (g := fun p : (Sites L → G) × (UVLean.Link L → G) => gact p.1 p.2)
        continuous_gact_pair h3
    exact (cd.comp (h1.inv.mul ((continuous_apply e).comp h2))).pow 2
  have e1 : ∫ U, F U ∂(Lat3.eta (n3 L (k + 1)) G)
      = ∫ z, F' z ∂((Measure.pi fun _ : ZMod (k + 1) => μL L G).prod
          (Measure.pi fun _ : ZMod (k + 1) => νL L G)) := by
    have e2 : ∀ U, F U = F' (Psi L (k + 1) U) := by
      intro U
      rw [Psi_apply]
      simp only [hFd, hF', Tsum, tdist]
    simp only [e2]
    exact hPsi.integral_comp' (g := F')
  rw [e1, integral_prod_symm F' (integral_contG _ cF')]
  have inner : ∀ H : ZMod (k + 1) → Sites L → G,
      ∫ S, F' (S, H) ∂(Measure.pi fun _ : ZMod (k + 1) => μL L G) ≤ (I ^ (2 * L ^ 2)) ^ k := by
    intro H
    set f : Fin k → (UVLean.Link L → G) → (UVLean.Link L → G) → ℝ := fun t x y =>
      ∏ e, φ ((x e)⁻¹ * gact (H t.castSucc) y e) with hf'
    have cf : ∀ t, Continuous (fun z : (UVLean.Link L → G) × (UVLean.Link L → G) => f t z.1 z.2) := by
      intro t
      have hg : Continuous (fun z : (UVLean.Link L → G) × (UVLean.Link L → G) => gact (H t.castSucc) z.2) :=
        Continuous.comp (g := fun p : (Sites L → G) × (UVLean.Link L → G) => gact p.1 p.2)
          continuous_gact_pair
          (show Continuous (fun z : (UVLean.Link L → G) × (UVLean.Link L → G) => (H t.castSucc, z.2)) from
            continuous_const.prodMk continuous_snd)
      refine continuous_finsetProd _ fun e _ => Continuous.comp (g := φ) cφ (Continuous.mul ?_ ?_)
      · have h1 : Continuous (fun z : (UVLean.Link L → G) × (UVLean.Link L → G) => z.1 e) :=
          (continuous_apply e).comp continuous_fst
        exact h1.inv
      · exact Continuous.comp (g := fun y : UVLean.Link L → G => y e) (continuous_apply e) hg
    have fJ : ∀ t x, ∫ y, f t x y ∂(μL L G) = I ^ (2 * L ^ 2) := by
      intro t x
      have hg := mp_gact (L := L) (G := G) (H t.castSucc)
      have c1 : Continuous (fun y : UVLean.Link L → G => ∏ e, φ ((x e)⁻¹ * y e)) :=
        continuous_finsetProd _ fun e _ => cφ.comp (continuous_const.mul (continuous_apply e))
      have m1 : ∫ y, f t x y ∂(μL L G) = ∫ y, ∏ e, φ ((x e)⁻¹ * y e) ∂(μL L G) := by
        conv_rhs => rw [← hg.map_eq]
        rw [integral_map hg.measurable.aemeasurable c1.aestronglyMeasurable]
      rw [m1]
      unfold μL
      rw [integral_fintype_prod_eq_prod (fun e g => φ ((x e)⁻¹ * g))]
      have m2 : ∀ e, ∫ g, φ ((x e)⁻¹ * g) ∂(haarP G) = I := fun e =>
        integral_mul_left_eq_self φ (x e)⁻¹
      rw [Finset.prod_congr rfl fun e _ => m2 e, Finset.prod_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin, sq, mul_comm]
    have drop : ∀ S : ZMod (k + 1) → UVLean.Link L → G,
        F' (S, H) ≤ ∏ t : Fin k, f t (S t.castSucc) (S t.succ) := by
      intro S
      set w : Fin (k + 1) → ℝ := fun t => ∑ e,
        d ((S t e)⁻¹ * gact (H t) (S (t + 1 : Fin (k + 1))) e) ^ 2 with hw
      have e2 : ∏ t : Fin k, f t (S t.castSucc) (S t.succ)
          = Real.exp (-(1 / (32 * τ)) * ∑ t : Fin k, w t.castSucc) := by
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun t _ => ?_
        simp only [hf', hw, hφ]
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        have : (t.castSucc + 1 : Fin (k + 1)) = t.succ := Fin.coeSucc_eq_succ
        rw [this]; ring
      rw [e2]
      refine Real.exp_le_exp.2 ?_
      have le : ∑ t : Fin k, w t.castSucc ≤ ∑ t : Fin (k + 1), w t := by
        rw [Fin.sum_univ_castSucc]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact mul_le_mul_of_nonpos_left le (neg_nonpos.2 (by positivity))
    have c1 : Continuous (fun S : ZMod (k + 1) → UVLean.Link L → G => F' (S, H)) :=
      Continuous.comp (g := F') cF'
        (show Continuous (fun S : ZMod (k + 1) → UVLean.Link L → G => (S, H)) from
          continuous_id.prodMk continuous_const)
    have c2 : Continuous (fun S : ZMod (k + 1) → UVLean.Link L → G =>
        ∏ t : Fin k, f t (S t.castSucc) (S t.succ)) := cont_chain_prod k f cf
    refine le_trans (integral_mono (integral_contG _ c1) (integral_contG _ c2) drop) (le_of_eq ?_)
    exact chain_integral (μL L G) (I ^ (2 * L ^ 2)) k f cf fJ
  have c3 : Continuous (fun H : ZMod (k + 1) → Sites L → G =>
      ∫ S, F' (S, H) ∂(Measure.pi fun _ : ZMod (k + 1) => μL L G)) := by
    have := continuous_parametric_integral_of_continuous
      (μ := Measure.pi fun _ : ZMod (k + 1) => μL L G) (s := Set.univ)
      (f := fun (H : ZMod (k + 1) → Sites L → G) (S : ZMod (k + 1) → UVLean.Link L → G) => F' (S, H))
      (Continuous.comp (g := F') cF'
        (show Continuous (fun p : (ZMod (k + 1) → Sites L → G) × (ZMod (k + 1) → UVLean.Link L → G) =>
          (p.2, p.1)) from continuous_snd.prodMk continuous_fst)) isCompact_univ
    simpa [Measure.restrict_univ] using this
  refine le_trans (integral_mono (integral_contG _ c3) (integrable_const _) inner) ?_
  rw [integral_const, probReal_univ, one_smul, Nat.add_sub_cancel]

end Pieces

/-- The two heat-kernel sizes that the numerator needs. -/
theorem heat_sizes {D : Gauge G} {d : G → ℝ} {D0 : ℕ} (hK : KernelFacts D) (cd : Continuous d)
    {Ce Cf0 τ : ℝ} (hCe : 0 < Ce) (hCf0 : 0 < Cf0) (τ0 : 0 < τ) (τ4 : τ ≤ 1 / 4) (t4 : 32 * Ce * τ ≤ 1 / 4)
    (he : ∀ t, 0 < t → t ≤ 1 / 4 → ∀ g, D.p t 1 * Real.exp (-(Ce * d g ^ 2 / t)) / Ce ≤ D.p t g ∧
      D.p t g ≤ Ce * D.p t 1 * Real.exp (-(d g ^ 2 / (8 * t))))
    (hf : ∀ t : ℝ, 0 < t → t ≤ 1 / 4 → t ^ (-(D0 : ℝ) / 2) / Cf0 ≤ D.p t 1 ∧ D.p t 1 ≤ Cf0 * t ^ (-(D0 : ℝ) / 2)) :
    ∫ g, Real.exp (-(d g ^ 2 / (32 * τ))) ∂(haarP G)
        ≤ max 1 (Ce * max 1 Cf0 * (32 * Ce) ^ ((D0 : ℝ) / 2)) * τ ^ ((D0 : ℝ) / 2) ∧
      D.p τ 1 ≤ max 1 Cf0 / τ ^ ((D0 : ℝ) / 2) := by
  set Cf : ℝ := max 1 Cf0 with hCfd
  set t32 : ℝ := 32 * Ce with ht32
  have ht320 : 0 < t32 := by positivity
  set A : ℝ := max 1 (Ce * Cf * t32 ^ ((D0 : ℝ) / 2)) with hAd
  set φ : G → ℝ := fun g => Real.exp (-(d g ^ 2 / (32 * τ))) with hφ
  have cφ : Continuous φ := by simp only [hφ]; fun_prop
  set I : ℝ := ∫ g, φ g ∂(haarP G) with hId
  set s : ℝ := τ ^ ((D0 : ℝ) / 2) with hsd
  have s0 : 0 < s := Real.rpow_pos_of_pos τ0 _
  set P : ℝ := D.p τ 1 with hPd
  change I ≤ A * s ∧ P ≤ Cf / s
  have Ile : I ≤ A * s := by
    have ht0 : 0 < t32 * τ := mul_pos ht320 τ0
    have pt := hK.pos (t32 * τ) ht0 1
    have h1 : ∀ g, φ g ≤ Ce / D.p (t32 * τ) 1 * D.p (t32 * τ) g := by
      intro g
      have h := (he (t32 * τ) ht0 t4 g).1
      have e1 : Ce * d g ^ 2 / (t32 * τ) = d g ^ 2 / (32 * τ) := by
        rw [ht32]; field_simp
      rw [e1] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ pt]
      rw [div_le_iff₀ hCe] at h
      simp only [hφ]
      linarith [show D.p (t32 * τ) 1 * Real.exp (-(d g ^ 2 / (32 * τ)))
        = Real.exp (-(d g ^ 2 / (32 * τ))) * D.p (t32 * τ) 1 by ring,
        show D.p (t32 * τ) g * Ce = Ce * D.p (t32 * τ) g by ring]
    have h2 : I ≤ Ce / D.p (t32 * τ) 1 := by
      have := integral_mono (integral_contG (haarP G) cφ)
        ((integral_contG (haarP G) (cont_p hK ht0)).const_mul (Ce / D.p (t32 * τ) 1)) h1
      rwa [integral_const_mul, hK.mass _ ht0, mul_one] at this
    have h3 := (hf (t32 * τ) ht0 t4).1
    have e2 : (t32 * τ) ^ (-(D0 : ℝ) / 2) = (t32 ^ ((D0 : ℝ) / 2) * s)⁻¹ := by
      rw [neg_div, Real.rpow_neg ht0.le, Real.mul_rpow ht320.le τ0.le]
    rw [e2, div_le_iff₀ hCf0] at h3
    have tp : 0 < t32 ^ ((D0 : ℝ) / 2) * s := mul_pos (Real.rpow_pos_of_pos ht320 _) s0
    have h4 : 1 ≤ D.p (t32 * τ) 1 * Cf * (t32 ^ ((D0 : ℝ) / 2) * s) := by
      have h5 : D.p (t32 * τ) 1 * Cf0 ≤ D.p (t32 * τ) 1 * Cf :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) pt.le
      have h6 := mul_le_mul_of_nonneg_right (h3.trans h5) tp.le
      rwa [inv_mul_cancel₀ tp.ne'] at h6
    refine h2.trans ?_
    rw [div_le_iff₀ pt]
    have h7 : Ce * Cf * t32 ^ ((D0 : ℝ) / 2) ≤ A := le_max_right _ _
    calc Ce = Ce * 1 := (mul_one _).symm
      _ ≤ Ce * (D.p (t32 * τ) 1 * Cf * (t32 ^ ((D0 : ℝ) / 2) * s)) := mul_le_mul_of_nonneg_left h4 hCe.le
      _ = (Ce * Cf * t32 ^ ((D0 : ℝ) / 2)) * s * D.p (t32 * τ) 1 := by ring
      _ ≤ A * s * D.p (t32 * τ) 1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h7 s0.le) pt.le
  have Ple : P ≤ Cf / s := by
    have h := (hf τ τ0 τ4).2
    have e : τ ^ (-(D0 : ℝ) / 2) = s⁻¹ := by rw [neg_div, Real.rpow_neg τ0.le]
    rw [e] at h
    rw [div_eq_mul_inv]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.2 s0.le))
  exact ⟨Ile, Ple⟩

/-- Collecting the powers of `τ`. -/
theorem powers {L Nt N : ℕ} (Nt1 : 1 ≤ Nt) (hN : N = Nt * L ^ 2) {C1 Cf A P s M : ℝ} (C10 : 0 ≤ C1)
    (hCf1 : 1 ≤ Cf) (hA1 : 1 ≤ A) (P0 : 0 ≤ P) (s0 : 0 < s) (Ple : P ≤ Cf / s) (hMd : M = C1 * Cf * A) :
    (C1 * P) ^ (2 * L ^ 2 * Nt) * (A * s) ^ (2 * L ^ 2 * (Nt - 1))
      ≤ M ^ (2 * N) * (s⁻¹) ^ (2 * L ^ 2) := by
  set e1 := 2 * L ^ 2 * Nt with he1
  set e2 := 2 * L ^ 2 * (Nt - 1) with he2
  have h12 : e1 = e2 + 2 * L ^ 2 := by
    rw [he1, he2]
    conv_lhs => rw [← Nat.sub_add_cancel Nt1]
    ring
  have hN2 : 2 * N = e1 := by rw [hN, he1]; ring
  have CP : C1 * P ≤ C1 * Cf * s⁻¹ := by
    rw [mul_assoc, ← div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left Ple C10
  have h1 : (C1 * P) ^ e1 ≤ (C1 * Cf) ^ e1 * (s⁻¹) ^ e1 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg C10 P0) CP _
  have h2 : (A * s) ^ e2 ≤ A ^ e1 * s ^ e2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 (by omega)) (pow_nonneg s0.le _)
  have C1f : 0 ≤ C1 * Cf := mul_nonneg C10 (le_trans zero_le_one hCf1)
  refine (mul_le_mul h1 h2 (pow_nonneg (mul_nonneg (le_trans zero_le_one hA1) s0.le) _)
    (mul_nonneg (pow_nonneg C1f _) (pow_nonneg (inv_nonneg.2 s0.le) _))).trans (le_of_eq ?_)
  have h3 : (s⁻¹) ^ e1 * s ^ e2 = (s⁻¹) ^ (2 * L ^ 2) := by
    rw [h12, add_comm, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ s0.ne', one_pow, mul_one]
  rw [hN2, hMd, mul_pow (C1 * Cf) A, ← h3]
  ring

/-! ### The numerator bound -/

theorem num4b_gen {D : Gauge G} {d : G → ℝ} {D0 : ℕ} {hK : KernelFacts D} {hP : PlaqFacts D}
    (Lg : Lat3.LieData G) (h4a : Step4a D hK hP d) (hF : HeatFacts D d D0) (hC : PlaqConj D)
    (hv : ∀ g, D.f g = Lg.dist1 g ^ 2) (hch : ∀ g, Lg.dist1 g ≤ d g) : Num4b Lg D hK hP := by
  obtain ⟨c4, hc4, C1, hC1, step⟩ := h4a
  obtain ⟨Ce, hCe, he⟩ := hF.two_sided
  obtain ⟨Cf0, hCf0, hf⟩ := hF.diag
  refine ⟨min c4 1, lt_min hc4 one_pos, fun c hc hc1 => ?_⟩
  have hc4' : c ≤ c4 := hc1.trans (min_le_left _ _)
  have hc1' : c ≤ 1 := hc1.trans (min_le_right _ _)
  have hρ := Lg.ρ_pos
  have hpi := Real.pi_pos
  set Kl : ℝ := Real.pi * Lg.ρ / 2 with hKl
  have hKl0 : 0 < Kl := by positivity
  set κ : ℝ := c ^ 2 / (16 * Kl ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  set Cf : ℝ := max 1 Cf0 with hCfd
  have hCf1 : 1 ≤ Cf := le_max_left _ _
  set t32 : ℝ := 32 * Ce with ht32
  have ht320 : 0 < t32 := by positivity
  set A : ℝ := max 1 (Ce * Cf * t32 ^ ((D0 : ℝ) / 2)) with hAd
  have hA1 : 1 ≤ A := le_max_left _ _
  set M : ℝ := C1 * Cf * A with hMd
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC1 hCf1) hA1
  set C : ℝ := max (M ^ 2 * Real.exp (2 * D0 / c)) (4 / κ) with hCd
  have hC1' : 1 ≤ C := by
    refine le_trans ?_ (le_max_left _ _)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (Real.one_le_exp (by positivity))
  refine ⟨C, hC1', ?_⟩
  intro K p0 hp0 L₀ M₀ hL₀ hM₀ hLe hMe
  obtain ⟨a1, ha1, small⟩ := P0OK_small hp0 (show (0 : ℝ) < Kl ^ 2 / 16 by positivity)
  refine ⟨min (min a1 (1 / 4)) (1 / (4 * t32)), by positivity, ?_⟩
  intro l0 hl0 j ha θ L Nt _ _ hLn hNtn m _ hm σ hσ hσe
  set a := tau c l0 j with had
  have hsq : 0 < Real.sqrt l0 := Real.sqrt_pos.2 (by linarith [hl0.1])
  have a0 : 0 < a := by rw [had]; unfold tau; positivity
  have haa1 : a < a1 := lt_of_lt_of_le ha (le_trans (min_le_left _ _) (min_le_left _ _))
  have ha4 : a < 1 / 4 := lt_of_lt_of_le ha (le_trans (min_le_left _ _) (min_le_right _ _))
  have hat : a < 1 / (4 * t32) := lt_of_lt_of_le ha (min_le_right _ _)
  set dv : ℝ := if θ then 2 else 1 with hdv
  have dv1 : 1 ≤ dv := by rw [hdv]; split_ifs <;> norm_num
  set τ : ℝ := a / dv with hτd
  have τ0 : 0 < τ := by rw [hτd]; exact div_pos a0 (by linarith)
  have τa : τ ≤ a := by rw [hτd]; exact div_le_self a0.le dv1
  have τ4 : τ ≤ 1 / 4 := τa.trans ha4.le
  have t4 : t32 * τ ≤ 1 / 4 := by
    have h1 : a * (4 * t32) < 1 := (lt_div_iff₀ (by positivity)).1 hat
    have h2 := mul_le_mul_of_nonneg_left τa ht320.le
    linarith
  set n := j + θ.toNat with hnd
  have hτn : tau c l0 n = τ := by
    rw [hτd, had, hdv, hnd]; unfold tau
    cases θ
    · simp
    · simp only [Bool.toNat_true, if_true, pow_succ]; ring
  set p := p0 a with hpd
  obtain ⟨p00, p2⟩ := small a a0 haa1
  set q := p * g0 θ a with hqd
  have g00 : 0 ≤ g0 θ a := Real.sqrt_nonneg _
  have q0 : 0 ≤ q := mul_nonneg p00 g00
  have q2 : q ^ 2 = p ^ 2 * τ := by
    rw [hqd, mul_pow]; unfold g0
    rw [← hdv, ← hτd, Real.sq_sqrt τ0.le]
  have qs : q ^ 2 / Kl ^ 2 ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity), q2]
    have h1 : p ^ 2 * τ ≤ p ^ 2 * a := mul_le_mul_of_nonneg_left τa (sq_nonneg _)
    linarith
  -- sizes
  have hS : 1 ≤ Sfun (2 * K + 14) a := Nat.one_le_two_pow
  set jj := Sfun (2 * K + 14) a - 1 with hjj
  have hjj1 : ((jj : ℝ) + 1) = (Sfun (2 * K + 14) a : ℝ) := by
    rw [hjj, Nat.cast_sub hS]; simp
  have hστ : τ / ((jj : ℝ) + 1) = σ := by rw [hjj1, hσe, hτn]
  have hL2 : 2 ≤ L := by
    have h1 : 2 ≤ L₀ := by
      obtain ⟨k, hk⟩ := hLe
      omega
    rw [hLn]
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (by positivity))
  have hlam : lam l0 n = c ^ 2 / τ ^ 2 := by
    have hl : Real.sqrt l0 ^ 2 = l0 := Real.sq_sqrt (by linarith [hl0.1])
    rw [← hτn]; unfold lam tau
    have h4 : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    field_simp
    rw [hl]
  -- the plaquettes of the finest torus
  set N := Fintype.card (Cell m) with hNd
  set cs : Cell m ≃ Lat3.Site (n3 L Nt) := Equiv.piCongrRight fun i => (ZMod.ringEquivCongr (hm i)).toEquiv
    with hcs
  have hcsite : ∀ b, csite m hm b = cs b := fun b => rfl
  set site : ZMod Nt × Sites L → Lat3.Site (n3 L Nt) := fun z => mk3 L Nt z.2.1 z.2.2 z.1 with hsite
  have site_bij : Function.Bijective site := by
    constructor
    · rintro ⟨t, x, y⟩ ⟨t', x', y'⟩ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp only [hsite, mk3] at h0 h1 h2
      subst h0 h1 h2; rfl
    · intro z
      exact ⟨(z 2, (z 0, z 1)), (site_eq L Nt z).symm⟩
  set se : ZMod Nt × Sites L ≃ Lat3.Site (n3 L Nt) := Equiv.ofBijective site site_bij with hse
  have hN : N = Nt * L ^ 2 := by
    rw [hNd, Fintype.card_congr (cs.trans se.symm), Fintype.card_prod, ZMod.card, Fintype.card_prod,
      ZMod.card, sq]
  set P : ℝ := D.p τ 1 with hPd
  have P0 : 0 < P := hK.pos τ τ0 1
  have C10 : 0 < C1 := lt_of_lt_of_le one_pos hC1
  have upper : ∀ U : Lat3.Conf (n3 L Nt) G,
      w0 (L := L) D hK hP (lam l0 n) hσ jj U ≤ (C1 * P) ^ (2 * L ^ 2 * Nt) * Real.exp (-Esum D d c τ U) :=
    fun U => w0_upper (d := d) hC hσ hστ hlam (fun ht X Y => step c hc hc4' τ τ0 τ4 jj L hL2 ht X Y) U
  have cost : ∀ U ∈ ⋂ b : Cell m, Ev m hm (goodSet Lg q) b,
      κ * p ^ 2 * (N : ℝ) / 2 ≤ Esum D d c τ U := by
    intro U hU
    have h := cost_bad hF hP Lg hv hch hc hc1' τ0 q0 q2 qs U (fun s => by
      have h := mem_iInter.1 hU (cs.symm s)
      obtain ⟨I, b, hIb⟩ := h
      rw [hcsite, Equiv.apply_symm_apply] at hIb
      exact ⟨I, b, hIb⟩)
    rwa [← Fintype.card_congr cs] at h
  have cd := hF.d_cont
  set s : ℝ := τ ^ ((D0 : ℝ) / 2) with hsd
  have s0 : 0 < s := Real.rpow_pos_of_pos τ0 _
  set I : ℝ := ∫ g, Real.exp (-(d g ^ 2 / (32 * τ))) ∂(haarP G) with hId
  have I0 : 0 ≤ I := integral_nonneg fun g => (Real.exp_pos _).le
  obtain ⟨Ile, Ple⟩ : I ≤ A * s ∧ P ≤ Cf / s :=
    heat_sizes hK cd hCe hCf0 τ0 τ4 t4 he hf
  set F : Lat3.Conf (n3 L Nt) G → ℝ := fun U => Real.exp (-(1 / (32 * τ)) * Tsum d U) with hFd
  have cF : Continuous F := (continuous_const.mul (cont_Tsum cd)).rexp
  have intF : ∫ U, F U ∂(Lat3.eta (n3 L Nt) G) ≤ (A * s) ^ (2 * L ^ 2 * (Nt - 1)) := by
    refine (int_temporal cd τ τ0).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_left₀ I0 Ile _
  -- assembly
  set B : ℝ := (C1 * P) ^ (2 * L ^ 2 * Nt) * Real.exp (-(κ * p ^ 2 * (N : ℝ) / 4)) with hBd
  have B0 : 0 ≤ B := mul_nonneg (pow_nonneg (mul_nonneg C10.le P0.le) _) (Real.exp_pos _).le
  set S : Set (Lat3.Conf (n3 L Nt) G) := ⋂ b : Cell m, Ev m hm (goodSet Lg q) b with hSd
  have mS : MeasurableSet S := MeasurableSet.iInter fun b => meas_Ev m hm _ (goodSet_meas Lg q) b
  have le_on : ∀ U ∈ S, w0 (L := L) D hK hP (lam l0 n) hσ jj U ≤ B * F U := by
    intro U hU
    refine (upper U).trans ?_
    rw [hBd, mul_assoc ((C1 * P) ^ (2 * L ^ 2 * Nt))]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (mul_nonneg C10.le P0.le) _)
    simp only [hFd]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := cost U hU
    have V0 : 0 ≤ Vsum D U := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hP.nonneg _
    have h2 : 1 / (16 * τ) * Tsum d U ≤ Esum D d c τ U := by
      unfold Esum
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) V0)
    have e1 : -(1 / (32 * τ)) * Tsum d U = -(1 / (16 * τ) * Tsum d U) / 2 := by ring
    linarith
  have cw := cont_w0 (L := L) (Nt := Nt) D hK hP (lam l0 n) hσ jj (G := G)
  have step1 : ∫ U in S, w0 (L := L) D hK hP (lam l0 n) hσ jj U ∂(Lat3.eta (n3 L Nt) G)
      ≤ B * (A * s) ^ (2 * L ^ 2 * (Nt - 1)) := by
    have i1 : Integrable (fun U => w0 (L := L) D hK hP (lam l0 n) hσ jj U) (Lat3.eta (n3 L Nt) G) :=
      cw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun U => B * F U) (Lat3.eta (n3 L Nt) G) :=
      (cF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
    refine (setIntegral_mono_on i1.integrableOn i2.integrableOn mS le_on).trans ?_
    refine (setIntegral_le_integral i2 (Filter.Eventually.of_forall fun U =>
      mul_nonneg B0 (Real.exp_pos _).le)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left intF B0
  refine step1.trans ?_
  -- the powers of `τ`
  have Nt1 : 1 ≤ Nt := Nat.one_le_iff_ne_zero.2 (NeZero.ne Nt)
  have pow1 : (C1 * P) ^ (2 * L ^ 2 * Nt) * (A * s) ^ (2 * L ^ 2 * (Nt - 1))
      ≤ M ^ (2 * N) * (s⁻¹) ^ (2 * L ^ 2) :=
    powers Nt1 hN C10.le hCf1 hA1 P0.le s0 Ple hMd
  have pow2 : (s⁻¹) ^ (2 * L ^ 2) ≤ Real.exp (2 * D0 / c) ^ N := by
    have e1 : s⁻¹ = Real.exp ((D0 : ℝ) / 2 * Real.log τ⁻¹) := by
      rw [hsd, Real.rpow_def_of_pos τ0, ← Real.exp_neg, Real.log_inv]; congr 1; ring
    have lg : Real.log τ⁻¹ ≤ τ⁻¹ := (Real.log_le_sub_one_of_pos (inv_pos.2 τ0)).trans (by linarith)
    have ti : τ⁻¹ ≤ 2 * (Nt : ℝ) / c := by
      have e2 : τ⁻¹ = (2 : ℝ) ^ n * Real.sqrt l0 / c := by
        rw [← hτn]; unfold tau; field_simp
      have sq2 : Real.sqrt l0 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith [hl0.2]
      have pn : (2 : ℝ) ^ n ≤ (Nt : ℝ) := by
        rw [hNtn]; push_cast
        exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hM₀)
      rw [e2]
      refine div_le_div_of_nonneg_right ?_ hc.le
      rw [mul_comm 2]
      exact mul_le_mul pn sq2 hsq.le (Nat.cast_nonneg _)
    rw [e1, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left (lg.trans ti) (show (0 : ℝ) ≤ (D0 : ℝ) / 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ((2 * L ^ 2 : ℕ) : ℝ) by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [hN]; push_cast; ring
  have base : (M ^ 2 * Real.exp (2 * D0 / c)) ^ N ≤ C ^ N :=
    pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
  have ex : Real.exp (-(κ * p ^ 2 * (N : ℝ) / 4)) ≤ Real.exp (-p ^ 2 * (N : ℝ) / C) := by
    refine Real.exp_le_exp.2 ?_
    have C0 : 0 < C := lt_of_lt_of_le one_pos hC1'
    have h1 : 4 / κ ≤ C := le_max_right _ _
    have h2 : 1 / C ≤ κ / 4 := by
      rw [div_le_iff₀ C0]
      rw [div_le_iff₀ hκ0] at h1
      linarith [show κ / 4 * C = C * κ / 4 by ring]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ p ^ 2 * (N : ℝ) by positivity)
    linarith [show -p ^ 2 * (N : ℝ) / C = -(p ^ 2 * (N : ℝ) * (1 / C)) by ring,
      show κ * p ^ 2 * (N : ℝ) / 4 = p ^ 2 * (N : ℝ) * (κ / 4) by ring]
  have M0 : 0 ≤ M := le_trans zero_le_one hM1
  calc B * (A * s) ^ (2 * L ^ 2 * (Nt - 1))
      = ((C1 * P) ^ (2 * L ^ 2 * Nt) * (A * s) ^ (2 * L ^ 2 * (Nt - 1)))
          * Real.exp (-(κ * p ^ 2 * (N : ℝ) / 4)) := by rw [hBd]; ring
    _ ≤ (M ^ 2 * Real.exp (2 * D0 / c)) ^ N * Real.exp (-(κ * p ^ 2 * (N : ℝ) / 4)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        refine pow1.trans ?_
        rw [mul_pow (M ^ 2), ← pow_mul M]
        exact mul_le_mul_of_nonneg_left pow2 (pow_nonneg M0 _)
    _ ≤ _ := mul_le_mul base ex (Real.exp_pos _).le
        (pow_nonneg (le_trans zero_le_one hC1') _)

/-- **4b for U(1).** -/
theorem num4b_U1 : Num4b Lat3.lieU1 U1 U1k.kernelFacts_U1 U1_plaq :=
  num4b_gen Lat3.lieU1 step4a_U1 heatFacts_U1 U1_plaqConj
    (fun z => by
      show 2 - 2 * (z : ℂ).re = ‖(z : ℂ) - 1‖ ^ 2
      have h := Circle.normSq_coe z
      rw [Complex.normSq_apply] at h
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      linear_combination -h)
    (fun z => Gauss.norm_sub_one_le_dist1 z)

/-- **4b for SU(2).** -/
theorem num4b_SU2 : Num4b Lat3.lieSU2 SU2 kernel_SU2 SU2_plaq :=
  num4b_gen Lat3.lieSU2 step4a_SU2 heatFacts_SU2 SU2_plaqConj
    (fun g => by
      show 2 - 2 * (S3.val g).re = ‖S3.val g - 1‖ ^ 2
      have h := S3.norm_val g
      have h2 : Quaternion.normSq (S3.val g) = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, h, one_mul]
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
      rw [Quaternion.normSq_def'] at h2 ⊢
      simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, sub_zero]
      linear_combination -h2)
    (fun g => Gauss.norm_sub_one_le_dist2 g)

end UVLean.Rp
