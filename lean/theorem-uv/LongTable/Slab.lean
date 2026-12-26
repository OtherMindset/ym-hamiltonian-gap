/- the slab weights `R_A`, `R_B`, their marginals and the two trace identities
   `∫ρ_A = Z_m`, `∫ρ_B = Z_{2m}` (and `∫ρ_0 = Z_free`). -/
import LongTable.Marginal
import LongTable.SliceIndep

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

/-- Slab space: `A = X × Z`, `Z = X × (Sites → G)`, a point `((U, (Y, h)), V)`. -/
abbrev SlabIn (L : ℕ) (G : Type) := (Link L → G) × ((Link L → G) × (Sites L → G))

/-- The slab weight `wU(U) wY(Y) q_t(U,Y) q_t(Y, h·V)`. -/
noncomputable def slabR (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t)
    (wU wY : (Link L → G) → ℝ) (hU : Continuous wU) (hY : Continuous wY) :
    C(SlabIn L G × (Link L → G), ℝ) :=
  ⟨fun p => wU p.1.1 * wY p.1.2.1 * qf D t p.1.1 p.1.2.1 * qf D t p.1.2.1 (gact p.1.2.2 p.2), by
    have hq := cont_qf (L := L) D hK ht
    have h1 : Continuous (fun p : SlabIn L G × (Link L → G) => qf D t p.1.1 p.1.2.1) :=
      hq.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst)))
    have h2 : Continuous (fun p : SlabIn L G × (Link L → G) => qf D t p.1.2.1 (gact p.1.2.2 p.2)) :=
      hq.comp ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_gact_pair.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))
    exact ((((hU.comp (continuous_fst.comp continuous_fst)).mul
      (hY.comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))).mul h1).mul h2)⟩

theorem slabR_apply (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t)
    (wU wY : (Link L → G) → ℝ) (hU : Continuous wU) (hY : Continuous wY) (U Y : Link L → G)
    (h : Sites L → G) (V : Link L → G) :
    slabR D hK ht wU wY hU hY ((U, (Y, h)), V) = wU U * wY Y * qf D t U Y * qf D t Y (gact h V) := rfl

/-- The marginal of a slab kernel. -/
theorem marg_slab (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t)
    (wU wY : (Link L → G) → ℝ) (hU : Continuous wU) (hY : Continuous wY) (U V : Link L → G) :
    (marg (μL L G) ((μL L G).prod (νL L G)) (slabR D hK ht wU wY hU hY)).ev (U, V)
      = ∫ Y, wU U * qf D t U Y * (wY Y * xf D t Y V) ∂(μL L G) := by
  rw [ev_marg]
  have hc : Continuous (fun z : (Link L → G) × (Sites L → G) => slabR D hK ht wU wY hU hY ((U, z), V)) :=
    (slabR D hK ht wU wY hU hY).continuous.comp (by fun_prop)
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
  show (∫ h, slabR D hK ht wU wY hU hY ((U, (Y, h)), V) ∂νL L G) = _
  simp only [slabR_apply]
  rw [integral_const_mul]
  unfold xf
  ring

/-- `∫ q_t(U,Y) x_t(Y,V) dY = x_{2t}(U,V)`. -/
theorem int_qf_xf (D : Gauge G) (hK : KernelFacts D) {t : ℝ} (ht : 0 < t) (U V : Link L → G) :
    ∫ Y, qf D t U Y * xf D t Y V ∂(μL L G) = xf D (t + t) U V := by
  unfold xf
  have h1 : ∀ Y, qf D t U Y * ∫ h, qf D t Y (gact h V) ∂(νL L G)
      = ∫ h, qf D t U Y * qf D t Y (gact h V) ∂(νL L G) := fun Y => (integral_const_mul _ _).symm
  simp_rw [h1]
  have hcont : Continuous (fun p : (Link L → G) × (Sites L → G) => qf D t U p.1 * qf D t p.1 (gact p.2 V)) := by
    have hq := cont_qf (L := L) D hK ht
    exact (hq.comp (continuous_const.prodMk continuous_fst)).mul
      (hq.comp (continuous_fst.prodMk (continuous_gact_pair.comp (continuous_snd.prodMk continuous_const))))
  rw [integral_integral_swap (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  have := int_ab D hK ht ht U V (1 : Sites L → G) h
  simp only [gact_one, one_mul] at this
  exact this


/-- The cyclic slab integrand `ρ(w) = ∏_{i<n} R(w_i, (w_{i+1}).1) · R(w_n, (w_0).1)`. -/
def rho {A V : Type*} (R : A × V → ℝ) (π : A → V) (n : ℕ) (w : Fin (n + 1) → A) : ℝ :=
  (∏ i : Fin n, R (w i.castSucc, π (w i.succ))) * R (w (Fin.last n), π (w 0))

variable (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ)

/-- `R_A = w_{2t}(U) q_t(U,Y) q_t(Y, h V)` (weight `w_{2t}` is `wf` at `t + t`). -/
noncomputable def slabA {t : ℝ} (ht : 0 < t) : C(SlabIn L G × (Link L → G), ℝ) :=
  slabR D hK ht (wf D lam (t + t)) (fun _ => 1) (cont_wf D hP lam (t + t)) continuous_const

/-- `R_B = w_t(U) w_t(Y) q_t(U,Y) q_t(Y, h V)`. -/
noncomputable def slabB {t : ℝ} (ht : 0 < t) : C(SlabIn L G × (Link L → G), ℝ) :=
  slabR D hK ht (wf D lam t) (wf D lam t) (cont_wf D hP lam t) (cont_wf D hP lam t)

theorem marg_A {t : ℝ} (ht : 0 < t) :
    marg (μL L G) ((μL L G).prod (νL L G)) (slabA D hK hP lam ht) = KK D hK hP lam (add_pos ht ht) := by
  ext ⟨U, V⟩
  rw [slabA, marg_slab, ev_KK]
  have : ∀ Y, wf D lam (t + t) U * qf D t U Y * (1 * xf D t Y V)
      = wf D lam (t + t) U * (qf D t U Y * xf D t Y V) := fun Y => by ring
  simp_rw [this]
  rw [integral_const_mul, int_qf_xf D hK ht]

theorem marg_B {t : ℝ} (ht : 0 < t) :
    marg (μL L G) ((μL L G).prod (νL L G)) (slabB D hK hP lam ht)
      = kK D hK hP lam ht * KK D hK hP lam ht := by
  ext ⟨U, V⟩
  rw [slabB, marg_slab, Ker.ev_mul]
  simp only [ev_kK, ev_KK]

theorem marg_B' (hC : PlaqConj D) {t : ℝ} (ht : 0 < t) :
    marg (μL L G) ((μL L G).prod (νL L G)) (slabB D hK hP lam ht)
      = KK D hK hP lam ht * KK D hK hP lam ht := by
  rw [marg_B, absorption D hK hP hC]

/-- The measure on the slab space. -/
noncomputable abbrev slabMeasure (L : ℕ) [NeZero L] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G] : Measure (SlabIn L G) :=
  (μL L G).prod ((μL L G).prod (νL L G))

/-- **`∫ρ_A = Z_m`**, `m = n + 1`, `t + t = T/m`. -/
theorem int_rhoA (hC : PlaqConj D) (n : ℕ) {T t : ℝ} (hT : 0 < T) (ht : 0 < t)
    (h2t : t + t = T / ((n + 1 : ℕ) : ℝ)) :
    ∫ w : Fin (n + 1) → SlabIn L G, rho (slabA D hK hP lam ht) (fun a => a.1) n w
        ∂(Measure.pi fun _ => slabMeasure L G) = Zm D lam T L (n + 1) := by
  have := chain_marg (μ := μL L G) (ν := (μL L G).prod (νL L G)) (slabA D hK hP lam ht) n ((fun _ => 1), (fun _ => 1))
  unfold rho
  refine this.trans ?_
  rw [marg_A, Zm_succ_eq_tr D hK hP hC lam T hT n]
  have hpos : 0 < T / ((n + 1 : ℕ) : ℝ) := by positivity
  rw [KK_congr (L := L) D hK hP lam (add_pos ht ht) hpos h2t]

/-- **`∫ρ_B = Z_{2m}`**, `m = n + 1`, `2t m = T`. -/
theorem int_rhoB (hC : PlaqConj D) (n : ℕ) {T t : ℝ} (hT : 0 < T) (ht : 0 < t)
    (h2t : t = T / ((2 * n + 1 + 1 : ℕ) : ℝ)) :
    ∫ w : Fin (n + 1) → SlabIn L G, rho (slabB D hK hP lam ht) (fun a => a.1) n w
        ∂(Measure.pi fun _ => slabMeasure L G) = Zm D lam T L (2 * n + 1 + 1) := by
  have := chain_marg (μ := μL L G) (ν := (μL L G).prod (νL L G)) (slabB D hK hP lam ht) n ((fun _ => 1), (fun _ => 1))
  unfold rho
  refine this.trans ?_
  rw [marg_B' D hK hP lam hC, Zm_succ_eq_tr D hK hP hC lam T hT (2 * n + 1)]
  have hpos : 0 < T / ((2 * n + 1 + 1 : ℕ) : ℝ) := by positivity
  have hp : pw (KK (L := L) D hK hP lam ht * KK D hK hP lam ht) n = pw (KK D hK hP lam ht) (2 * n + 1) := by
    have := pw_pw (KK (L := L) D hK hP lam ht) 1 n
    have e : pw (KK (L := L) D hK hP lam ht) 1 = KK D hK hP lam ht * KK D hK hP lam ht := rfl
    rw [e] at this
    rw [this]; congr 1; ring
  rw [hp, KK_congr (L := L) D hK hP lam ht hpos h2t]

end
end UVLean
