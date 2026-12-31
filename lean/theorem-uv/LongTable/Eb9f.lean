/- Job Eb9, part 6: the local term is gauge invariant, and on U(1) invariant under inversion.
No `sorry`. -/
import LongTable.Eb9e

open Finset Filter Topology UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3 MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt UVLean.Stmt2 UVLean.Cluster UVLean.Signed

theorem TE_mp_ae {P : Type} [Fintype P] {I : Type} [Fintype I] {α : I → Type}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f f' : P → (∀ i, α i) → ℝ} (T : (∀ i, α i) → (∀ i, α i))
    (hT : MeasurePreserving T (Measure.pi μ) (Measure.pi μ)) (hm : ∀ q, Measurable (f' q))
    (h : ∀ᵐ x ∂(Measure.pi μ), ∀ q, f' q (T x) = f q x) (p : P) (S : Finset P) (s : ℝ) :
    TE μ f' p S s = TE μ f p S s := by
  classical
  have key : ∀ g : (∀ i, α i) → ℝ, Measurable g →
      ∫ x, g x ∂(Measure.pi μ) = ∫ x, g (T x) ∂(Measure.pi μ) := by
    intro g hg
    conv_lhs => rw [← hT.map_eq]
    exact integral_map hT.measurable.aemeasurable hg.aestronglyMeasurable
  unfold TE ZE
  refine congr (congrArg _ ?_) ?_
  · rw [key (fun x => f' p x * ∏ q ∈ S.erase p, (1 + s * f' q x))
      ((hm p).mul (Finset.measurable_prod _ fun q _ => ((hm q).const_mul s).const_add 1))]
    refine integral_congr_ae (h.mono fun x hx => ?_)
    beta_reduce
    rw [hx p, prod_congr rfl fun q _ => by rw [hx q]]
  · rw [key (fun x => ∏ q ∈ S, (1 + s * f' q x))
      (Finset.measurable_prod _ fun q _ => ((hm q).const_mul s).const_add 1)]
    refine integral_congr_ae (h.mono fun x hx => ?_)
    beta_reduce
    rw [prod_congr rfl fun q _ => by rw [hx q]]

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G} {M N : ℕ} [NeZero M] [NeZero N]

/-- the hypothesis on `ξ` follows from the covariance of `Log` on the steps -/
theorem Sym.xi_of {U : Link N → G} (A : Sym D Lg U (M := M)) (P : Par) (θ : EE N N Lg.𝔤)
    (F : FF N N Lg.𝔤)
    (h : ∀ i < P.j + 1, ∀ l : Link M,
      Lg.Log (A.h l ((xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i (A.lk l))⁻¹
          * xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F (i + 1) (A.lk l)))
        = A.Φ l (Lg.Log ((xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i (A.lk l))⁻¹
          * xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F (i + 1) (A.lk l)))) : A.XiOK P θ F := by
  intro i hi l
  have key : ∀ a b : G, (A.σ l a)⁻¹ * A.σ l b = A.h l (a⁻¹ * b) := by
    intro a b
    have e : A.σ l b = A.σ l a * A.h l (a⁻¹ * b) := by rw [← A.σ_mul, mul_inv_cancel_left]
    rw [e, inv_mul_cancel_left]
  unfold xiF
  rw [A.xx, A.xx, key, h i hi l, map_smul]

/-- `ploc` is unchanged by a symmetry of the torus to itself that preserves the bridge measure -/
theorem ploc_sym {U : Link N → G} (A : Sym D Lg U (M := N)) (hr : ∀ q, A.r q = q) (P : Par)
    (θ : EE N N Lg.𝔤) (F : FF N N Lg.𝔤) (hA : AdMeas Lg) (hK : KernelFacts D) (hf : Continuous D.f)
    (hfc : ∀ g h : G, D.f (h * g * h⁻¹) = D.f g) (hτ : 0 < P.τ) (hξ : A.XiOK P θ F)
    (hT : MeasurePreserving (A.T (j := P.j))
      (Measure.pi fun _ : Link N => br1 D (P.τ / (P.j + 1 : ℕ)) P.τ P.j)
      (Measure.pi fun _ : Link N => br1 D (P.τ / (P.j + 1 : ℕ)) P.τ P.j))
    (hy : ∀ᵐ x ∂(Measure.pi fun _ : Link N => br1 D (P.τ / (P.j + 1 : ℕ)) P.τ P.j), A.YOK x)
    (p : Sites N) (k : ℕ) :
    ploc D Lg P A.V (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) p k = ploc D Lg P U θ F p k := by
  have hδ : 0 < P.τ / ((P.j + 1 : ℕ) : ℝ) := by positivity
  have hτ' : P.τ = ((P.j + 1 : ℕ) : ℝ) * (P.τ / ((P.j + 1 : ℕ) : ℝ)) := by
    field_simp
  have := br1_prob (j := P.j) hK hδ (τ := P.τ) hτ'
  unfold ploc
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine TE_mp_ae _ (A.T (j := P.j)) hT (fun q => ?_) (hy.mono fun x hx q => ?_) p _ t
  · refine m_pfr D Lg P hA hK hf hτ (U := fun _ => A.V) (θ := fun _ => pbE Lg A.lk A.Φ θ)
      (F := fun _ => pbF Lg A.r A.Ψ F) measurable_const (fun _ => measurable_const)
      (fun _ => measurable_const) measurable_id q
  · rw [A.pfr_eq P θ F hfc hξ x hx q, hr]

/-! ## gauge transformations -/

/-- the gauge symmetry -/
noncomputable def gaugeSym (hp : ∀ t (g h : G), D.p t (h * g * h⁻¹) = D.p t g)
    (hfc : ∀ g h : G, D.f (h * g * h⁻¹) = D.f g) (g : Sites N → G) (U : Link N → G) :
    Sym D Lg U (M := N) where
  lk := id
  r := id
  Φ l := Lg.Ad (g (l.1 + eμ l.2))
  Ψ p := Lg.Ad (g p)
  σ l u := g l.1 * u * (g (l.1 + eμ l.2))⁻¹
  h l := (MulAut.conj (g (l.1 + eμ l.2))).toMonoidHom
  σ_mul l a b := by
    show g l.1 * (a * b) * (g (l.1 + eμ l.2))⁻¹ = g l.1 * a * (g (l.1 + eμ l.2))⁻¹
      * (g (l.1 + eμ l.2) * b * (g (l.1 + eμ l.2))⁻¹)
    group
  h_cont l := by
    show Continuous fun x => g (l.1 + eμ l.2) * x * (g (l.1 + eμ l.2))⁻¹
    exact (continuous_const.mul continuous_id).mul continuous_const
  h_expo l v := (Lg.expo_Ad _ _).symm
  h_p l t x := hp t x _
  h_f y p := by
    have e : (fun l : Link N => g l.1 * y l * (g (l.1 + eμ l.2))⁻¹) = gactS g y := rfl
    show D.f (holS (fun l => g l.1 * y l * (g (l.1 + eμ l.2))⁻¹) p) = D.f (holS y p)
    have h : holS (gactS g y) p = g p * holS y p * (g p)⁻¹ := by
      have a : p + e1 + e0 = p + e0 + e1 := by abel
      simp only [holS, gactS, eμ, Fin.isValue, ↓reduceIte, one_ne_zero, a]
      group
    rw [e, h, hfc]
  h_prod _ _ := rfl
  curl v := curl_cov Lg g U v
  adj w := adj_cov Lg g U w

/-- **the local term is gauge invariant** -/
theorem pterm_gauge (hp : ∀ t (g h : G), D.p t (h * g * h⁻¹) = D.p t g)
    (hfc : ∀ g h : G, D.f (h * g * h⁻¹) = D.f g) (hG : GrpOK Lg) (hA : AdMeas Lg)
    (hK : KernelFacts D) (hf : Continuous D.f) (P : Par) (hτ : 0 < P.τ) (g : Sites N → G)
    (U : Link N → G) (θ : EE N N Lg.𝔤) (F : FF N N Lg.𝔤) (k : ℕ) (q : Sites N) :
    pterm D Lg P (gactS g U) (gaugeY Lg g θ) (gaugeF Lg g F) k q = pterm D Lg P U θ F k q := by
  let A := gaugeSym (Lg := Lg) hp hfc g U
  have hξ : A.XiOK P θ F := A.xi_of P θ F fun i _ l => hG.logc _ _
  have hδ : 0 < P.τ / ((P.j + 1 : ℕ) : ℝ) := by positivity
  have hτ' : P.τ = ((P.j + 1 : ℕ) : ℝ) * (P.τ / ((P.j + 1 : ℕ) : ℝ)) := by
    field_simp
  have := br1_prob (j := P.j) hK hδ (τ := P.τ) hτ'
  have hy : ∀ x : Link N → (Fin P.j → G), A.YOK x := fun x i l => hG.logc _ _
  have hT : MeasurePreserving (A.T (j := P.j))
      (Measure.pi fun _ : Link N => br1 D (P.τ / (P.j + 1 : ℕ)) P.τ P.j)
      (Measure.pi fun _ : Link N => br1 D (P.τ / (P.j + 1 : ℕ)) P.τ P.j) :=
    measurePreserving_pi _ _ fun l : Link N => mp_br1 hK hδ P.j (g (l.1 + eμ l.2))
  have h1 : ploc D Lg P (gactS g U) (gaugeY Lg g θ) (gaugeF Lg g F) q k = ploc D Lg P U θ F q k :=
    ploc_sym A (fun _ => rfl) P θ F hA hK hf hfc hτ hξ hT (Eventually.of_forall hy) q k
  have h2 : ∀ l, prE Lg P (gactS g U) (gaugeY Lg g θ) (gaugeF Lg g F) l = prE Lg P U θ F l :=
    fun l => A.prE_eq P θ F hξ l
  have h3 : prP D Lg P (gactS g U) (gaugeY Lg g θ) (gaugeF Lg g F) q = prP D Lg P U θ F q :=
    A.prP_eq P θ F q
  unfold pterm
  rw [h1, h3, sum_congr rfl fun μ _ => h2 (q, μ), eps_gauge]

end

/-! ## inversion on U(1) -/

theorem u1_log_inv (g : Circle) (hg : g ≠ -1) : lieU1.Log g⁻¹ = -lieU1.Log g := by
  have hne : Complex.arg (g : ℂ) ≠ Real.pi := by
    intro h
    apply hg
    have e := Circle.exp_arg g
    rw [h] at e
    rw [← e]
    ext
    rw [Circle.coe_exp]
    simp [Complex.exp_pi_mul_I]
  show Complex.arg ((g⁻¹ : Circle) : ℂ) = -Complex.arg (g : ℂ)
  rw [Circle.coe_inv, Complex.arg_inv, ite_eq_right hne]

/-- points are null for the Haar probability on the circle -/
theorem haarC_singleton (a : Circle) : haarP Circle {a} = 0 := by
  have inj : Function.Injective fun k : ℕ => Circle.exp (1 / ((k : ℝ) + 1)) := by
    intro k k' h
    have pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have le1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have mem : ∀ n : ℕ, Complex.arg (Circle.exp (1 / ((n : ℝ) + 1)) : ℂ) = 1 / ((n : ℝ) + 1) :=
      fun n => Circle.arg_exp (by linarith [pos n, Real.pi_pos])
        (le_trans (le1 n) (by linarith [Real.pi_gt_three]))
    have e := congrArg (fun z : Circle => Complex.arg (z : ℂ)) h
    simp only [mem] at e
    rw [one_div, one_div, inv_inj] at e
    exact_mod_cast add_right_cancel e
  have : Infinite Circle := Infinite.of_injective _ inj
  have all : ∀ b : Circle, haarP Circle {b} = haarP Circle {a} := by
    intro b
    have h := measure_preimage_mul (haarP Circle) (a * b⁻¹) {a}
    have e : (fun x => a * b⁻¹ * x) ⁻¹' {a} = {b} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hx
        have := congrArg (fun y => (a * b⁻¹)⁻¹ * y) hx
        simpa [mul_comm, mul_left_comm] using this
      · rintro rfl
        simp
    rwa [e] at h
  by_contra h0
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt h0 (ENNReal.one_ne_top)
  obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq Circle n
  have s := sum_measure_singleton (μ := haarP Circle) (s := t)
  rw [sum_congr rfl fun b _ => all b, sum_const, ht, nsmul_eq_mul] at s
  have le : haarP Circle (t : Set Circle) ≤ 1 := prob_le_one
  rw [← s] at le
  exact absurd (lt_of_lt_of_le hn le) (lt_irrefl _)

variable {D : Gauge Circle} {N : ℕ} [NeZero N]

/-- the inversion symmetry -/
noncomputable def invSym (hK : KernelFacts D) (hfi : ∀ g : Circle, D.f g⁻¹ = D.f g)
    (U : Link N → Circle) : Sym D lieU1 U (M := N) where
  lk := id
  r := id
  Φ _ := LinearIsometryEquiv.neg ℝ
  Ψ _ := LinearIsometryEquiv.neg ℝ
  σ _ u := u⁻¹
  h _ := invMonoidHom
  σ_mul _ a b := mul_inv a b
  h_cont _ := continuous_inv
  h_expo _ v := by
    show (lieU1.expo v)⁻¹ = lieU1.expo (-v)
    exact (chart_U1.expo_neg v).symm
  h_p _ t g := hK.symm t g
  h_f y p := by
    have e : holS (fun l => (y l)⁻¹) p = (holS y p)⁻¹ := by
      simp only [holS, mul_inv]
    show D.f (holS (fun l => (y l)⁻¹) p) = D.f (holS y p)
    rw [e, hfi]
  h_prod _ _ := rfl
  curl v := by
    have c : curlU lieU1 (fun l => (U l)⁻¹) = curlU lieU1 U := rfl
    have e : ∀ w : EE N N lieU1.𝔤,
        pbE lieU1 (M := N) id (fun _ => LinearIsometryEquiv.neg ℝ) w = -w := fun w => rfl
    have e' : ∀ w : FF N N lieU1.𝔤,
        pbF lieU1 (M := N) id (fun _ => LinearIsometryEquiv.neg ℝ) w = -w := fun w => rfl
    change curlU lieU1 (fun l => (U l)⁻¹) _ = _
    rw [c]
    show curlU lieU1 U (-v) = -(curlU lieU1 U v)
    rw [map_neg]
  adj w := by
    have c : curlU lieU1 (fun l => (U l)⁻¹) = curlU lieU1 U := rfl
    change Ls (curlU lieU1 (fun l => (U l)⁻¹)) _ = _
    rw [c]
    show Ls (curlU lieU1 U) (-w) = -(Ls (curlU lieU1 U) w)
    rw [map_neg]

theorem br1_coord (hK : KernelFacts D) {δ τ : ℝ} (hδ : 0 < δ) (j : ℕ) (hτ : τ = (j + 1 : ℕ) * δ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Link N => br1 D δ τ j), ∀ l i, x l i ≠ -1 := by
  have := br1_prob (j := j) hK hδ (τ := τ) hτ
  rw [ae_all_iff]
  intro l
  rw [ae_all_iff]
  intro i
  have h1 : ∀ᵐ v ∂(br1 D δ τ j), v i ≠ -1 := by
    have h0 : ∀ᵐ v ∂(Measure.pi fun _ : Fin j => haarP Circle), v i ≠ -1 := by
      have mp := measurePreserving_eval (fun _ : Fin j => haarP Circle) i
      have : ∀ᵐ g ∂(haarP Circle), g ≠ -1 := by
        rw [ae_iff]
        simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
        exact haarC_singleton _
      exact mp.quasiMeasurePreserving.ae this
    exact (withDensity_absolutelyContinuous _ _).ae_le h0
  exact (measurePreserving_eval (fun _ : Link N => br1 D δ τ j) l).quasiMeasurePreserving.ae h1

theorem mp_br1_inv (hK : KernelFacts D) {δ τ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    MeasurePreserving (fun v : Fin j → Circle => fun i => (v i)⁻¹) (br1 D δ τ j) (br1 D δ τ j) := by
  have hπ : MeasurePreserving (fun v : Fin j → Circle => fun i => (v i)⁻¹)
      (Measure.pi fun _ : Fin j => haarP Circle) (Measure.pi fun _ : Fin j => haarP Circle) :=
    measurePreserving_pi _ _ fun _ => Measure.measurePreserving_inv (haarP Circle)
  have hu : ∀ (v : Fin j → Circle) (i : ℕ), uext (fun k => (v k)⁻¹) i = (uext v i)⁻¹ := by
    intro v i
    cases i with
    | zero => simp [uext]
    | succ n =>
      simp only [uext]
      split
      · rfl
      · simp
  have hl : ∀ v : Fin j → Circle, lw D δ τ (fun i => (v i)⁻¹) = lw D δ τ v := by
    intro v
    unfold lw pE
    refine congrArg (· / _) (prod_congr rfl fun i _ => ?_)
    have e : (uext (fun k => (v k)⁻¹) i)⁻¹ * uext (fun k => (v k)⁻¹) (i + 1)
        = ((uext v i)⁻¹ * uext v (i + 1))⁻¹ := by
      rw [hu, hu, mul_inv]
    rw [e, hK.symm]
  refine ⟨hπ.measurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  unfold br1
  rw [Measure.map_apply hπ.measurable hs, withDensity_apply _ (hπ.measurable hs),
    withDensity_apply _ hs]
  have := hπ.setLIntegral_comp_preimage hs (meas_lw (τ := τ) hK hδ j)
  rw [← this]
  exact setLIntegral_congr_fun (hπ.measurable hs) fun v _ => (hl v).symm

/-- **the local term on U(1) is invariant under `(U, θ, F) ↦ (U⁻¹, −θ, −F)`** for small fields -/
theorem pterm_inv (hK : KernelFacts D) (hf : Continuous D.f) (hfi : ∀ g : Circle, D.f g⁻¹ = D.f g)
    (hfc : ∀ g h : Circle, D.f (h * g * h⁻¹) = D.f g) (hA : AdMeas lieU1) (P : Par) (hτ : 0 < P.τ)
    (hκ0 : 0 ≤ P.κ lieU1) (hκ1 : P.κ lieU1 ≤ 1 / 16) {Mb : ℝ} (hM : 0 ≤ Mb) (hM1 : Mb ≤ 1 / 300)
    (U : Link N → Circle) (θ : EE N N lieU1.𝔤) (F : FF N N lieU1.𝔤) (hθ : ∀ l, ‖θ l‖ ≤ Mb)
    (hF : ∀ p, ‖F p‖ ≤ Mb) (k : ℕ) (q : Sites N) :
    pterm D lieU1 P (fun l => (U l)⁻¹) (-θ) (-F) k q = pterm D lieU1 P U θ F k q := by
  let A := invSym (D := D) hK hfi U
  have hξ : A.XiOK P θ F := by
    refine A.xi_of P θ F fun i hi l => ?_
    have hS : 0 < P.j + 1 := Nat.succ_pos _
    have hsm : Small lieU1 θ F l (P.m + 1) Mb := fun l' _ => ⟨hθ l', fun p _ => hF p⟩
    have ex := expo_xi lieU1 U (P.j + 1) (P.κ lieU1) θ F chart_U1 hS hκ0 hκ1 hM hM1 hsm i (by omega)
    have xl : ‖xiF lieU1 U (P.j + 1) (P.m + 1) (P.κ lieU1) θ F i l‖ ≤ 3 * Mb := by
      have so := shift_one lieU1 U (P.j + 1) (P.κ lieU1) θ F chart_U1 hS hκ0 hκ1 hM hM1 hsm i (by omega)
      have sz := S_zeta_le lieU1 U (P.j + 1) (P.κ lieU1) θ F hS hκ0 hκ1 hM hsm i (by omega)
      rw [S_zeta lieU1 U (P.j + 1) (P.κ lieU1) θ F hS] at sz
      have z : (4 : ℝ) * 0 * Mb ^ 2 = 0 := by ring
      rw [z, sub_sub, norm_le_zero_iff, sub_eq_zero] at so
      rw [so]
      linarith
    have small : (xF lieU1 U (P.j + 1) (P.m + 1) (P.κ lieU1) θ F i l)⁻¹
        * xF lieU1 U (P.j + 1) (P.m + 1) (P.κ lieU1) θ F (i + 1) l ≠ -1 := by
      intro h
      rw [← ex] at h
      have d := chart_U1.dist_expo ((1 / ((P.j + 1 : ℕ) : ℝ)) •
        xiF lieU1 U (P.j + 1) (P.m + 1) (P.κ lieU1) θ F i l)
      rw [h] at d
      have two : lieU1.dist1 (-1) = 2 := by
        show ‖((-1 : Circle) : ℂ) - 1‖ = 2
        have e : ((-1 : Circle) : ℂ) = -1 := by simp
        rw [e, show (-1 : ℂ) - 1 = -2 by ring]
        simp
      have nb : ‖(1 / ((P.j + 1 : ℕ) : ℝ)) • xiF lieU1 U (P.j + 1) (P.m + 1) (P.κ lieU1) θ F i l‖
          ≤ 3 * Mb := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have s1 : (1 : ℝ) / ((P.j + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast hS
        calc _ ≤ 1 * (3 * Mb) := mul_le_mul s1 xl (norm_nonneg _) zero_le_one
          _ = 3 * Mb := one_mul _
      linarith
    exact u1_log_inv _ small
  have hδ : 0 < P.τ / ((P.j + 1 : ℕ) : ℝ) := by positivity
  have hτ' : P.τ = ((P.j + 1 : ℕ) : ℝ) * (P.τ / ((P.j + 1 : ℕ) : ℝ)) := by
    field_simp
  have := br1_prob (j := P.j) hK hδ (τ := P.τ) hτ'
  have hy : ∀ᵐ x ∂(Measure.pi fun _ : Link N => br1 D (P.τ / (P.j + 1 : ℕ)) P.τ P.j), A.YOK x := by
    refine (br1_coord (N := N) hK hδ P.j hτ').mono fun x hx i l => ?_
    refine u1_log_inv _ ?_
    have one : (1 : Circle) ≠ -1 := by
      intro h
      have := congrArg (fun z : Circle => (z : ℂ).re) h
      norm_num at this
    cases i with
    | zero => exact one
    | succ n =>
      simp only [uext]
      split
      · exact hx _ _
      · exact one
  have hT : MeasurePreserving (A.T (j := P.j))
      (Measure.pi fun _ : Link N => br1 D (P.τ / (P.j + 1 : ℕ)) P.τ P.j)
      (Measure.pi fun _ : Link N => br1 D (P.τ / (P.j + 1 : ℕ)) P.τ P.j) :=
    measurePreserving_pi _ _ fun _ => mp_br1_inv hK hδ P.j
  have h1 : ploc D lieU1 P (fun l => (U l)⁻¹) (-θ) (-F) q k = ploc D lieU1 P U θ F q k :=
    ploc_sym A (fun _ => rfl) P θ F hA hK hf hfc hτ hξ hT hy q k
  have h2 : ∀ l, prE lieU1 P (fun l => (U l)⁻¹) (-θ) (-F) l = prE lieU1 P U θ F l :=
    fun l => A.prE_eq P θ F hξ l
  have h3 : prP D lieU1 P (fun l => (U l)⁻¹) (-θ) (-F) q = prP D lieU1 P U θ F q :=
    A.prP_eq P θ F q
  have h4 : eps lieU1 (fun l => (U l)⁻¹) (P.j + 1) (P.m + 1) (P.κ lieU1) (-θ) (-F) q
      = eps lieU1 U (P.j + 1) (P.m + 1) (P.κ lieU1) θ F q := by
    have w : ∀ i l, wU lieU1 (fun l => (U l)⁻¹) (P.j + 1) (P.m + 1) (P.κ lieU1) (-θ) (-F) i l
        = -(wU lieU1 U (P.j + 1) (P.m + 1) (P.κ lieU1) θ F i l) := fun i l => by
      have := congrArg (fun v : EE N N lieU1.𝔤 => v l)
        (A.w θ F (P.j + 1) (P.m + 1) (P.κ lieU1) i)
      exact this
    have vt : ∀ i l, vT lieU1 (fun l => (U l)⁻¹) (P.j + 1) (P.m + 1) (P.κ lieU1) (-θ) (-F) i l
        = -(vT lieU1 U (P.j + 1) (P.m + 1) (P.κ lieU1) θ F i l) := fun i l => by
      unfold vT
      rw [w, w]
      show -(θ l) + _ = -(θ l + _)
      rw [neg_add, ← smul_neg, neg_sub_neg, neg_sub]
    have pt' : ∀ i p, pT lieU1 (fun l => (U l)⁻¹) (P.j + 1) (P.m + 1) (P.κ lieU1) (-θ) (-F) i p
        = -(pT lieU1 U (P.j + 1) (P.m + 1) (P.κ lieU1) θ F i p) := fun i p => by
      have c : curlU lieU1 (fun l => (U l)⁻¹) = curlU lieU1 U := rfl
      have e : ((i : ℝ) / (P.j + 1 : ℕ)) • (-θ)
            + wU lieU1 (fun l => (U l)⁻¹) (P.j + 1) (P.m + 1) (P.κ lieU1) (-θ) (-F) i
          = -(((i : ℝ) / (P.j + 1 : ℕ)) • θ
            + wU lieU1 U (P.j + 1) (P.m + 1) (P.κ lieU1) θ F i) := by
        rw [neg_add, smul_neg]
        refine congrArg _ ?_
        ext l
        exact w i l
      unfold pT
      rw [c, e, map_neg]
      exact (neg_add (F p) (curlU lieU1 U (((i : ℝ) / (P.j + 1 : ℕ)) • θ
        + wU lieU1 U (P.j + 1) (P.m + 1) (P.κ lieU1) θ F i) p)).symm
    have qq : ∀ p, qd lieU1 (fun l => (U l)⁻¹) (P.j + 1) (P.m + 1) (P.κ lieU1) (-θ) (-F) p
        = qd lieU1 U (P.j + 1) (P.m + 1) (P.κ lieU1) θ F p := fun p => by
      unfold qd
      simp only [vt, pt', norm_neg]
    have bb : ∀ I J x d, br lieU1 (fun l => (U l)⁻¹) (-θ) (-F) I J x d
        = br lieU1 U θ F I J x d := fun I J x d => by
      have f : ∀ x I, fI lieU1 (fun l => (U l)⁻¹) (-θ) (-F) x I = -(fI lieU1 U θ F x I) := by
        intro x I
        fin_cases I <;> rfl
      have ad : ∀ (g : Circle) (v : lieU1.𝔤), lieU1.Ad g v = v := fun _ _ => rfl
      unfold br
      simp only [ad, f, inner_neg_neg]
    unfold eps kp
    rw [qq]
    simp only [bb]
  unfold pterm
  rw [h1, h3, sum_congr rfl fun μ _ => h2 (q, μ), h4]

end UVLean.Eb
