/- Job Eb7, part 2: the two-dimensional axial gauge, gauge invariance of `T[f^U]`, and the comparison
with the flat field. No `sorry`. -/
import LongTable.Eb7a

open Finset UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 MeasureTheory UVLean.Cluster UVLean.Signed
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G}

/-- the group facts used in 7b -/
structure GrpOK (Lg : LieData G) : Prop where
  mul : ∀ a b, Lg.dist1 (a * b) ≤ Lg.dist1 a + Lg.dist1 b
  ad : ∀ g v, ‖Lg.Ad g v - v‖ ≤ 2 * Lg.dist1 g * ‖v‖
  logc : ∀ g h, Lg.Log (h * g * h⁻¹) = Lg.Ad h (Lg.Log g)
  exp : ∀ y, Lg.dist1 (Lg.expo y) ≤ ‖y‖

/-! ## the axial gauge on a box -/

section
variable {L : ℕ} [NeZero L] (U : Link L → G) (p : Sites L) (k : ℕ)

/-- the vertex `(m,n)` of the box -/
def vx (m n : ℕ) : Sites L := (p.1 - (k : ZMod L) + m, p.2 - (k : ZMod L) + n)

def Ax : ℕ → G
  | 0 => 1
  | m + 1 => Ax m * U (vx p k m 0, 0)

def Ay (m : ℕ) : ℕ → G
  | 0 => 1
  | n + 1 => Ay m n * U (vx p k m n, 1)

def Pg (m n : ℕ) : G := Ax U p k m * Ay U p k m n

/-- the gauge transformation -/
def axg : Sites L → G := fun x =>
  Pg U p k (x.1 - p.1 + (k : ZMod L)).val (x.2 - p.2 + (k : ZMod L)).val

theorem axg_vx (m n : ℕ) (hm : m < L) (hn : n < L) : axg U p k (vx p k m n) = Pg U p k m n := by
  unfold axg vx
  have e1 : p.1 - (k : ZMod L) + (m : ZMod L) - p.1 + (k : ZMod L) = (m : ZMod L) := by ring
  have e2 : p.2 - (k : ZMod L) + (n : ZMod L) - p.2 + (k : ZMod L) = (n : ZMod L) := by ring
  simp only [e1, e2, ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hn]

theorem vx_e0 (m n : ℕ) : vx p k m n + e0 = vx p k (m + 1) n := by
  unfold vx e0; ext <;> simp [add_assoc]

theorem vx_e1 (m n : ℕ) : vx p k m n + e1 = vx p k m (n + 1) := by
  unfold vx e1; ext <;> simp [add_assoc]

theorem eμ0 : (eμ 0 : Sites L) = e0 := by simp [eμ]
theorem eμ1 : (eμ 1 : Sites L) = e1 := by simp [eμ]

theorem gauged_y (m n : ℕ) (hm : m < L) (hn : n + 1 < L) :
    gactS (axg U p k) U (vx p k m n, 1) = 1 := by
  unfold gactS
  simp only [eμ1, vx_e1]
  rw [axg_vx U p k m n hm (by omega), axg_vx U p k m (n + 1) hm hn]
  unfold Pg
  rw [show Ay U p k m (n + 1) = Ay U p k m n * U (vx p k m n, 1) from rfl]
  group

theorem gauged_x0 (m : ℕ) (hm : m + 1 < L) : gactS (axg U p k) U (vx p k m 0, 0) = 1 := by
  have h0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  unfold gactS
  simp only [eμ0, vx_e0]
  rw [axg_vx U p k m 0 (by omega) h0, axg_vx U p k (m + 1) 0 hm h0]
  unfold Pg
  rw [show Ax U p k (m + 1) = Ax U p k m * U (vx p k m 0, 0) from rfl]
  simp only [Ay]
  group

theorem gauged_xs (m n : ℕ) (hm : m + 1 < L) (hn : n + 1 < L) :
    gactS (axg U p k) U (vx p k m (n + 1), 0)
      = (Pg U p k m n * (holS U (vx p k m n))⁻¹ * (Pg U p k m n)⁻¹)
          * gactS (axg U p k) U (vx p k m n, 0) := by
  unfold gactS holS
  simp only [eμ0, vx_e0, vx_e1]
  rw [axg_vx U p k m (n + 1) (by omega) hn, axg_vx U p k (m + 1) (n + 1) hm hn,
    axg_vx U p k m n (by omega) (by omega), axg_vx U p k (m + 1) n hm (by omega)]
  unfold Pg
  rw [show Ay U p k m (n + 1) = Ay U p k m n * U (vx p k m n, 1) from rfl,
    show Ay U p k (m + 1) (n + 1) = Ay U p k (m + 1) n * U (vx p k (m + 1) n, 1) from rfl]
  group

theorem box_vx (m n : ℕ) (hm : m ≤ 2 * k) (hn : n ≤ 2 * k) : vx p k m n ∈ boxP p k := by
  refine (mem_boxP p _ k).2 ⟨m, n, hm, hn, ?_⟩
  unfold vx
  ext <;> simp <;> ring

/-- **the axial gauge**: all links of the box are within `(2k+1)h` of `1` -/
theorem box_axial (H : GrpOK Lg) (hL : 2 * k + 1 < L) {h : ℝ} (h0 : 0 ≤ h)
    (hh : ∀ q ∈ boxP p k, Lg.dist1 (holS U q) ≤ h) :
    ∀ q ∈ boxP p k, ∀ l ∈ linksOf (a := L) (b := L) q,
      Lg.dist1 (gactS (axg U p k) U l) ≤ (2 * k + 1) * h := by
  have hx : ∀ m ≤ 2 * k, ∀ n ≤ 2 * k + 1,
      Lg.dist1 (gactS (axg U p k) U (vx p k m n, 0)) ≤ n * h := by
    intro m hm n
    induction n with
    | zero =>
      intro _
      rw [gauged_x0 U p k m (by omega), Lg.dist1_one]; simp
    | succ n ih =>
      intro hn
      rw [gauged_xs U p k m n (by omega) (by omega)]
      refine (H.mul _ _).trans ?_
      rw [Lg.dist1_conj, Lg.dist1_inv]
      have := ih (by omega)
      have := hh _ (box_vx p k m n hm (by omega))
      push_cast
      linarith
  have hB : (0 : ℝ) ≤ (2 * k + 1) * h := by positivity
  have hx' : ∀ m ≤ 2 * k, ∀ n ≤ 2 * k + 1,
      Lg.dist1 (gactS (axg U p k) U (vx p k m n, 0)) ≤ (2 * k + 1) * h := by
    intro m hm n hn
    refine (hx m hm n hn).trans (mul_le_mul_of_nonneg_right ?_ h0)
    exact_mod_cast hn
  have hy : ∀ m ≤ 2 * k + 1, ∀ n ≤ 2 * k,
      Lg.dist1 (gactS (axg U p k) U (vx p k m n, 1)) ≤ (2 * k + 1) * h := by
    intro m hm n hn
    rw [gauged_y U p k m n (by omega) (by omega), Lg.dist1_one]; exact hB
  intro q hq l hl
  obtain ⟨m, n, hm, hn, e⟩ := (mem_boxP p q k).1 hq
  have eq : q = vx p k m n := by
    rw [e]; unfold vx; ext <;> simp <;> ring
  simp only [linksOf, mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · rw [eq]; exact hx' m hm n (by omega)
  · rw [eq, vx_e0]; exact hy (m + 1) (by omega) n hn
  · rw [eq, vx_e1]; exact hx' m hm (n + 1) (by omega)
  · rw [eq]; exact hy m (by omega) n hn

end

/-! ## the families -/

section
variable {L : ℕ} [NeZero L] (s : Step G L)

/-- `f_p` as a function of the bridges, link by link -/
noncomputable def Fr (D : Gauge G) (Lg : LieData G) : Sites L → (Link L → (Fin s.j → G)) → ℝ :=
  fun q x => s.fp D Lg (swapU x) q

/-- `f^U_p` in the same variables -/
noncomputable def Fu (Lg : LieData G) : Sites L → (Link L → (Fin s.j → G)) → ℝ :=
  fun q x => s.fU Lg (swapU x) q

theorem meas_Fu (q : Sites L) : Measurable (Fu s Lg q) := by
  unfold Fu Step.fU
  exact (Real.measurable_exp.comp ((meas_V (Lg := Lg) s q).neg.comp meas_swapU)).sub_const _

theorem meas_Fr (hK : KernelFacts D) (hfc : Continuous D.f) (hτ : 0 < s.τ) (q : Sites L) :
    Measurable (Fr s D Lg q) := by
  unfold Fr Step.fp
  refine (Measurable.mul ((meas_B s hfc q).comp meas_swapU) ?_).sub_const _
  exact Finset.measurable_prod _ fun e _ =>
    ((meas_A s hK hτ e).comp meas_swapU).sqrt

theorem dep_Fr (h50 : S50b D Lg) (q : Sites L) :
    DependsOn (Fr s D Lg q) (linksOf (a := L) (b := L) q) := by
  intro x y h
  exact (h50 L s (swapU x) (swapU y) q fun i e he => by
    show x e i = y e i
    rw [h e he]).1

theorem dep_Fu (h50 : S50b D Lg) (q : Sites L) :
    DependsOn (Fu s Lg q) (linksOf (a := L) (b := L) q) := by
  intro x y h
  exact (h50 L s (swapU x) (swapU y) q fun i e he => by
    show x e i = y e i
    rw [h e he]).2

/-- restriction of a family to a set of plaquettes -/
def restr {P X : Type*} [DecidableEq P] (B : Finset P) (f : P → X → ℝ) : P → X → ℝ :=
  fun q x => if q ∈ B then f q x else 0

open Classical in
theorem fam_restr {f : Sites L → (Link L → (Fin s.j → G)) → ℝ} {u : ℝ} (μ : Link L → Measure (Fin s.j → G))
    [∀ i, IsProbabilityMeasure (μ i)] (B : Finset (Sites L)) (hu : 0 ≤ u)
    (hm : ∀ q, Measurable (f q)) (hd : ∀ q, DependsOn (f q) (linksOf (a := L) (b := L) q))
    (hi : ∀ q ∈ B, Integrable (fun x => f q x ^ 2) (Measure.pi μ))
    (hn : ∀ q ∈ B, ∫ x, f q x ^ 2 ∂(Measure.pi μ) ≤ u ^ 2) :
    LinkFam μ (linksOf (a := L) (b := L)) (restr B f) u := by
  refine ⟨hu, fun q => ?_, fun q x y h => ?_, fun q => ?_, fun q => ?_⟩
  · unfold restr; split_ifs
    · exact hm q
    · exact measurable_const
  · unfold restr; split_ifs
    · exact hd q h
    · rfl
  · unfold restr; split_ifs with h
    · exact hi q h
    · simp
  · unfold restr; split_ifs with h
    · exact hn q h
    · simp [sq_nonneg]

/-- a second moment of the bridges, carried to the product over links -/
theorem sq_PB (hK : KernelFacts D) (hτ : 0 < s.τ) {g : (Link L → (Fin s.j → G)) → ℝ}
    (hg : Measurable g) {b : ℝ} (h : s.Mom D (fun u => g (fun e i => u i e) ^ 2) b) :
    Integrable (fun x => g x ^ 2) (PB D s.δ s.τ s.j L) ∧ ∫ x, g x ^ 2 ∂(PB D s.δ s.τ s.j L) ≤ b := by
  have hδ : 0 < s.δ := by unfold Step.δ; positivity
  have hτS : s.τ = (s.j + 1 : ℕ) * s.δ := by unfold Step.δ; field_simp
  refine ⟨integrable_PB hK hδ hτS _ (hg.pow_const 2) h.1, ?_⟩
  rw [integral_PB (L := L) hK hδ hτS (fun x => g x ^ 2) (hg.pow_const 2)]
  exact h.2

end

/-! ## gauge invariance of the insertion for `f^U` -/

section
variable {L : ℕ} [NeZero L]

/-- conjugation of the bridge of each link by the gauge at its end point -/
def cj (h : Sites L → G) {j : ℕ} (x : Link L → (Fin j → G)) : Link L → (Fin j → G) :=
  fun e i => h (e.1 + eμ e.2) * x e i * (h (e.1 + eμ e.2))⁻¹

theorem uext_cj (h : Sites L → G) {j : ℕ} (x : Link L → (Fin j → G)) (i : ℕ) (e : Link L) :
    uext (swapU (cj h x)) i e
      = h (e.1 + eμ e.2) * uext (swapU x) i e * (h (e.1 + eμ e.2))⁻¹ := by
  cases i with
  | zero =>
    show (1 : G) = _ * (1 : G) * _
    simp
  | succ n =>
    simp only [uext]
    split
    · rfl
    · show (1 : G) = _ * (1 : G) * _
      simp

theorem yF_cj (H : GrpOK Lg) (h : Sites L → G) {j : ℕ} (x : Link L → (Fin j → G)) (i : ℕ) :
    yF Lg (swapU (cj h x)) i = gaugeY Lg h (yF Lg (swapU x) i) := by
  ext e
  show Lg.Log (uext (swapU (cj h x)) i e) = Lg.Ad (h (e.1 + eμ e.2)) (Lg.Log (uext (swapU x) i e))
  rw [uext_cj, H.logc]

/-- `f^U` is gauge covariant -/
theorem Fu_cov (H : GrpOK Lg) (s : Step G L) (h : Sites L → G) (q : Sites L)
    (x : Link L → (Fin s.j → G)) :
    Fu { s with U := gactS h s.U } Lg q (cj h x) = Fu s Lg q x := by
  have e : ∀ i, ‖curlU Lg (gactS h s.U) (yF Lg (swapU (cj h x)) i) q‖
      = ‖curlU Lg s.U (yF Lg (swapU x) i) q‖ := by
    intro i
    rw [yF_cj H, curlU_covariant, LinearIsometryEquiv.norm_map]
  unfold Fu Step.fU Step.V
  have e' : (Sp (s.j + 1) fun i => ‖curlU Lg (gactS h s.U) (yF Lg (swapU (cj h x)) i) q‖ ^ 2)
      = Sp (s.j + 1) fun i => ‖curlU Lg s.U (yF Lg (swapU x) i) q‖ ^ 2 := by
    exact congrArg _ (funext fun i => by rw [e i])
  show Real.exp (-(_ * (_ * Sp (s.j + 1) fun i => ‖curlU Lg (gactS h s.U) (yF Lg (swapU (cj h x)) i) q‖ ^ 2))) - 1
    = Real.exp (-(_ * (_ * Sp (s.j + 1) fun i => ‖curlU Lg s.U (yF Lg (swapU x) i) q‖ ^ 2))) - 1
  rw [e']
  rfl

theorem mp_conj (g : G) : MeasurePreserving (fun x : G => g * x * g⁻¹) (haarP G) (haarP G) :=
  (measurePreserving_mul_right (haarP G) g⁻¹).comp (measurePreserving_mul_left (haarP G) g)

/-- the law of one bridge is invariant under conjugation -/
theorem mp_br1 (hK : KernelFacts D) {δ τ : ℝ} (hδ : 0 < δ) (j : ℕ) (g : G) :
    MeasurePreserving (fun v : Fin j → G => fun i => g * v i * g⁻¹) (br1 D δ τ j) (br1 D δ τ j) := by
  have hπ : MeasurePreserving (fun v : Fin j → G => fun i => g * v i * g⁻¹)
      (Measure.pi fun _ : Fin j => haarP G) (Measure.pi fun _ : Fin j => haarP G) :=
    measurePreserving_pi _ _ fun _ => mp_conj g
  have hu : ∀ (v : Fin j → G) (i : ℕ), uext (fun k => g * v k * g⁻¹) i = g * uext v i * g⁻¹ := by
    intro v i
    cases i with
    | zero => simp [uext]
    | succ n =>
      simp only [uext]
      split
      · rfl
      · simp
  have hl : ∀ v : Fin j → G, lw D δ τ (fun i => g * v i * g⁻¹) = lw D δ τ v := by
    intro v
    unfold lw
    congr 1
    refine prod_congr rfl fun i _ => ?_
    unfold pE
    rw [hu, hu, show (g * uext v i * g⁻¹)⁻¹ * (g * uext v (i + 1) * g⁻¹)
        = g * ((uext v i)⁻¹ * uext v (i + 1)) * g⁻¹ by group, hK.conj]
  refine ⟨hπ.measurable, ?_⟩
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hπ.measurable hA, br1, withDensity_apply _ (hπ.measurable hA),
    withDensity_apply _ hA, ← lintegral_indicator (hπ.measurable hA), ← lintegral_indicator hA]
  have := hπ.lintegral_comp (f := A.indicator (lw D δ τ)) ((meas_lw hK hδ j).indicator hA)
  rw [← this]
  refine lintegral_congr fun v => ?_
  by_cases h : (fun i => g * v i * g⁻¹) ∈ A
  · rw [Set.indicator_of_mem (by exact h), Set.indicator_of_mem h, hl]
  · rw [Set.indicator_of_notMem (by exact h), Set.indicator_of_notMem h]

theorem mp_cj (hK : KernelFacts D) {δ τ : ℝ} (hδ : 0 < δ) {j : ℕ} (hτ : τ = (j + 1 : ℕ) * δ)
    (h : Sites L → G) : MeasurePreserving (cj (j := j) h) (PB D δ τ j L) (PB D δ τ j L) := by
  have := br1_prob hK hδ j hτ
  exact measurePreserving_pi (fun _ : Link L => br1 D δ τ j) (fun _ => br1 D δ τ j)
    fun e => mp_br1 hK hδ j (h (e.1 + eμ e.2))

end

section
variable {I P : Type} [Fintype I] [Fintype P]
variable {α : I → Type} [∀ i, MeasurableSpace (α i)]
variable (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

open Classical in
/-- `T` is unchanged by a measure preserving change of variables -/
theorem TE_mp {f f' : P → (∀ i, α i) → ℝ} (T : (∀ i, α i) → (∀ i, α i))
    (hT : MeasurePreserving T (Measure.pi μ) (Measure.pi μ)) (hm : ∀ q, Measurable (f' q))
    (h : ∀ q x, f' q (T x) = f q x) (p : P) (S : Finset P) (s : ℝ) :
    TE μ f' p S s = TE μ f p S s := by
  have key : ∀ g : (∀ i, α i) → ℝ, Measurable g →
      ∫ x, g x ∂(Measure.pi μ) = ∫ x, g (T x) ∂(Measure.pi μ) := by
    intro g hg
    conv_lhs => rw [← hT.map_eq]
    exact integral_map hT.measurable.aemeasurable hg.aestronglyMeasurable
  unfold TE ZE
  congr 1
  · rw [key (fun x => f' p x * ∏ q ∈ S.erase p, (1 + s * f' q x))
      ((hm p).mul (Finset.measurable_prod _ fun q _ => ((hm q).const_mul s).const_add 1))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [h])
  · rw [key (fun x => ∏ q ∈ S, (1 + s * f' q x))
      (Finset.measurable_prod _ fun q _ => ((hm q).const_mul s).const_add 1)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [h])

end

end
end UVLean.Eb
