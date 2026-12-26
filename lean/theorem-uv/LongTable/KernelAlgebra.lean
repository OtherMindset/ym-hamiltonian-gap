/- Kernels on a compact space `X` with a finite measure `μ`: the algebra `Ker μ` of continuous kernels
  `a : X × X → ℝ` with product `(a b)(u,v) = ∫ a(u,w) b(w,v) dμ(w)`, star = transpose and the trace
  `τ a = ∫ a(u,u) dμ(u)`.  It is a non-unital real *-algebra with `IsTrace τ` (so `Golden` applies). -/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import LongTable.Golden

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- Continuous kernels (a type of its own: `C(X × X, ℝ)` already has the pointwise product). -/
def Ker (μ : Measure X) : Type _ := C(X × X, ℝ)

namespace Ker
variable {μ}

instance : AddCommGroup (Ker μ) := inferInstanceAs (AddCommGroup C(X × X, ℝ))
instance : Module ℝ (Ker μ) := inferInstanceAs (Module ℝ C(X × X, ℝ))

/-- The underlying function. -/
def ev (a : Ker μ) : X × X → ℝ := fun p => (show C(X × X, ℝ) from a) p

def ofC (f : C(X × X, ℝ)) : Ker μ := f

theorem continuous_ev (a : Ker μ) : Continuous a.ev := (show C(X × X, ℝ) from a).continuous

@[ext] theorem ext {a b : Ker μ} (h : ∀ p, a.ev p = b.ev p) : a = b :=
  ContinuousMap.ext h

@[simp] theorem ev_add (a b : Ker μ) (p) : (a + b).ev p = a.ev p + b.ev p := rfl
@[simp] theorem ev_neg (a : Ker μ) (p) : (-a).ev p = -a.ev p := rfl
@[simp] theorem ev_sub (a b : Ker μ) (p) : (a - b).ev p = a.ev p - b.ev p := rfl
@[simp] theorem ev_zero (p : X × X) : (0 : Ker μ).ev p = 0 := rfl
@[simp] theorem ev_smul (r : ℝ) (a : Ker μ) (p) : (r • a).ev p = r * a.ev p := rfl

theorem integrable_of_cont {g : X → ℝ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

theorem integrable_of_cont2 {g : X × X → ℝ} (hg : Continuous g) : Integrable g (μ.prod μ) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- The integrand of the product. -/
theorem cont_mulf (a b : Ker μ) : Continuous (fun p : X × X => ∫ w, a.ev (p.1, w) * b.ev (w, p.2) ∂μ) := by
  have := continuous_parametric_integral_of_continuous (μ := μ) (s := Set.univ)
    (f := fun (p : X × X) (w : X) => a.ev (p.1, w) * b.ev (w, p.2))
    (by
      apply Continuous.mul
      · exact a.continuous_ev.comp (by fun_prop)
      · exact b.continuous_ev.comp (by fun_prop)) isCompact_univ
  simpa [Measure.restrict_univ] using this

instance : Mul (Ker μ) :=
  ⟨fun a b => (⟨fun p => ∫ w, a.ev (p.1, w) * b.ev (w, p.2) ∂μ, cont_mulf a b⟩ : C(X × X, ℝ))⟩

@[simp] theorem ev_mul (a b : Ker μ) (p : X × X) :
    (a * b).ev p = ∫ w, a.ev (p.1, w) * b.ev (w, p.2) ∂μ := rfl

instance : Star (Ker μ) :=
  ⟨fun a => (⟨fun p => a.ev (p.2, p.1), a.continuous_ev.comp (by fun_prop)⟩ : C(X × X, ℝ))⟩

@[simp] theorem ev_star (a : Ker μ) (p : X × X) : (star a).ev p = a.ev (p.2, p.1) := rfl

/-- Pointwise integrability helper: `w ↦ a(u,w) b(w,v)`. -/
theorem int_ab (a b : Ker μ) (u v : X) : Integrable (fun w => a.ev (u, w) * b.ev (w, v)) μ :=
  integrable_of_cont ((a.continuous_ev.comp (by fun_prop)).mul (b.continuous_ev.comp (by fun_prop)))

theorem mul_assoc' (a b c : Ker μ) : a * b * c = a * (b * c) := by
  ext ⟨u, v⟩
  simp only [ev_mul]
  have h1 : ∀ z, (∫ w, a.ev (u, w) * b.ev (w, z) ∂μ) * c.ev (z, v)
      = ∫ w, a.ev (u, w) * b.ev (w, z) * c.ev (z, v) ∂μ := fun z => by
    rw [integral_mul_const]
  have h2 : ∀ w, a.ev (u, w) * ∫ z, b.ev (w, z) * c.ev (z, v) ∂μ
      = ∫ z, a.ev (u, w) * (b.ev (w, z) * c.ev (z, v)) ∂μ := fun w => by
    rw [integral_const_mul]
  simp_rw [h1, h2]
  have := integral_integral_swap (μ := μ) (ν := μ)
    (f := fun z w => a.ev (u, w) * b.ev (w, z) * c.ev (z, v))
    (integrable_of_cont2 (by
      have := a.continuous_ev; have := b.continuous_ev; have := c.continuous_ev
      fun_prop))
  rw [this]
  simp_rw [mul_assoc]

theorem left_distrib' (a b c : Ker μ) : a * (b + c) = a * b + a * c := by
  ext ⟨u, v⟩
  simp only [ev_mul, ev_add, mul_add]
  exact integral_add (int_ab a b u v) (int_ab a c u v)

theorem right_distrib' (a b c : Ker μ) : (a + b) * c = a * c + b * c := by
  ext ⟨u, v⟩
  simp only [ev_mul, ev_add, add_mul]
  exact integral_add (int_ab a c u v) (int_ab b c u v)

theorem zero_mul' (a : Ker μ) : 0 * a = 0 := by ext ⟨u, v⟩; simp
theorem mul_zero' (a : Ker μ) : a * 0 = 0 := by ext ⟨u, v⟩; simp

instance : NonUnitalRing (Ker μ) :=
  { (inferInstance : AddCommGroup (Ker μ)) with
    mul := (· * ·)
    left_distrib := left_distrib'
    right_distrib := right_distrib'
    zero_mul := zero_mul'
    mul_zero := mul_zero'
    mul_assoc := mul_assoc' }

theorem star_star' (a : Ker μ) : star (star a) = a := by ext ⟨u, v⟩; simp
theorem star_mul'' (a b : Ker μ) : star (a * b) = star b * star a := by
  ext ⟨u, v⟩
  simp only [ev_star, ev_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp [mul_comm]
theorem star_add' (a b : Ker μ) : star (a + b) = star a + star b := by ext ⟨u, v⟩; simp

instance : StarRing (Ker μ) :=
  { (inferInstance : Star (Ker μ)) with
    star_involutive := star_star'
    star_mul := star_mul''
    star_add := star_add' }

instance : SMulCommClass ℝ (Ker μ) (Ker μ) :=
  ⟨fun r a b => by
    ext ⟨u, v⟩
    simp only [smul_eq_mul, ev_smul, ev_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only []; ring)⟩

instance : IsScalarTower ℝ (Ker μ) (Ker μ) :=
  ⟨fun r a b => by
    ext ⟨u, v⟩
    simp only [smul_eq_mul, ev_smul, ev_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only []; ring)⟩

instance : StarModule ℝ (Ker μ) :=
  ⟨fun r a => by ext ⟨u, v⟩; simp⟩

/-- The trace. -/
noncomputable def tr (μ : Measure X) [IsFiniteMeasure μ] : Ker μ →ₗ[ℝ] ℝ where
  toFun a := ∫ u, a.ev (u, u) ∂μ
  map_add' a b := by
    simp only [ev_add]
    exact integral_add (integrable_of_cont (a.continuous_ev.comp (by fun_prop)))
      (integrable_of_cont (b.continuous_ev.comp (by fun_prop)))
  map_smul' r a := by
    simp only [ev_smul, RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul _ _

theorem tr_apply (a : Ker μ) : tr μ a = ∫ u, a.ev (u, u) ∂μ := rfl

theorem tr_mul (a b : Ker μ) : tr μ (a * b) = ∫ u, ∫ w, a.ev (u, w) * b.ev (w, u) ∂μ ∂μ := rfl

theorem tr_cyc (a b : Ker μ) : tr μ (a * b) = tr μ (b * a) := by
  rw [tr_mul, tr_mul]
  have := integral_integral_swap (μ := μ) (ν := μ)
    (f := fun u w => a.ev (u, w) * b.ev (w, u))
    (integrable_of_cont2 (by
      have := a.continuous_ev; have := b.continuous_ev
      fun_prop))
  rw [this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only []; ring

theorem tr_star (a : Ker μ) : tr μ (star a) = tr μ a := rfl

theorem tr_nonneg (a : Ker μ) : 0 ≤ tr μ (a * star a) := by
  rw [tr_mul]
  refine integral_nonneg fun u => integral_nonneg fun w => ?_
  simp only [Pi.zero_apply, ev_star]
  nlinarith [sq_nonneg (a.ev (u, w))]

theorem isTrace : IsTrace (tr μ) :=
  ⟨tr_cyc, tr_star, tr_nonneg⟩

/-! ## The chain lemma -/

/-- `I(n, b) = ∫ (∏_{i<n} k(w_i, w_{i+1})) · b(w_n, w_0) dμ^{n+1}`. -/
def Ichain (k b : Ker μ) (n : ℕ) : ℝ :=
  ∫ w : Fin (n + 1) → X, (∏ i : Fin n, k.ev (w i.castSucc, w i.succ)) * b.ev (w (Fin.last n), w 0)
    ∂(Measure.pi fun _ => μ)

/-- `k·(k·…(k·b))` with `n` factors `k`. -/
def kmul (k : Ker μ) : ℕ → Ker μ → Ker μ
  | 0, b => b
  | n + 1, b => kmul k n (k * b)

theorem Ichain_zero (k b : Ker μ) : Ichain k b 0 = tr μ b := by
  unfold Ichain
  have he := (measurePreserving_piUnique (fun _ : Fin 1 => μ)).symm
  rw [← he.integral_comp']
  simp [tr_apply]

theorem Ichain_succ (k b : Ker μ) (n : ℕ) : Ichain k b (n + 1) = Ichain k (k * b) n := by
  unfold Ichain
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) (Fin.last (n + 1))).symm
  rw [← he.integral_comp']
  have hl : ∀ (z : X) (v : Fin (n + 1) → X),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => X) (Fin.last (n + 1))).symm (z, v)
        (Fin.last (n + 1)) = z := by
    intro z v
    simp [MeasurableEquiv.piFinSuccAbove]
  have hc : ∀ (z : X) (v : Fin (n + 1) → X) (j : Fin (n + 1)),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => X) (Fin.last (n + 1))).symm (z, v)
        j.castSucc = v j := by
    intro z v j
    simp [MeasurableEquiv.piFinSuccAbove]
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => X) (Fin.last (n + 1))).symm with he_def
  have hint : ∀ (z : X) (v : Fin (n + 1) → X),
      (∏ i : Fin (n + 1), k.ev (e (z, v) i.castSucc, e (z, v) i.succ)) *
          b.ev (e (z, v) (Fin.last (n + 1)), e (z, v) 0)
        = (∏ i : Fin n, k.ev (v i.castSucc, v i.succ)) * (k.ev (v (Fin.last n), z) * b.ev (z, v 0)) := by
    intro z v
    rw [Fin.prod_univ_castSucc]
    have h0 : e (z, v) 0 = v 0 := by
      have := hc z v 0
      simpa using this
    have h1 : ∀ i : Fin n, k.ev (e (z, v) i.castSucc.castSucc, e (z, v) i.castSucc.succ)
        = k.ev (v i.castSucc, v i.succ) := by
      intro i
      rw [hc z v i.castSucc, Fin.succ_castSucc, hc z v i.succ]
    have h2 : k.ev (e (z, v) (Fin.last n).castSucc, e (z, v) (Fin.last n).succ)
        = k.ev (v (Fin.last n), z) := by
      rw [hc z v (Fin.last n), Fin.succ_last, hl]
    rw [Finset.prod_congr rfl (fun i _ => h1 i), h2, hl, h0]
    ring
  simp_rw [hint]
  rw [integral_prod_symm]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [ev_mul]
    rw [integral_const_mul]
  · have hk := k.continuous_ev
    have hb := b.continuous_ev
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_finsetProd _ (fun i _ => ?_) |>.mul ?_
    · exact hk.comp (by fun_prop)
    · exact (hk.comp (by fun_prop)).mul (hb.comp (by fun_prop))

theorem Ichain_eq (k : Ker μ) : ∀ (n : ℕ) (b : Ker μ), Ichain k b n = tr μ (kmul k n b)
  | 0, b => Ichain_zero k b
  | n + 1, b => by rw [Ichain_succ, Ichain_eq k n (k * b)]; rfl

end Ker
end

end UVLean

#print axioms UVLean.Ker.isTrace
#print axioms UVLean.Ker.Ichain_eq
