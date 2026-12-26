/- Theorem UV, module 7a: kernel data, local terms, the class of
   actions `ClassData κ R η₀ p g`, and the action `Φ` on a torus.

   STATUS: no `sorry`. Every theorem in this file is proved; see `AxiomsCheck.lean` for the axioms. -/
import LongTable.Lattice3

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

/-! ## Kernel data -/

/-- Squared `ℓ²` norm of a finitely supported function on the plaquettes `ℤ³ × {12,13,23}`. -/
noncomputable def sqNorm (φ : ((Fin 3 → ℤ) × Fin 3) →₀ ℝ) : ℝ := φ.sum fun _ v => v ^ 2

/-- The quadratic form `Σ_{z,I,J,d} m I J d φ(z,I) φ(z+d,J)` (a finite sum; `m` has finite support). -/
noncomputable def kernelForm (m : Fin 3 → Fin 3 → (Fin 3 → ℤ) → ℝ)
    (φ : ((Fin 3 → ℤ) × Fin 3) →₀ ℝ) : ℝ :=
  ∑ᶠ z : Fin 3 → ℤ, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d : Fin 3 → ℤ, m I J d * φ (z, I) * φ (z + d, J)

/-- Kernel data of range `R`, symmetric, elliptic with constant `κ`. -/
structure KernelOK (κ : ℝ) (R : ℕ) (m : Fin 3 → Fin 3 → (Fin 3 → ℤ) → ℝ) : Prop where
  one_le : 1 ≤ κ
  finite : (Function.support fun x : Fin 3 × Fin 3 × (Fin 3 → ℤ) => m x.1 x.2.1 x.2.2).Finite
  range : ∀ I J d, R < supNorm d → m I J d = 0
  symm : ∀ I J d, m I J d = m J I (-d)
  elliptic : ∀ φ : ((Fin 3 → ℤ) × Fin 3) →₀ ℝ,
    κ⁻¹ * sqNorm φ ≤ kernelForm m φ ∧ kernelForm m φ ≤ κ * sqNorm φ

/-! ## Local terms on a cube of side `R` -/

/-- A link of the cube `{0,…,R}³` of side `R`: base point in the cube, step inside the cube. -/
def CubeLink (R : ℕ) : Type := {p : (Fin 3 → ℕ) × Fin 3 // (∀ i, p.1 i ≤ R) ∧ p.1 p.2 < R}

instance (R : ℕ) : MeasurableSpace (CubeLink R) := ⊤

/-- Extension of a cube configuration by `1` outside the cube. -/
noncomputable def extC {R : ℕ} (c : CubeLink R → G) (p : (Fin 3 → ℕ) × Fin 3) : G := by
  classical
  exact if h : (∀ i, p.1 i ≤ R) ∧ p.1 p.2 < R then c ⟨p, h⟩ else 1

/-- Holonomy of the plaquette `(w, I)` of the cube. -/
noncomputable def holC {R : ℕ} (c : CubeLink R → G) (w : Fin 3 → ℕ) (I : Fin 3) : G :=
  extC c (w, (planeDirs I).1) * extC c (w + Pi.single (planeDirs I).1 1, (planeDirs I).2) *
    (extC c (w + Pi.single (planeDirs I).2 1, (planeDirs I).1))⁻¹ * (extC c (w, (planeDirs I).2))⁻¹

/-- The plaquette `(w, I)` lies in the cube of side `R`. -/
def plaqInCube (R : ℕ) (w : Fin 3 → ℕ) (I : Fin 3) : Prop :=
  (∀ i, w i ≤ R) ∧ w (planeDirs I).1 < R ∧ w (planeDirs I).2 < R

/-- Gauge action on a cube configuration, by `h : ℕ³ → G` (only the values in the cube matter). -/
def gactC {R : ℕ} (h : (Fin 3 → ℕ) → G) (c : CubeLink R → G) : CubeLink R → G :=
  fun l => h l.1.1 * c l * (h (l.1.1 + Pi.single l.1.2 1))⁻¹

/-- `ω_x(U) = ω(U restricted to x + Q_R)`: the cube read at the site `x` of the torus. -/
def omegaAt {n : Tor} {R : ℕ} (ω : (CubeLink R → G) → ℝ) (U : Conf n G) (x : Site n) : ℝ :=
  ω fun l => U (x + (fun i => ((l.1.1 i : ℕ) : ZMod (n i))), l.1.2)

/-! ## The class `ClassData κ R η₀ p g` -/

/-- The pairs `(m, ω)`. -/
structure ClassData (κ : ℝ) (R : ℕ) (η₀ p g : ℝ) where
  m : Fin 3 → Fin 3 → (Fin 3 → ℤ) → ℝ
  ω : (CubeLink R → G) → ℝ
  m_ok : KernelOK κ R m
  ω_meas : Measurable ω
  /-- gauge invariant (under all gauge transformations of the cube) -/
  ω_gauge : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c
  /-- for `U(1)` (a commutative group): `ω(Ū) = ω(U)` -/
  ω_inv : (∀ a b : G, a * b = b * a) → ∀ c, ω (fun l => (c l)⁻¹) = ω c
  ω_bound : (∀ w I, plaqInCube R w I → Lg.dist1 (holC c w I) < 1 / 4 ∧
      ‖Fhol Lg (holC c w I)‖ ≤ p * g) → |ω c| ≤ η₀
  ω_default : ¬ (∀ w I, plaqInCube R w I → Lg.dist1 (holC c w I) < 1 / 4 ∧
      ‖Fhol Lg (holC c w I)‖ ≤ p * g) → ω c = ω (fun _ => 1)

/-- `ω(h U h⁻¹) = ω(U)` for constant `h`: a consequence of `ω_gauge`. -/
theorem ClassData.ω_conj {κ : ℝ} {R : ℕ} {η₀ p g : ℝ} (D : ClassData Lg κ R η₀ p g) (h : G)
    (c : CubeLink R → G) : D.ω (fun l => h * c l * h⁻¹) = D.ω c :=
  D.ω_gauge (fun _ => h) c

/-! ## The action -/

/-- `Φ(U) = (1/2g²) Σ_{z,I,J,d} m I J d ⟨F(z,I), Ad(T_st U z d) F(z+d,J)⟩ + Σ_x ω_x(U)`. -/
noncomputable def Phi {n : Tor} [∀ i, NeZero (n i)] {R : ℕ} (g : ℝ) (m : Fin 3 → Fin 3 → (Fin 3 → ℤ) → ℝ)
    (ω : (CubeLink R → G) → ℝ) (U : Conf n G) : ℝ :=
  (1 / (2 * g ^ 2)) * ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d : Fin 3 → ℤ,
      m I J d * inner ℝ (Fch Lg U z I) (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J)) +
    ∑ x : Site n, omegaAt ω U x

/-! ## Tests that the definitions are not empty or wrong -/

/-- `Φ(1) = Σ_x ω_x(1)`. -/
theorem Phi_one {n : Tor} [∀ i, NeZero (n i)] {R : ℕ} (g : ℝ)
    (m : Fin 3 → Fin 3 → (Fin 3 → ℤ) → ℝ) (ω : (CubeLink R → G) → ℝ) :
    Phi Lg g m ω (1 : Conf n G) = ∑ x : Site n, omegaAt ω (1 : Conf n G) x := by
  unfold Phi
  have : ∀ z : Site n, ∀ I J : Fin 3, ∀ d : Fin 3 → ℤ,
      m I J d * inner ℝ (Fch Lg (1 : Conf n G) z I)
        (Lg.Ad (Tst (1 : Conf n G) z d) (Fch Lg (1 : Conf n G) (z + dsp n d) J)) = 0 := by
    intro z I J d
    simp [Fch, hol_one, Fhol_one]
  simp [this]

/-- The kernel `m = c · identity` (`m I J d = c` if `I = J` and `d = 0`). -/
def idKernel (c : ℝ) : Fin 3 → Fin 3 → (Fin 3 → ℤ) → ℝ :=
  fun I J d => if I = J ∧ d = 0 then c else 0

theorem kernelForm_id (c : ℝ) (φ : ((Fin 3 → ℤ) × Fin 3) →₀ ℝ) :
    kernelForm (idKernel c) φ = c * sqNorm φ := by
  have h1 : ∀ z : Fin 3 → ℤ, ∀ I J : Fin 3,
      ∑ᶠ d : Fin 3 → ℤ, idKernel c I J d * φ (z, I) * φ (z + d, J) =
        if I = J then c * φ (z, I) * φ (z, J) else 0 := by
    intro z I J
    rw [finsum_eq_single _ 0]
    · by_cases h : I = J <;> simp [idKernel, h]
    · intro d hd; simp [idKernel, hd]
  have h2 : ∀ z : Fin 3 → ℤ, ∑ I : Fin 3, ∑ J : Fin 3,
      ∑ᶠ d : Fin 3 → ℤ, idKernel c I J d * φ (z, I) * φ (z + d, J) = c * ∑ I : Fin 3, φ (z, I) ^ 2 := by
    intro z
    simp only [h1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp [Finset.sum_ite_eq]; ring
  unfold kernelForm
  simp only [h2]
  unfold sqNorm
  set S : Finset (Fin 3 → ℤ) := φ.support.image Prod.fst with hS
  have hsupp : Function.support (fun z : Fin 3 → ℤ => c * ∑ I : Fin 3, φ (z, I) ^ 2) ⊆ (S : Set _) := by
    intro z hz
    simp only [Function.mem_support] at hz
    have : ∑ I : Fin 3, φ (z, I) ^ 2 ≠ 0 := fun h => hz (by rw [h, mul_zero])
    obtain ⟨I, _, hI⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    have : φ (z, I) ≠ 0 := fun h => hI (by rw [h]; ring)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(z, I), Finsupp.mem_support_iff.2 this, rfl⟩)
  rw [finsum_eq_sum_of_support_subset _ hsupp, ← Finset.mul_sum]
  congr 1
  rw [Finsupp.sum, ← Finset.sum_product']
  refine (Finset.sum_subset ?_ ?_).symm
  · intro p hp
    exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨p, hp, rfl⟩, Finset.mem_univ _⟩
  · intro p _ hp
    simp only [Finsupp.mem_support_iff, not_not] at hp
    simp [hp]

/-- `(m = c · identity, ω = 0)` lies in the class, for `κ⁻¹ ≤ c ≤ κ`. -/
theorem idKernel_ok {κ c : ℝ} (R : ℕ) (hκ : 0 < κ) (h1 : κ⁻¹ ≤ c) (h2 : c ≤ κ) :
    KernelOK κ R (idKernel c) := by
  have hκ1 : 1 ≤ κ := by
    by_contra h
    have h := not_le.1 h
    have : κ⁻¹ ≤ κ := h1.trans h2
    have h3 : 1 < κ⁻¹ := (one_lt_inv₀ hκ).2 h
    linarith
  have hc : 0 ≤ c := (inv_nonneg.2 hκ.le).trans h1
  refine ⟨hκ1, ?_, ?_, ?_, ?_⟩
  · refine (Set.finite_range (fun I : Fin 3 => (I, I, (0 : Fin 3 → ℤ)))).subset ?_
    rintro ⟨I, J, d⟩ hx
    simp only [Function.mem_support, idKernel] at hx
    by_cases h : I = J ∧ d = 0
    · obtain ⟨rfl, rfl⟩ := h; exact ⟨I, rfl⟩
    · simp [h] at hx
  · intro I J d hd
    unfold idKernel
    by_cases h : I = J ∧ d = 0
    · exfalso; obtain ⟨_, rfl⟩ := h; simp [supNorm] at hd
    · simp [h]
  · intro I J d
    unfold idKernel
    by_cases h : I = J ∧ d = 0
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h' : ¬ (J = I ∧ -d = 0) := fun ⟨h1, h2⟩ => h ⟨h1.symm, by simpa using h2⟩
      simp only [h, h', ↓reduceIte]
  · intro φ
    rw [kernelForm_id]
    have h0 : 0 ≤ sqNorm φ := Finsupp.sum_nonneg fun _ _ => sq_nonneg _
    exact ⟨mul_le_mul_of_nonneg_right h1 h0, mul_le_mul_of_nonneg_right h2 h0⟩

/-- The class data `(c · identity, 0)`. -/
noncomputable def idData {κ c : ℝ} (R : ℕ) {η₀ p g : ℝ} (hη : 0 ≤ η₀) (hκ : 0 < κ) (h1 : κ⁻¹ ≤ c)
    (h2 : c ≤ κ) : ClassData Lg κ R η₀ p g where
  m := idKernel c
  ω := fun _ => 0
  m_ok := idKernel_ok R hκ h1 h2
  ω_meas := measurable_const
  ω_gauge := fun _ _ => rfl
  ω_inv := fun _ _ => rfl
  ω_bound := fun _ => by simpa using hη
  ω_default := fun _ => rfl

/-- For `m = identity`, `ω = 0`: `Φ(U) = (1/2g²) Σ_P |F_P(U)|²`. -/
theorem Phi_identity {n : Tor} [∀ i, NeZero (n i)] {R : ℕ} (g : ℝ) (U : Conf n G) :
    Phi Lg g (idKernel 1) (fun _ : CubeLink R → G => 0) U =
      (1 / (2 * g ^ 2)) * ∑ z : Site n, ∑ I : Fin 3, ‖Fch Lg U z I‖ ^ 2 := by
  unfold Phi
  have h1 : ∀ z : Site n, ∀ I J : Fin 3,
      ∑ᶠ d : Fin 3 → ℤ, idKernel 1 I J d * inner ℝ (Fch Lg U z I)
        (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J)) =
        if I = J then ‖Fch Lg U z I‖ ^ 2 else 0 := by
    intro z I J
    rw [finsum_eq_single _ 0]
    · by_cases h : I = J
      · subst h
        simp [idKernel, Tst_zero, dsp_zero]
      · simp [idKernel, h]
    · intro d hd; simp [idKernel, hd]
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, omegaAt, Finset.sum_const_zero,
    add_zero]


/-! ## Gauge invariance and translation invariance of `Φ` -/

theorem cast_shift {n : Tor} (x : Site n) (w : Fin 3 → ℕ) (μ : Fin 3) :
    shift μ (x + (fun i => ((w i : ℕ) : ZMod (n i)))) =
      x + (fun i => ((((w + Pi.single μ (1 : ℕ) : Fin 3 → ℕ)) i : ℕ) : ZMod (n i))) := by
  funext i
  simp only [shift, ee, Pi.add_apply, Nat.cast_add]
  by_cases h : i = μ
  · subst h; simp [add_assoc]
  · simp [h]

theorem omegaAt_gauge {n : Tor} {R : ℕ} (ω : (CubeLink R → G) → ℝ) (hh : Site n → G)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (U : Conf n G) (x : Site n) :
    omegaAt ω (gact hh U) x = omegaAt ω U x := by
  unfold omegaAt
  have e : (fun l : CubeLink R => gact hh U (x + (fun i => ((l.1.1 i : ℕ) : ZMod (n i))), l.1.2)) =
      gactC (fun w => hh (x + (fun i => ((w i : ℕ) : ZMod (n i)))))
        (fun l : CubeLink R => U (x + (fun i => ((l.1.1 i : ℕ) : ZMod (n i))), l.1.2)) := by
    funext l
    unfold gactC gact
    rw [cast_shift]
  rw [e, hω]

/-- `Φ(U^h) = Φ(U)` for class data (on every torus). -/
theorem Phi_gauge {n : Tor} [∀ i, NeZero (n i)] {R : ℕ} (g : ℝ)
    (m : Fin 3 → Fin 3 → (Fin 3 → ℤ) → ℝ) (ω : (CubeLink R → G) → ℝ)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c)
    (hh : Site n → G) (U : Conf n G) :
    Phi Lg g m ω (gact hh U) = Phi Lg g m ω U := by
  unfold Phi
  have key : ∀ z : Site n, ∀ I J : Fin 3, ∀ d : Fin 3 → ℤ,
      inner ℝ (Fch Lg (gact hh U) z I)
        (Lg.Ad (Tst (gact hh U) z d) (Fch Lg (gact hh U) (z + dsp n d) J)) =
      inner ℝ (Fch Lg U z I) (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J)) := by
    intro z I J d
    rw [Fch_gauge, Fch_gauge, Tst_gauge]
    simp only [map_mul, map_inv, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [LinearIsometryEquiv.inner_map_map]
    simp
  simp only [key, omegaAt_gauge ω hh hω]

/-- `Φ(τ_a U) = Φ(U)` for every site `a`. -/
theorem Phi_transl {n : Tor} [∀ i, NeZero (n i)] {R : ℕ} (g : ℝ)
    (m : Fin 3 → Fin 3 → (Fin 3 → ℤ) → ℝ) (ω : (CubeLink R → G) → ℝ)
    (a : Site n) (U : Conf n G) :
    Phi Lg g m ω (transl a U) = Phi Lg g m ω U := by
  unfold Phi
  have key : ∀ z : Site n, ∀ I J : Fin 3, ∀ d : Fin 3 → ℤ,
      inner ℝ (Fch Lg (transl a U) z I)
        (Lg.Ad (Tst (transl a U) z d) (Fch Lg (transl a U) (z + dsp n d) J)) =
      inner ℝ (Fch Lg U (z + a) I) (Lg.Ad (Tst U (z + a) d) (Fch Lg U ((z + a) + dsp n d) J)) := by
    intro z I J d
    rw [Fch_transl, Fch_transl, Tst_transl, show z + dsp n d + a = z + a + dsp n d by abel]
  have om : ∀ x : Site n, omegaAt ω (transl a U) x = omegaAt ω U (x + a) := by
    intro x
    unfold omegaAt transl
    congr 1
    funext l
    simp only
    rw [show x + (fun i => ((l.1.1 i : ℕ) : ZMod (n i))) + a =
      x + a + (fun i => ((l.1.1 i : ℕ) : ZMod (n i))) by abel]
  simp only [key, om]
  congr 1
  · congr 1
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun z => by simp)
  · exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun z => by simp)

end Lat3
end UVLean
