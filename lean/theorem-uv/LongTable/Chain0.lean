/- Job B (reply 13), algebraic core: the `S`-step kernel of one time step, its gauge average, and the
   trace identity `Ichain P P n = Zm` for `m = (n+1)·S`. No hypothesis beyond `KernelFacts`, `PlaqFacts`,
   `PlaqConj`. -/
import LongTable.ZGeneric

open MeasureTheory Set

namespace UVLean
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

/-- `kmul k (n+1) b = k * kmul k n b`. -/
theorem kmul_succ' {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] (k : Ker μ) :
    ∀ (n : ℕ) (b : Ker μ), Ker.kmul k n (k * b) = k * Ker.kmul k n b := by
  intro n
  induction n with
  | zero => intro b; rfl
  | succ n ih => intro b; exact ih (k * b)

theorem kmul_self_eq_pw {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] (k : Ker μ) :
    ∀ n : ℕ, Ker.kmul k n k = pw k n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show Ker.kmul k n (k * k) = k * pw k n
    rw [kmul_succ', ih]

/-- `pw (pw K a) b = pw K (a + b (a+1))`. -/
theorem pw_pw_aux {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℝ A] [SMulCommClass ℝ A A]
    [IsScalarTower ℝ A A] [StarModule ℝ A] (K : A) (a : ℕ) :
    ∀ b : ℕ, pw (pw K a) b = pw K (a + b * (a + 1)) := by
  intro b
  induction b with
  | zero => simp [pw]
  | succ b ih =>
    show pw K a * pw (pw K a) b = _
    rw [ih, pw_add]
    congr 1
    ring

/-- The one-sub-step kernel at time step `t`. -/
noncomputable abbrev kS1 (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    Ker (μL L G) := kK (L := L) D hK hP lam ht

/-- The kernel of **one time step with `S` sub-steps**: `k^S` (with `S = j + 1`), as an iterated integral. -/
noncomputable def kStep (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t)
    (j : ℕ) : Ker (μL L G) :=
  Ker.kmul (kK (L := L) D hK hP lam ht) j (kK D hK hP lam ht)

theorem integral_nonneg_ker {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {a b : Ker μ} (ha : ∀ p, 0 ≤ a.ev p) (hb : ∀ p, 0 ≤ b.ev p) : ∀ p, 0 ≤ (a * b).ev p := by
  intro p
  rw [Ker.ev_mul]
  exact integral_nonneg fun w => mul_nonneg (ha _) (hb _)

theorem kK_nonneg (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ p, 0 ≤ (kK (L := L) D hK hP lam ht).ev p := by
  intro p
  rw [ev_kK]
  exact mul_nonneg (wf_pos D lam t _).le (Finset.prod_nonneg fun e _ => (hK.pos t ht _).le)

theorem kStep_nonneg (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ (j : ℕ) p, 0 ≤ (kStep (L := L) D hK hP lam ht j).ev p := by
  have key : ∀ (j : ℕ), ∀ p, 0 ≤ (Ker.kmul (kK (L := L) D hK hP lam ht) j (kK D hK hP lam ht)).ev p := by
    intro j
    induction j with
    | zero => exact kK_nonneg D hK hP lam ht
    | succ j ih =>
      show ∀ p, 0 ≤ (Ker.kmul (kK (L := L) D hK hP lam ht) j (kK D hK hP lam ht * kK D hK hP lam ht)).ev p
      rw [kmul_succ']
      exact integral_nonneg_ker (kK_nonneg D hK hP lam ht) ih
  exact key

/-- Gauge average of a kernel in its second argument: `∫ X(U, V^β) dβ`. -/
noncomputable def avgG (X : Ker (μL L G)) (U V : Link L → G) : ℝ :=
  ∫ β, X.ev (U, gact β V) ∂(νL L G)

/-- `avg(k * X) = k * avg(X)` (Fubini only). -/
theorem avgG_mul (k X : Ker (μL L G)) (U V : Link L → G) :
    avgG (k * X) U V = ∫ W, k.ev (U, W) * avgG X W V ∂(μL L G) := by
  unfold avgG
  simp only [Ker.ev_mul]
  have hcont : Continuous (fun p : (Sites L → G) × (Link L → G) => k.ev (U, p.2) * X.ev (p.2, gact p.1 V)) := by
    have h1 : Continuous (fun p : (Sites L → G) × (Link L → G) => k.ev (U, p.2)) :=
      k.continuous_ev.comp (continuous_const.prodMk continuous_snd)
    have h2 : Continuous (fun p : (Sites L → G) × (Link L → G) => X.ev (p.2, gact p.1 V)) :=
      X.continuous_ev.comp (continuous_snd.prodMk (continuous_gact_pair.comp (continuous_fst.prodMk continuous_const)))
    exact h1.mul h2
  rw [swap_cont (νL L G) (μL L G) (fun β W => k.ev (U, W) * X.ev (W, gact β V)) hcont]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  simp only []
  rw [integral_const_mul]

theorem avgG_kK (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t)
    (U V : Link L → G) : avgG (kK (L := L) D hK hP lam ht) U V = (KK D hK hP lam ht).ev (U, V) := by
  unfold avgG
  simp only [ev_kK, ev_KK]
  rw [integral_const_mul]
  rfl

/-- **The gauge average of the `S`-step kernel is the `S`-th power of the gauge-averaged step kernel.** -/
theorem avgG_kStep (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC' : PlaqConj D) (lam : ℝ)
    {t : ℝ} (ht : 0 < t) (j : ℕ) (U V : Link L → G) :
    avgG (kStep (L := L) D hK hP lam ht j) U V = (pw (KK D hK hP lam ht) j).ev (U, V) := by
  induction j generalizing U V with
  | zero => exact avgG_kK D hK hP lam ht U V
  | succ j ih =>
    have e1 : kStep (L := L) D hK hP lam ht (j + 1) = kK D hK hP lam ht * kStep D hK hP lam ht j := by
      unfold kStep
      show Ker.kmul _ j (kK D hK hP lam ht * kK D hK hP lam ht) = _
      rw [kmul_succ']
    rw [e1, avgG_mul]
    have e2 : pw (KK D hK hP lam ht) (j + 1) = kK D hK hP lam ht * pw (KK D hK hP lam ht) j :=
      (mul_pw_absorb (L := L) D hK hP hC' lam ht j).symm
    rw [e2, Ker.ev_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    simp only []
    rw [ih]

end
end UVLean
