/- Job Eb9, part 1: the statement `E4_main` and the exact formula for one slab. No `sorry`. -/
import LongTable.Eb7i
import LongTable.Eb8c5
import LongTable.Module8b

open Finset Filter Topology UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt UVLean.Stmt2 UVLean.Chain

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G)

/-! ## the target -/

/-- the three parts of `E4`, with the threshold `ch.E.p 0` replaced by `p0`, and only the fields of
`Extra` that they use -/
def E4core (hK : KernelFacts D) (hP : PlaqFacts D) (K : ℕ) (c : ℝ) (p0 : ℝ → ℝ) (κ0 : ℝ) (R0 : ℝ → ℕ)
    (dat0 : Bool → ℝ → ℕ → Datum Lg) (cvol : Bool → ℝ → ℕ → ℝ) : Prop :=
  (∃ Q : ℝ → ℝ, IsPolylog Q ∧ IsPolylog (fun a => (R0 a : ℝ)) ∧ ∃ a₁ : ℝ, 0 < a₁ ∧
    ∀ l0 ∈ Set.Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₁ → ∀ θ : Bool,
      (dat0 θ l0 j).κ ≤ κ0 ∧ ((dat0 θ l0 j).R : ℝ) ≤ R0 (tau c l0 j) ∧
      (dat0 θ l0 j).p = p0 (tau c l0 j) ∧ (dat0 θ l0 j).g = g0 θ (tau c l0 j) ∧
      (dat0 θ l0 j).η ≤ Q (tau c l0 j) * g0 θ (tau c l0 j)) ∧
  (∀ l0 j, (dat0 false l0 j).d.m = (dat0 true l0 j).d.m) ∧
  ∀ L₀ M₀ : ℕ, 0 < L₀ → 0 < M₀ → Even L₀ → Even M₀ → ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ l0 ∈ Set.Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ → ∀ θ : Bool, ∀ (tl : Chain.Tail) (hd : Chain.Head tl),
      HeadFor c l0 L₀ M₀ j θ hd →
      Approx (Lat3.eta (Chain.n3 hd.L hd.Nt) G) (nuZero D hK hP K L₀ M₀ c l0 j θ hd)
        (Lat3.Dgood Lg (Chain.n3 hd.L hd.Nt) (p0 (tau c l0 j)) (g0 θ (tau c l0 j)))
        (fun U => cvol θ l0 j * cells (Chain.n3 hd.L hd.Nt) + (dat0 θ l0 j).act Lg (Chain.n3 hd.L hd.Nt) U)
        ((tau c l0 j) ^ K)

/-- **`E4_main`**, with the correction: one `c1`, all `c ∈ (0, c1]` -/
def E4main (hK : KernelFacts D) (hP : PlaqFacts D) : Prop :=
  ∃ c1 : ℝ, 0 < c1 ∧ ∀ c, 0 < c → c ≤ c1 → ∀ (K : ℕ) (p0 : ℝ → ℝ), P0 p0 →
    ∃ (κ0 : ℝ) (R0 : ℝ → ℕ) (dat0 : Bool → ℝ → ℕ → Datum Lg) (cvol : Bool → ℝ → ℕ → ℝ),
      1 ≤ κ0 ∧ E4core D Lg hK hP K c p0 κ0 R0 dat0 cvol

/-- `E4core` gives `E4` for every `ex` with these fields -/
theorem e4_of_core (hK : KernelFacts D) (hP : PlaqFacts D) (K : ℕ) (c : ℝ) (ch : Choice2 Lg) (ex : Extra Lg)
    (h : E4core D Lg hK hP K c (ch.E.p 0) ex.κ0 ex.R0 ex.dat0 ex.cvol) : E4 Lg D hK hP K c ch ex := h

/-! ## one slab -/

variable {L : ℕ} [NeZero L]

/-- the step of the slab from `t` to `t+1` -/
noncomputable def stp {Nt : ℕ} [NeZero Nt] (c τ : ℝ) (j m : ℕ) (U : Conf (Chain.n3 L Nt) G) (t : ZMod Nt) :
    Step G L :=
  ⟨Chain.spat U t, UVLean.gact (Chain.temp U t) (Chain.spat U (t + 1)), c, τ, j, m⟩

/-- the local term of the slab at the spatial site `p` -/
noncomputable def slabT (s : Step G L) (k : ℕ) (p : Sites L) : ℝ :=
  -(loc D s (Fr s D Lg) p k - T1abs D Lg s.δ s.τ (s.κ Lg) s.j k)
    + (∑ μ : Fin 2, rE Lg s (p, μ)) + rP D Lg s p
    + eps Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) p / s.τ

/-- the quadratic part of the slab -/
noncomputable def kin (s : Step G L) : ℝ :=
  KF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) / s.τ

/-- positivity of the one-step kernel -/
theorem kStepSym_pos (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {t : ℝ} (ht : 0 < t) (j : ℕ)
    (U V : Link L → G) : 0 < (kStepSym D hK hP lam ht j).ev (U, V) := by
  rw [kStepSym_eq hK hP lam ht]
  set f : (Fin j → (Link L → G)) → ℝ := fun W =>
    (∏ i ∈ Finset.range (j + 1), qf D t (path U W V i) (path U W V (i + 1)))
      * Real.exp (-t * lam * QuadBound.Sp (j + 1) (fun i => Vp D (path U W V i))) with hf
  have hpos : ∀ W, 0 < f W := fun W =>
    mul_pos (prod_pos fun i _ => qf_pos D hK ht _ _) (Real.exp_pos _)
  have hpath : ∀ i, Continuous fun W : Fin j → (Link L → G) => path U W V i := fun i => cont_path U V i
  have hV : Continuous fun X : Link L → G => Vp D X := by
    unfold Vp
    have := hP.cont
    unfold plaq
    fun_prop
  have hc : Continuous f := by
    refine Continuous.mul ?_ ?_
    · exact continuous_finsetProd _ fun i _ =>
        (cont_qf D hK ht).comp ((hpath i).prodMk (hpath (i + 1)))
    · refine Real.continuous_exp.comp (Continuous.mul continuous_const ?_)
      unfold QuadBound.Sp
      fun_prop
  obtain ⟨W0, -, hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty (α := Fin j → (Link L → G))) hc.continuousOn
  have hint : Integrable f (Measure.pi fun _ : Fin j => μL L G) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h1 : ∫ _ : Fin j → (Link L → G), f W0 ∂(Measure.pi fun _ => μL L G) ≤ ∫ W, f W ∂(Measure.pi fun _ => μL L G) :=
    integral_mono (integrable_const _) hint fun W => hmin (Set.mem_univ W)
  rw [integral_const] at h1
  simp at h1
  exact lt_of_lt_of_le (hpos W0) h1

/-- (SF) at every plaquette gives the three global conditions of the factorisation -/
theorem sf_all (s : Step G L) {R : ℕ} {M : ℝ} (h : ∀ p, s.SF Lg R M p) :
    (∀ l, Lg.dist1 ((s.U l)⁻¹ * s.U' l) < 1 / 4) ∧ (∀ l, ‖s.θ Lg l‖ ≤ M) ∧ (∀ p, ‖s.F Lg p‖ ≤ M) := by
  have hl : ∀ l : Link L, l ∈ linksOf (a := L) (b := L) l.1 := by
    rintro ⟨q, μ⟩; fin_cases μ <;> simp [linksOf]
  have hb : ∀ l : Link L, l ∈ Ball (a := L) (b := L) l R := fun l =>
    ball_mono _ (Nat.zero_le R) (by simp [Ball])
  have H : ∀ l : Link L, Lg.dist1 ((s.U l)⁻¹ * s.U' l) < 1 / 4 ∧ ‖s.θ Lg l‖ ≤ M ∧
      ∀ q ∈ plaqOf (a := L) (b := L) l, Lg.dist1 (holS s.U q) < 1 / 4 ∧ ‖s.F Lg q‖ ≤ M :=
    fun l => h l.1 l (hl l) l (hb l)
  refine ⟨fun l => (H l).1, fun l => (H l).2.1, fun p => ?_⟩
  have hp : ((p, 0) : Link L) ∈ linksOf (a := L) (b := L) p := hl (p, 0)
  have hq := mem_plaqOf_of (L := L) (p, 0) p hp
  exact ((H (p, 0)).2.2 p hq).2

/-- **one slab**: `−log k^sym` is the sum of the constants, the local terms and the kernel form, up to
the error of 7a -/
theorem slab_formula (hK : KernelFacts D) (hP : PlaqFacts D) {C : ℝ} (hC : Chart Lg C) (lam : ℝ)
    (s : Step G L) (hδ : 0 < s.δ) (hl : lam * s.τ ^ 2 = s.c ^ 2) (hκ0 : 0 ≤ s.κ Lg)
    (hκ1 : s.κ Lg ≤ 1 / 16) {R : ℕ} {M : ℝ} (hM : 0 ≤ M) (hM1 : M ≤ 1 / 300)
    (hSF : ∀ p, s.SF Lg R M p) (k : ℕ) {e : ℝ}
    (h7a : |Real.log (∫ u, (∏ l, s.A D Lg u l) * (∏ p, s.B D Lg u p) * dens D s.δ s.τ u
          ∂(Measure.pi fun _ : Fin s.j => μL L G))
        - ∑ p, loc D s (Fr s D Lg) p k| ≤ e)
    (h7d : Scl D Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.c / s.τ
      = Qc Lg s / s.τ + (∑ l, rE Lg s l + ∑ p, rP D Lg s p)) :
    |(-Real.log ((kStepSym D hK hP lam hδ s.j).ev (s.U, s.U')))
      - (∑ p, (cvolE D Lg s.δ s.τ (s.κ Lg) s.j k + slabT D Lg s k p) + kin Lg s)| ≤ e := by
  obtain ⟨hnear, hθ, hF⟩ := sf_all Lg s hSF
  have hτS : s.τ = (s.j + 1 : ℕ) * s.δ := by unfold Step.δ; field_simp
  have fac := factorisation (D := D) (Lg := Lg) (U := s.U) (j := s.j) (m := s.m) (κ := s.κ Lg)
    hK hP hC s.U' (δ := s.δ) (τ := s.τ) (lam := lam) (c := s.c) (M := M) hδ hτS hl hκ0 hκ1 hM hM1
    hnear hθ hF
  have pos := kStepSym_pos D hK hP lam hδ s.j s.U s.U'
  set I := ∫ u, (∏ l, s.A D Lg u l) * (∏ p, s.B D Lg u p) * dens D s.δ s.τ u
    ∂(Measure.pi fun _ : Fin s.j => μL L G) with hI
  have fac' : (kStepSym D hK hP lam hδ s.j).ev (s.U, s.U')
      = D.p s.τ 1 ^ Fintype.card (Link L)
        * Real.exp (-Scl D Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.c / s.τ) * I := fac
  have hτ : 0 < s.τ := by rw [hτS]; positivity
  have hp : 0 < D.p s.τ 1 := hK.pos _ hτ 1
  have hA : 0 < D.p s.τ 1 ^ Fintype.card (Link L)
      * Real.exp (-Scl D Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.c / s.τ) :=
    mul_pos (pow_pos hp _) (Real.exp_pos _)
  have hI0 : 0 < I := by
    rw [fac'] at pos
    exact pos_of_mul_pos_right pos hA.le
  have lg : Real.log ((kStepSym D hK hP lam hδ s.j).ev (s.U, s.U'))
      = (Fintype.card (Link L) : ℝ) * Real.log (D.p s.τ 1)
        - Scl D Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.c / s.τ + Real.log I := by
    rw [fac', Real.log_mul hA.ne' hI0.ne', Real.log_mul (pow_ne_zero _ hp.ne') (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp]
    ring
  have card : (Fintype.card (Link L) : ℝ) = ∑ _p : Sites L, (2 : ℝ) := by
    have : Fintype.card (Link L) = Fintype.card (Sites L) * 2 := by
      rw [show Fintype.card (Link L) = Fintype.card (Sites L × Fin 2) from rfl, Fintype.card_prod,
        Fintype.card_fin]
    rw [this, sum_const, card_univ, nsmul_eq_mul]
    push_cast; ring
  have split : ∑ l : Link L, rE Lg s l = ∑ p : Sites L, ∑ μ : Fin 2, rE Lg s (p, μ) :=
    Fintype.sum_prod_type (fun l : Sites L × Fin 2 => rE Lg s l)
  have q : Qc Lg s / s.τ = kin Lg s + ∑ p, eps Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) p / s.τ := by
    unfold Qc wS kin
    rw [Q_split, add_div, sum_div]
  have key : (∑ p, (cvolE D Lg s.δ s.τ (s.κ Lg) s.j k + slabT D Lg s k p) + kin Lg s)
      = -((Fintype.card (Link L) : ℝ) * Real.log (D.p s.τ 1))
        + Scl D Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.c / s.τ - ∑ p, loc D s (Fr s D Lg) p k := by
    rw [h7d, q, split, card, sum_mul]
    have : ∀ p, cvolE D Lg s.δ s.τ (s.κ Lg) s.j k + slabT D Lg s k p
        = -(2 * Real.log (D.p s.τ 1)) - loc D s (Fr s D Lg) p k + (∑ μ : Fin 2, rE Lg s (p, μ))
          + rP D Lg s p + eps Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) p / s.τ := by
      intro p; unfold cvolE slabT; ring
    rw [sum_congr rfl fun p _ => this p]
    simp only [sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
    ring
  rw [key, lg]
  rw [show -((Fintype.card (Link L) : ℝ) * Real.log (D.p s.τ 1)
        - Scl D Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.c / s.τ + Real.log I)
      - (-((Fintype.card (Link L) : ℝ) * Real.log (D.p s.τ 1))
        + Scl D Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.c / s.τ - ∑ p, loc D s (Fr s D Lg) p k)
      = -(Real.log I - ∑ p, loc D s (Fr s D Lg) p k) by ring, abs_neg]
  exact h7a

end
end UVLean.Eb
