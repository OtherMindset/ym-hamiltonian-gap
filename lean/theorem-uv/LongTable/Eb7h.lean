/- Job Eb7, part 8: 7a for the actual family, 7b on the box of radius `k`, 7d as one statement;
U(1) and SU(2); and a proof that the numerical hypotheses can all hold.  No `sorry`. -/
import LongTable.Eb7g

open Finset Filter Topology UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 MeasureTheory UVLean.Cluster
  UVLean.Signed
open scoped RealInnerProductSpace ENNReal
open UVLean.Rp UVLean.Gauss

namespace UVLean.Eb
set_option linter.unusedSectionVars false

/-- **7a**: the logarithm of the expectation in one slab is the sum of the local terms -/
def S7a {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    (D : Gauge G) (Lg : LieData G) : Prop :=
  ∃ c1 : ℝ, 0 < c1 ∧ ∀ (K : ℕ) (p0 : ℝ → ℝ), P0 p0 → ∀ c, 0 < c → c ≤ c1 → ∃ a0 > 0,
    ∀ a, 0 < a → a < a0 → ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ s : Step G L, s.c = c → s.At K a →
    (∀ p, s.SF Lg (s.m + 2) (p0 a * Real.sqrt s.τ) p) →
    |Real.log (∫ u, (∏ e, s.A D Lg u e) * (∏ p, s.B D Lg u p) * dens D s.δ s.τ u
          ∂(Measure.pi fun _ : Fin s.j => μL L G))
        - ∑ p, loc D s (Fr s D Lg) p (kOf K a)| ≤ (L : ℝ) ^ 2 * a ^ (K + 10)

/-- **7b**, on the box of radius `k = ⌈(K+10) log₂(1/a)⌉` -/
def S7b {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    (D : Gauge G) (Lg : LieData G) : Prop :=
  ∃ c1 : ℝ, 0 < c1 ∧ ∀ (K : ℕ) (p0 : ℝ → ℝ), P0 p0 → ∃ N : ℕ,
    ∀ c, 0 < c → c ≤ c1 → ∃ a0 > 0, ∀ a, 0 < a → a < a0 →
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ s : Step G L, s.c = c → s.At K a →
    2 * kOf K a + 1 < L → ∀ p : Sites L,
    (∀ q ∈ boxP p (kOf K a), s.SF Lg (s.m + 2) (p0 a * Real.sqrt s.τ) q) →
    |loc D s (Fr s D Lg) p (kOf K a) - T1abs D Lg s.δ s.τ (s.κ Lg) s.j (kOf K a)|
      ≤ Real.log (1 / a) ^ N * Real.sqrt s.τ

/-- **7d**: identity and size of the two remainders -/
def S7d {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    (D : Gauge G) (Lg : LieData G) : Prop :=
  ∃ Cr c1 : ℝ, 0 < Cr ∧ 0 < c1 ∧ ∀ (K : ℕ) (p0 : ℝ → ℝ), P0 p0 →
    ∀ c, 0 < c → c ≤ c1 → ∃ a0 > 0, ∀ a, 0 < a → a < a0 →
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ s : Step G L, s.c = c → s.At K a →
    Scl D Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.c / s.τ
        = Qc Lg s / s.τ + (∑ l, rE Lg s l + ∑ p, rP D Lg s p)
      ∧ (∀ p, s.SF Lg (s.m + 2) (p0 a * Real.sqrt s.τ) p →
          (∀ l ∈ linksOf (a := L) (b := L) p, |rE Lg s l| ≤ Cr * p0 a ^ 3 * Real.sqrt s.τ)
            ∧ |rP D Lg s p| ≤ Cr * p0 a ^ 3 * Real.sqrt s.τ)

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G} {d : G → ℝ} {D0 : ℕ}

theorem half_pow_kOf (K : ℕ) {a : ℝ} (ha : 0 < a) :
    (1 / 2 : ℝ) ^ kOf K a ≤ a ^ (K + 10) := by
  have h : ((K : ℝ) + 10) * Real.logb 2 (1 / a) ≤ (kOf K a : ℝ) := Nat.le_ceil _
  have e : Real.logb 2 ((1 / a) ^ (K + 10)) ≤ (kOf K a : ℝ) := by
    rw [Real.logb_pow]; push_cast; exact h
  have := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).1 e
  rw [Real.rpow_natCast] at this
  have h2 := one_div_le_one_div_of_le (by positivity) this
  rw [div_pow 1 (2 : ℝ), one_pow]
  refine h2.trans (le_of_eq ?_)
  rw [div_pow, one_pow, one_div_one_div]

theorem s7a (hK : KernelFacts D) (hfc : Continuous D.f) (h50a : S50a D Lg) (h50 : S50b D Lg)
    (h5a : S5a D Lg) (h61 : S61 D Lg) : S7a D Lg := by
  obtain ⟨C1, c61, hC1, hc61, h61'⟩ := h61
  have hρ := Lg.ρ_pos
  set c2 : ℝ := 1 / (2 ^ 15 * (C1 + 1)) with hc2
  have hc20 : 0 < c2 := by positivity
  refine ⟨min (min c61 (Lg.ρ / 4)) (min c2 1),
    lt_min (lt_min hc61 (by positivity)) (lt_min hc20 one_pos), ?_⟩
  intro K p0 hp c hc hc1
  obtain ⟨N1, h61''⟩ := h61' K p0 hp
  have c_61 : c ≤ c61 := hc1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have c_ρ : c ≤ Lg.ρ / 4 := hc1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have c_2 : c ≤ c2 := hc1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have c_1 : c ≤ 1 := hc1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have u15' : (C1 * c ^ 2) ≤ 1 / 2 ^ 15 := by
    have h1 : c ^ 2 ≤ c := by nlinarith
    have h2 : C1 * c ^ 2 ≤ (C1 + 1) * c2 :=
      mul_le_mul (by linarith) (h1.trans c_2) (sq_nonneg _) (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [hc2]; field_simp
  obtain ⟨a1, ha1, hnum⟩ := num_exists (Lg := Lg) 0 le_rfl K p0 hp c hc c_ρ
  obtain ⟨a2, ha2, h2⟩ := h61'' c hc c_61
  have ev : ∀ᶠ a : ℝ in 𝓝[>] 0, Real.log (1 / a) ^ N1 * Real.sqrt a ≤ 1 / 2 ^ 15 :=
    (log_pow_sqrt N1).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 ^ 15 by positivity))
  obtain ⟨a3, ha3, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ev
  refine ⟨min (min (min a1 a2) a3) 1,
    lt_min (lt_min (lt_min ha1 ha2) ha3) one_pos, ?_⟩
  intro a ha0 haa L _ hL s hsc hAt hSF
  have haa' := haa.trans_le (min_le_left (min (min a1 a2) a3) 1)
  have hA1 : a < a1 := haa'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hA2 : a < a2 := haa'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hA3 : a < a3 := haa'.trans_le (min_le_right _ _)
  have hA4 : a < 1 := haa.trans_le (min_le_right _ _)
  obtain ⟨k0, N⟩ := hnum a ha0 hA1 L s hsc hAt
  have hsm := h3 ⟨ha0, hA3⟩
  simp only [Set.mem_setOf_eq] at hsm
  set ℓ : ℝ := Real.log (1 / a) with hℓd
  have hτ : 0 < s.τ := N.hτ
  have hδ : 0 < s.δ := by unfold Step.δ; positivity
  have hτS : s.τ = (s.j + 1 : ℕ) * s.δ := by unfold Step.δ; field_simp
  have := br1_prob hK hδ s.j hτS
  set μ : Link L → Measure (Fin s.j → G) := fun _ => br1 D s.δ s.τ s.j with hμ
  have : ∀ i, IsProbabilityMeasure (μ i) := fun _ => this
  have ℓ0 : 0 ≤ ℓ := by
    rw [hℓd]; exact Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
  have hsq : Real.sqrt s.τ ≤ Real.sqrt a := Real.sqrt_le_sqrt N.hτa
  have s0 : 0 ≤ Real.sqrt s.τ := Real.sqrt_nonneg _
  set e61 : ℝ := ℓ ^ N1 * Real.sqrt s.τ with he61
  have e610 : 0 ≤ e61 := mul_nonneg (pow_nonneg ℓ0 _) s0
  have e61s : e61 ≤ 1 / 2 ^ 15 :=
    (mul_le_mul_of_nonneg_left hsq (pow_nonneg ℓ0 _)).trans hsm
  have u0 : (0 : ℝ) ≤ 1 / 2 ^ 14 := by positivity
  have key : ∀ q, Integrable (fun x => Fr s D Lg q x ^ 2) (Measure.pi μ) ∧
      ∫ x, Fr s D Lg q x ^ 2 ∂(Measure.pi μ) ≤ (1 / 2 ^ 14) ^ 2 := by
    intro q
    obtain ⟨M1, M2⟩ := h2 a ha0 hA2 L hL s hsc hAt q (hSF q)
    have A := sq_PB (L := L) s hK hτ (meas_Fu (Lg := Lg) s q) M1
    have B' := sq_PB (L := L) s hK hτ
      ((meas_Fr (Lg := Lg) s hK hfc hτ q).sub (meas_Fu (Lg := Lg) s q)) M2
    have A1 : Integrable (fun x => Fu s Lg q x ^ 2) (Measure.pi μ) := A.1
    have A2 : ∫ x, Fu s Lg q x ^ 2 ∂(Measure.pi μ) ≤ (C1 * c ^ 2) ^ 2 := A.2
    have B1 : Integrable (fun x => (Fr s D Lg q x - Fu s Lg q x) ^ 2) (Measure.pi μ) := B'.1
    have B2 : ∫ x, (Fr s D Lg q x - Fu s Lg q x) ^ 2 ∂(Measure.pi μ) ≤ e61 ^ 2 := B'.2
    have dom : Integrable (fun x => 2 * Fu s Lg q x ^ 2
        + 2 * (Fr s D Lg q x - Fu s Lg q x) ^ 2) (Measure.pi μ) :=
      (A1.const_mul 2).add (B1.const_mul 2)
    have pt : ∀ x, Fr s D Lg q x ^ 2
        ≤ 2 * Fu s Lg q x ^ 2 + 2 * (Fr s D Lg q x - Fu s Lg q x) ^ 2 := fun x => by
      nlinarith [sq_nonneg (Fr s D Lg q x - 2 * Fu s Lg q x)]
    have hi : Integrable (fun x => Fr s D Lg q x ^ 2) (Measure.pi μ) := by
      refine dom.mono' ((meas_Fr (Lg := Lg) s hK hfc hτ q).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pt x
    refine ⟨hi, (integral_mono hi dom pt).trans ?_⟩
    rw [integral_add (A1.const_mul 2) (B1.const_mul 2), integral_const_mul, integral_const_mul]
    have h1 : (C1 * c ^ 2) ^ 2 ≤ (1 / 2 ^ 15) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hC1.le (sq_nonneg _)) u15' 2
    have h2 : e61 ^ 2 ≤ (1 / 2 ^ 15) ^ 2 := pow_le_pow_left₀ e610 e61s 2
    have e : (4 : ℝ) * (1 / 2 ^ 15) ^ 2 = (1 / 2 ^ 14) ^ 2 := by norm_num
    linarith
  have Fr' : LinkFam μ (linksOf (a := L) (b := L)) (Fr s D Lg) (1 / 2 ^ 14) := by
    have h := fam_restr (s := s) μ univ u0 (fun q => meas_Fr (Lg := Lg) s hK hfc hτ q)
      (fun q => dep_Fr s h50 q) (fun q _ => (key q).1) (fun q _ => (key q).2)
    have e : restr univ (Fr s D Lg) = Fr s D Lg := by
      funext q x; simp [restr]
    rwa [e] at h
  have main := log_local μ (linksOf (a := L) (b := L)) geom_torus Fr' le_rfl (kOf K a)
    (fun p => boxP p (kOf K a)) (fun p => self_mem_boxP p _) (fun p => agree_box p _)
  have mFr : Measurable fun x : Link L → (Fin s.j → G) => ∏ p, (1 + Fr s D Lg p x) :=
    Finset.measurable_prod _ fun p _ => (meas_Fr (Lg := Lg) s hK hfc hτ p).const_add 1
  have eZ : ZE μ (Fr s D Lg) univ
      = ∫ u, (∏ e, s.A D Lg u e) * (∏ p, s.B D Lg u p) * dens D s.δ s.τ u
          ∂(Measure.pi fun _ : Fin s.j => μL L G) := by
    have h := integral_PB (L := L) hK hδ hτS _ mFr
    unfold ZE
    refine h.trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
    beta_reduce
    rw [h50a L hL s hτ u]
    rfl
  rw [← eZ]
  refine main.trans ?_
  have card : (Fintype.card (Sites L) : ℝ) = (L : ℝ) ^ 2 := by
    have : Fintype.card (Sites L) = L * L := by
      show Fintype.card (ZMod L × ZMod L) = L * L
      rw [Fintype.card_prod, ZMod.card]
    rw [this]; push_cast; ring
  rw [card]
  exact mul_le_mul_of_nonneg_left (half_pow_kOf K ha0) (by positivity)

/-- 7b on the box of radius `kOf K a` -/
theorem s7b' (H : GrpOK Lg) (hK : KernelFacts D) (hfc : Continuous D.f) (hH : HeatFacts D d D0)
    (hG : GaussBound D d) (hLog : ∀ g, ‖Lg.Log g‖ ≤ d g) (h50 : S50b D Lg) (h5a : S5a D Lg)
    (h61 : S61 D Lg) : S7b D Lg := by
  obtain ⟨c1, hc1, h⟩ := s7b H hK hfc hH hG hLog h50 h5a h61
  have hρ := Lg.ρ_pos
  refine ⟨min c1 (Lg.ρ / 4), lt_min hc1 (by positivity), fun K p0 hp => ?_⟩
  obtain ⟨N, h'⟩ := h K p0 hp
  refine ⟨N + 2, fun c hc hcc => ?_⟩
  have c_1 : c ≤ c1 := hcc.trans (min_le_left _ _)
  have c_ρ : c ≤ Lg.ρ / 4 := hcc.trans (min_le_right _ _)
  obtain ⟨a1, ha1, h''⟩ := h' c hc c_1
  obtain ⟨a2, ha2, hnum⟩ := num_exists (Lg := Lg) 0 le_rfl K p0 hp c hc c_ρ
  have hlog : Tendsto (fun a : ℝ => Real.log (1 / a)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have ev : ∀ᶠ a : ℝ in 𝓝[>] 0,
      2 * (((K : ℝ) + 10) / Real.log 2) + 3 ≤ Real.log (1 / a) ∧ 1 ≤ Real.log (1 / a) := by
    exact (hlog.eventually_ge_atTop _).and (hlog.eventually_ge_atTop 1)
  obtain ⟨a3, ha3, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ev
  refine ⟨min (min a1 a2) a3, lt_min (lt_min ha1 ha2) ha3, ?_⟩
  intro a ha0 haa L _ hL s hsc hAt hk p hSF
  have hA1 : a < a1 := haa.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hA2 : a < a2 := haa.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hA3 : a < a3 := haa.trans_le (min_le_right _ _)
  obtain ⟨k0, N0⟩ := hnum a ha0 hA2 L s hsc hAt
  obtain ⟨x1, x2⟩ := h3 ⟨ha0, hA3⟩
  have main := h'' a ha0 hA1 L hL s hsc hAt p (kOf K a) hk hSF
  have e : Tt D Lg s p (kOf K a) = loc D s (Fr s D Lg) p (kOf K a) := rfl
  rw [e, T1_eq_abs hK s N0.hτ p _ hk] at main
  refine main.trans ?_
  set ℓ : ℝ := Real.log (1 / a) with hℓ
  have ℓ0 : 0 ≤ ℓ := by linarith
  have s0 : 0 ≤ Real.sqrt s.τ := Real.sqrt_nonneg _
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk2 : (2 * (kOf K a : ℝ) + 1) ≤ ℓ ^ 2 := by
    set A : ℝ := ((K : ℝ) + 10) / Real.log 2 with hA
    have A0 : 0 ≤ A := by positivity
    have x0 : 0 ≤ ((K : ℝ) + 10) * Real.logb 2 (1 / a) := by
      have : Real.logb 2 (1 / a) = ℓ / Real.log 2 := rfl
      rw [this]
      exact mul_nonneg (by positivity) (div_nonneg ℓ0 l2.le)
    have h := (Nat.ceil_lt_add_one x0).le
    have e2 : ((K : ℝ) + 10) * Real.logb 2 (1 / a) = A * ℓ := by
      have : Real.logb 2 (1 / a) = ℓ / Real.log 2 := rfl
      rw [this, hA]; ring
    have h' : (kOf K a : ℝ) ≤ A * ℓ + 1 := by rw [← e2]; exact h
    have h1 : 2 * (kOf K a : ℝ) + 1 ≤ (2 * A + 3) * ℓ := by
      have := mul_nonneg A0 ℓ0
      nlinarith
    refine h1.trans ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right x1 ℓ0
  refine (mul_le_mul_of_nonneg_right hk2 (mul_nonneg (pow_nonneg ℓ0 _) s0)).trans (le_of_eq ?_)
  rw [pow_add]; ring

set_option maxHeartbeats 1600000 in
-- the elaborator's time limit only; the kernel is unaffected
theorem s7d {C C3 : ℝ} (hC : Chart Lg C) (C30 : 0 ≤ C3)
    (h3d : ∀ (a b : ℕ) [NeZero a] [NeZero b] (U : LinkS a b → G) (y : EE a b Lg.𝔤) (z : Curl2.P a b),
      Lg.dist1 (holS U z) < 1 / 4 → ‖Lg.Log (holS U z)‖ ≤ 1 / 100 →
      ‖y (z, 0)‖ ≤ 1 / 100 → ‖y (z + e0, 1)‖ ≤ 1 / 100 → ‖y (z + e1, 0)‖ ≤ 1 / 100 →
      ‖y (z, 1)‖ ≤ 1 / 100 →
      ‖Lg.Log (holS (fun l => U l * Lg.expo (y l)) z) - Lg.Log (holS U z) - curlU Lg U y z‖
        ≤ C3 * (‖Lg.Log (holS U z)‖
                * (‖y (z, 0)‖ + ‖y (z + e0, 1)‖ + ‖y (z + e1, 0)‖ + ‖y (z, 1)‖)
            + (‖y (z, 0)‖ + ‖y (z + e0, 1)‖ + ‖y (z + e1, 0)‖ + ‖y (z, 1)‖) ^ 2))
    (H : GrpOK Lg) (hρ1 : 1 ≤ Lg.ρ)
    (hf : ∀ g, Lg.dist1 g < 1 / 4 → ‖Lg.Log g‖ ≤ 1 / 2 →
      |D.f g - ‖Lg.Log g‖ ^ 2 / Lg.ρ ^ 2| ≤ ‖Lg.Log g‖ ^ 4)
    (hLogd : ∀ g, Lg.dist1 g < 1 / 4 → ‖Lg.Log g‖ ≤ 4 * Lg.dist1 g) : S7d D Lg := by
  have C0 := hC.C_nonneg
  have hρ := Lg.ρ_pos
  set K0 : ℝ := max C (125 * (C3 + 1)) with hK0
  have K00 : 0 ≤ K0 := C0.trans (le_max_left _ _)
  set Cr : ℝ := max (14 * C) (1500 * C3 + 2000) with hCr
  have Cr0 : 0 < Cr := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨Cr, min (Lg.ρ / 4) 1, Cr0, lt_min (by positivity) one_pos, ?_⟩
  intro K p0 hp c hc hc1
  have c_ρ : c ≤ Lg.ρ / 4 := hc1.trans (min_le_left _ _)
  have c_1 : c ≤ 1 := hc1.trans (min_le_right _ _)
  obtain ⟨a0, ha0, hnum⟩ := num_exists (Lg := Lg) K0 K00 K p0 hp c hc c_ρ
  refine ⟨a0, ha0, ?_⟩
  intro a ha haa L _ hL s hsc hAt
  obtain ⟨k, N⟩ := hnum a ha haa L s hsc hAt
  refine ⟨scl_split D Lg s, fun p hSF => ?_⟩
  set M : ℝ := p0 a * Real.sqrt s.τ with hM
  have M0 : 0 ≤ M := mul_nonneg (by linarith [N.hp1]) (Real.sqrt_nonneg _)
  have hM2 : 8 * C * M ≤ 1 := by
    refine le_trans ?_ N.hM2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) M0
  have hM3 : 1000 * (C3 + 1) * M ≤ 1 := by
    have e : 1000 * (C3 + 1) = 8 * (125 * (C3 + 1)) := by ring
    rw [e]
    refine le_trans ?_ N.hM2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) M0
  have p30 : 0 ≤ p0 a ^ 3 * Real.sqrt s.τ :=
    mul_nonneg (pow_nonneg (by linarith [N.hp1]) _) (Real.sqrt_nonneg _)
  refine ⟨fun l hl => ?_, ?_⟩
  · have h := rE_bound (s := s) hC N.hτ N.hp1 N.hκ0 N.hκ1 N.hM1 hM2 l (small_of_SF s hSF l hl)
    refine h.trans ?_
    rw [mul_assoc (14 * C), mul_assoc Cr]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) p30
  · have hc2 : s.c ^ 2 ≤ 1 := by rw [hsc]; exact pow_le_one₀ hc.le c_1
    have h := rP_bound (D := D) (s := s) hC C30 (fun U y z => h3d L L U y z) H hρ1 hf hLogd
      N.hτ N.hτ4 N.hp1 hc2 N.hκ0 N.hκ1 N.hM1 hM3 p hSF
    refine h.trans ?_
    rw [mul_assoc (1500 * C3 + 2000), mul_assoc Cr]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) p30

end

/-! ## the numerical hypotheses hold together -/

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- whatever `c1` and `a0` the statements return, the flat fields on a torus of side `2k+2`,
with `k = kOf K a`, satisfy every hypothesis of 7a, 7b and 7d at once -/
theorem eb7_sat (Lg : LieData G) (K : ℕ) (c1 : ℝ) (hc1 : 0 < c1) (a0 : ℝ → ℝ)
    (ha0 : ∀ c, 0 < c → c ≤ c1 → 0 < a0 c) :
    ∃ (p0 : ℝ → ℝ) (c a : ℝ) (L : ℕ) (_ : NeZero L) (s : Step G L),
      P0 p0 ∧ 0 < c ∧ c ≤ c1 ∧ 0 < a ∧ a < a0 c ∧ 2 ≤ L ∧ 2 * kOf K a + 1 < L ∧ s.c = c ∧
      s.At K a ∧ (∀ p, s.SF Lg (s.m + 2) (p0 a * Real.sqrt s.τ) p) := by
  have h0 := ha0 c1 hc1 le_rfl
  set a : ℝ := min (a0 c1 / 2) (1 / 4) with had
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have haa : a < a0 c1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set s : Step G (2 * kOf K a + 2) := ⟨fun _ => 1, fun _ => 1, c1, a, jOf K a, mOf a⟩ with hs
  have d1 : Lg.dist1 (1 : G) < 1 / 4 := by rw [Lg.dist1_one]; norm_num
  refine ⟨fun _ => 1, c1, a, 2 * kOf K a + 2, inferInstance, s, ⟨⟨0, ?_⟩, ?_⟩, hc1, le_rfl, ha,
    haa, by omega, by omega, rfl, ⟨Or.inl rfl, rfl, rfl⟩, fun p => ?_⟩
  · exact Eventually.of_forall fun _ => by simp
  · exact Eventually.of_forall fun _ => le_rfl
  · intro e _ l _
    have hθ : s.θ Lg l = 0 := by
      show Lg.Log ((1 : G)⁻¹ * 1) = 0
      rw [inv_one, one_mul, Lg.Log_one]
    have hM : (0 : ℝ) ≤ 1 * Real.sqrt s.τ := by positivity
    have hu : Lg.dist1 ((s.U l)⁻¹ * s.U' l) < 1 / 4 := by
      show Lg.dist1 ((1 : G)⁻¹ * 1) < 1 / 4
      rw [inv_one, one_mul]; exact d1
    refine ⟨hu, by rw [hθ, norm_zero]; exact hM, fun q _ => ?_⟩
    have hq : holS s.U q = 1 := by
      show holS (fun _ : Link (2 * kOf K a + 2) => (1 : G)) q = 1
      simp [holS]
    have hF : s.F Lg q = 0 := by
      show Lg.Log (holS s.U q) = 0
      rw [hq, Lg.Log_one]
    exact ⟨by rw [hq]; exact d1, by rw [hF, norm_zero]; exact hM⟩

end

end UVLean.Eb
