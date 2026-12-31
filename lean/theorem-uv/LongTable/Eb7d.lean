/- Job Eb7, part 4: the local terms `𝒯_p`, `𝒯¹` and the estimate 7b. No `sorry`. -/
import LongTable.Eb7c

open Finset Filter Topology UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 MeasureTheory UVLean.Cluster
  UVLean.Signed
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G} {d : G → ℝ} {D0 : ℕ}
variable {L : ℕ} [NeZero L]

/-- the radius of the boxes, `k = ⌈(K+10) log₂(1/a)⌉` -/
noncomputable def kOf (K : ℕ) (a : ℝ) : ℕ := ⌈((K : ℝ) + 10) * Real.logb 2 (1 / a)⌉₊

open Classical in
/-- the local term of the family `F` on the box of radius `k` around `p` -/
noncomputable def loc (D : Gauge G) (s : Step G L) (F : Sites L → (Link L → (Fin s.j → G)) → ℝ)
    (p : Sites L) (k : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, TE (fun _ : Link L => br1 D s.δ s.τ s.j) F p (boxP p k) t

/-- `𝒯_p` -/
noncomputable def Tt (D : Gauge G) (Lg : LieData G) (s : Step G L) (p : Sites L) (k : ℕ) : ℝ :=
  loc D s (Fr s D Lg) p k

/-- `𝒯¹` -/
noncomputable def T1 (D : Gauge G) (Lg : LieData G) (s : Step G L) (p : Sites L) (k : ℕ) : ℝ :=
  loc D s (Fu (flat s) Lg) p k

open Classical in
/-- two small families that are close in `L²` have close local terms -/
theorem loc_change {I P : Type} [Fintype I] [Fintype P] {α : I → Type} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (ℓ : P → Finset I)
    {f f' : P → (∀ i, α i) → ℝ} {u e : ℝ} (hG : Geom ℓ) (hf : LinkFam μ ℓ f u)
    (hf' : LinkFam μ ℓ f' u) (hu : u ≤ 1 / 2 ^ 14) (e0' : 0 ≤ e)
    (hi : ∀ p, Integrable (fun x => (f p x - f' p x) ^ 2) (Measure.pi μ))
    (hn : ∀ p, ∫ x, (f p x - f' p x) ^ 2 ∂(Measure.pi μ) ≤ e ^ 2) {p : P} {S : Finset P}
    (hp : p ∈ S) :
    |(∫ t in (0 : ℝ)..1, TE μ f p S t) - ∫ t in (0 : ℝ)..1, TE μ f' p S t| ≤ 50 * e := by
  rw [← intervalIntegral.integral_sub (TE_intble μ ℓ hG hf hu hp) (TE_intble μ ℓ hG hf' hu hp)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 50 * e) (f := fun s => TE μ f p S s - TE μ f' p S s) fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs]
      exact TE_change μ ℓ hG hf hf' hu e0' hi hn hs.1.le hs.2 hp
  simpa using this

theorem restr_diff {P X : Type*} [DecidableEq P] [MeasurableSpace X] {ν : Measure X} (B : Finset P)
    (f f' : P → X → ℝ) {e : ℝ}
    (hi : ∀ q ∈ B, Integrable (fun x => (f q x - f' q x) ^ 2) ν)
    (hn : ∀ q ∈ B, ∫ x, (f q x - f' q x) ^ 2 ∂ν ≤ e ^ 2) :
    (∀ q, Integrable (fun x => (restr B f q x - restr B f' q x) ^ 2) ν) ∧
      ∀ q, ∫ x, (restr B f q x - restr B f' q x) ^ 2 ∂ν ≤ e ^ 2 := by
  refine ⟨fun q => ?_, fun q => ?_⟩
  · unfold restr
    split_ifs with h
    · exact hi q h
    · simp
  · unfold restr
    split_ifs with h
    · exact hn q h
    · simp [sq_nonneg]

/-- gauge invariance of the local term of `f^U` -/
theorem loc_gauge (H : GrpOK Lg) (hK : KernelFacts D) (s : Step G L) (hτ : 0 < s.τ)
    (h : Sites L → G) (p : Sites L) (k : ℕ) :
    loc D s (Fu { s with U := gactS h s.U } Lg) p k = loc D s (Fu s Lg) p k := by
  have hδ : 0 < s.δ := by unfold Step.δ; positivity
  have hτS : s.τ = (s.j + 1 : ℕ) * s.δ := by unfold Step.δ; field_simp
  have := br1_prob hK hδ s.j hτS
  unfold loc
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact TE_mp (fun _ : Link L => br1 D s.δ s.τ s.j) (cj h) (mp_cj hK hδ hτS h)
    (fun q => meas_Fu (Lg := Lg) { s with U := gactS h s.U } q)
    (fun q x => Fu_cov H s h q x) p _ t

/-- the small-field condition bounds the holonomy -/
theorem hol_of_SF (H : GrpOK Lg) (s : Step G L) {R : ℕ} {M : ℝ} {q : Sites L} (h : s.SF Lg R M q) :
    Lg.dist1 (holS s.U q) ≤ M := by
  have hl : ((q, 0) : Link L) ∈ linksOf (a := L) (b := L) q := by simp [linksOf]
  have hb : ((q, 0) : Link L) ∈ Ball (a := L) (b := L) ((q, 0) : Link L) R :=
    ball_mono _ (Nat.zero_le R) (by simp [Ball])
  have h1 := (h _ hl _ hb).2.2 q (mem_plaqOf_of _ _ hl)
  have h2 : Lg.expo (Lg.Log (holS s.U q)) = holS s.U q := Lg.expo_Log _ h1.1
  have h3 := H.exp (Lg.Log (holS s.U q))
  rw [h2] at h3
  exact h3.trans h1.2

set_option maxHeartbeats 1600000 in
/-- **7b** `|𝒯_p − 𝒯¹| ≤ (2k+1) polylog √τ` when (SF) holds in the box with its margin -/
theorem s7b (H : GrpOK Lg) (hK : KernelFacts D) (hfc : Continuous D.f) (hH : HeatFacts D d D0)
    (hG : GaussBound D d) (hLog : ∀ g, ‖Lg.Log g‖ ≤ d g) (h50 : S50b D Lg) (h5a : S5a D Lg)
    (h61 : S61 D Lg) :
    ∃ c1 : ℝ, 0 < c1 ∧ ∀ (K : ℕ) (p0 : ℝ → ℝ), P0 p0 → ∃ N : ℕ,
      ∀ c, 0 < c → c ≤ c1 → ∃ a0 > 0, ∀ a, 0 < a → a < a0 →
      ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ s : Step G L, s.c = c → s.At K a →
      ∀ (p : Sites L) (k : ℕ), 2 * k + 1 < L →
        (∀ q ∈ boxP p k, s.SF Lg (s.m + 2) (p0 a * Real.sqrt s.τ) q) →
        |Tt D Lg s p k - T1 D Lg s p k|
          ≤ (2 * k + 1) * (Real.log (1 / a) ^ N * Real.sqrt s.τ) := by
  obtain ⟨C1, c61, hC1, hc61, h61'⟩ := h61
  obtain ⟨C5, hC5, h5⟩ := h5a
  obtain ⟨Cf, hCf, hf⟩ := flat_sq (Lg := Lg) H hK hH hG hLog
  have hρ := Lg.ρ_pos
  set c2 : ℝ := 1 / (2 ^ 15 * (C1 + C5 + 1)) with hc2
  have hc20 : 0 < c2 := by positivity
  refine ⟨min (min c61 (Lg.ρ / 4)) (min c2 1),
    lt_min (lt_min hc61 (by positivity)) (lt_min hc20 one_pos), ?_⟩
  intro K p0 hp
  obtain ⟨⟨d0, hpoly⟩, hp1⟩ := id hp
  obtain ⟨N1, h61''⟩ := h61' K p0 hp
  refine ⟨max N1 d0 + 1, fun c hc hc1 => ?_⟩
  have c_61 : c ≤ c61 := hc1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have c_ρ : c ≤ Lg.ρ / 4 := hc1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have c_2 : c ≤ c2 := hc1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have c_1 : c ≤ 1 := hc1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have small : ∀ C, 0 ≤ C → C ≤ C1 + C5 → C * c ^ 2 ≤ 1 / 2 ^ 15 := by
    intro C C0 hC
    have h1 : c ^ 2 ≤ c := by nlinarith
    have h2 : C * c ^ 2 ≤ (C1 + C5 + 1) * c2 :=
      mul_le_mul (by linarith) (h1.trans c_2) (sq_nonneg _) (by positivity)
    refine h2.trans (le_of_eq ?_)
    rw [hc2]; field_simp
  obtain ⟨a1, ha1, hnum⟩ := num_exists (Lg := Lg) 0 le_rfl K p0 hp c hc c_ρ
  obtain ⟨a2, ha2, h2⟩ := h61'' c hc c_61
  have hlog : Tendsto (fun a : ℝ => Real.log (1 / a)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have ev : ∀ᶠ a : ℝ in 𝓝[>] 0, 50 + 4 * Cf ≤ Real.log (1 / a)
      ∧ |p0 a| ≤ Real.log (1 / a) ^ d0
      ∧ Real.log (1 / a) ^ N1 * Real.sqrt a ≤ 1 / 2 ^ 15 := by
    have e1 := hlog.eventually_ge_atTop (50 + 4 * Cf)
    have e4 := (log_pow_sqrt N1).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 ^ 15 by positivity))
    filter_upwards [e1, hpoly, e4] with a x1 x2 x3
    exact ⟨x1, x2, x3⟩
  obtain ⟨a3, ha3, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ev
  refine ⟨min (min a1 a2) a3, lt_min (lt_min ha1 ha2) ha3, ?_⟩
  intro a ha0 haa L _ hL s hsc hAt p k hk hSF
  have hA1 : a < a1 := haa.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hA2 : a < a2 := haa.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hA3 : a < a3 := haa.trans_le (min_le_right _ _)
  obtain ⟨k0, N⟩ := hnum a ha0 hA1 L s hsc hAt
  obtain ⟨hℓ, hpa, hsm⟩ := h3 ⟨ha0, hA3⟩
  set ℓ : ℝ := Real.log (1 / a) with hℓd
  have hτ : 0 < s.τ := N.hτ
  have hj1 : 1 ≤ s.j := by have := N.hj; omega
  have hδ : 0 < s.δ := by unfold Step.δ; positivity
  have hτS : s.τ = (s.j + 1 : ℕ) * s.δ := by unfold Step.δ; field_simp
  have := br1_prob hK hδ s.j hτS
  set μ : Link L → Measure (Fin s.j → G) := fun _ => br1 D s.δ s.τ s.j with hμ
  have : ∀ i, IsProbabilityMeasure (μ i) := fun _ => this
  have hPB : PB D s.δ s.τ s.j L = Measure.pi μ := rfl
  set B := boxP p k with hB
  have hpB : p ∈ B := self_mem_boxP p k
  have ℓ1 : 1 ≤ ℓ := by linarith
  have ℓ0 : 0 ≤ ℓ := by linarith
  have hsq : Real.sqrt s.τ ≤ Real.sqrt a := Real.sqrt_le_sqrt N.hτa
  have s0 : 0 ≤ Real.sqrt s.τ := Real.sqrt_nonneg _
  set e61 : ℝ := ℓ ^ N1 * Real.sqrt s.τ with he61
  have e610 : 0 ≤ e61 := mul_nonneg (pow_nonneg ℓ0 _) s0
  have e61s : e61 ≤ 1 / 2 ^ 15 :=
    (mul_le_mul_of_nonneg_left hsq (pow_nonneg ℓ0 _)).trans hsm
  set M : ℝ := p0 a * Real.sqrt s.τ with hM
  have M0 : 0 ≤ M := mul_nonneg (by linarith [N.hp1]) s0
  set t : ℝ := (2 * k + 1) * M with ht
  have t0 : 0 ≤ t := mul_nonneg (by positivity) M0
  set sg : Step G L := { s with U := gactS (axg s.U p k) s.U } with hsg
  -- second moments
  have m1 : ∀ q ∈ B, Integrable (fun x => Fu s Lg q x ^ 2) (Measure.pi μ) ∧
      ∫ x, Fu s Lg q x ^ 2 ∂(Measure.pi μ) ≤ (C1 * c ^ 2) ^ 2 ∧
      Integrable (fun x => (Fr s D Lg q x - Fu s Lg q x) ^ 2) (Measure.pi μ) ∧
      ∫ x, (Fr s D Lg q x - Fu s Lg q x) ^ 2 ∂(Measure.pi μ) ≤ e61 ^ 2 := by
    intro q hq
    obtain ⟨M1, M2⟩ := h2 a ha0 hA2 L hL s hsc hAt q (hSF q hq)
    have A := sq_PB (L := L) s hK hτ (meas_Fu (Lg := Lg) s q) M1
    have B' := sq_PB (L := L) s hK hτ
      ((meas_Fr (Lg := Lg) s hK hfc hτ q).sub (meas_Fu (Lg := Lg) s q)) M2
    exact ⟨A.1, A.2, B'.1, B'.2⟩
  have m5 : ∀ (s' : Step G L), s'.c = c → s'.τ = s.τ → s'.j = s.j → ∀ q,
      s'.Mom D (fun u => s'.fU Lg u q ^ 2) ((C5 * c ^ 2) ^ 2) := by
    intro s' h1 h2' h3' q
    have := h5 L hL s' (by rw [h1]; exact hc)
      (by unfold Step.κ; rw [h1]; have := N.hκ1; unfold Step.κ at this; rwa [hsc] at this)
      (by rw [h2']; exact hτ) (by rw [h2']; exact N.hτ4) (by rw [h3']; exact hj1) q
    rwa [h1] at this
  have u15 : (C5 * c ^ 2) ≤ 1 / 2 ^ 15 := small C5 hC5.le (by linarith)
  have u15' : (C1 * c ^ 2) ≤ 1 / 2 ^ 15 := small C1 hC1.le (by linarith)
  have u14 : (1 : ℝ) / 2 ^ 14 ≤ 1 / 2 ^ 14 := le_rfl
  have u0 : (0 : ℝ) ≤ 1 / 2 ^ 14 := by positivity
  have fam_fu : ∀ (s' : Step G L) (hc' : s'.c = c) (hτ' : s'.τ = s.τ) (hj' : s'.j = s.j)
      (F : Sites L → (Link L → (Fin s.j → G)) → ℝ), (∀ q, Measurable (F q)) →
      (∀ q, DependsOn (F q) (linksOf (a := L) (b := L) q)) →
      (∀ q, Integrable (fun x => F q x ^ 2) (Measure.pi μ)) →
      (∀ q, ∫ x, F q x ^ 2 ∂(Measure.pi μ) ≤ (C5 * c ^ 2) ^ 2) →
      LinkFam μ (linksOf (a := L) (b := L)) (restr B F) (1 / 2 ^ 14) := by
    intro s' _ _ _ F hm hd hi hn
    refine fam_restr (s := s) μ B u0 hm hd (fun q _ => hi q) fun q _ => (hn q).trans ?_
    exact pow_le_pow_left₀ (mul_nonneg hC5.le (sq_nonneg _)) (u15.trans (by norm_num)) 2
  have m5s := fun q => sq_PB (L := L) s hK hτ (meas_Fu (Lg := Lg) s q) (m5 s hsc rfl rfl q)
  have m5g := fun q => sq_PB (L := L) sg hK hτ (meas_Fu (Lg := Lg) sg q) (m5 sg hsc rfl rfl q)
  have m5f := fun q => sq_PB (L := L) (flat s) hK hτ (meas_Fu (Lg := Lg) (flat s) q)
    (m5 (flat s) hsc rfl rfl q)
  have Fs := fam_fu s hsc rfl rfl (Fu s Lg) (fun q => meas_Fu s q) (fun q => dep_Fu s h50 q)
    (fun q => (m5s q).1) (fun q => (m5s q).2)
  have Fg := fam_fu sg hsc rfl rfl (Fu sg Lg) (fun q => meas_Fu sg q) (fun q => dep_Fu sg h50 q)
    (fun q => (m5g q).1) (fun q => (m5g q).2)
  have Ff := fam_fu (flat s) hsc rfl rfl (Fu (flat s) Lg) (fun q => meas_Fu (flat s) q)
    (fun q => dep_Fu (flat s) h50 q) (fun q => (m5f q).1) (fun q => (m5f q).2)
  have Fr' : LinkFam μ (linksOf (a := L) (b := L)) (restr B (Fr s D Lg)) (1 / 2 ^ 14) := by
    have key : ∀ q ∈ B, Integrable (fun x => Fr s D Lg q x ^ 2) (Measure.pi μ) ∧
        ∫ x, Fr s D Lg q x ^ 2 ∂(Measure.pi μ) ≤ (1 / 2 ^ 14) ^ 2 := by
      intro q hq
      obtain ⟨A1, A2, B1, B2⟩ := m1 q hq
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
    exact fam_restr (s := s) μ B u0 (fun q => meas_Fr s hK hfc hτ q) (fun q => dep_Fr s h50 q)
      (fun q hq => (key q hq).1) (fun q hq => (key q hq).2)
  have congr_loc : ∀ F : Sites L → (Link L → (Fin s.j → G)) → ℝ,
      loc D s F p k = ∫ t in (0 : ℝ)..1, TE μ (restr B F) p B t := by
    intro F
    unfold loc
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact TE_congr μ hpB (fun q hq => by funext x; simp [restr, hq]) t
  -- first change: `f → f^U`
  have d1 : |loc D s (Fr s D Lg) p k - loc D s (Fu s Lg) p k| ≤ 50 * e61 := by
    rw [congr_loc, congr_loc]
    have dd := restr_diff (ν := Measure.pi μ) B (Fr s D Lg) (Fu s Lg) (e := e61)
      (fun q hq => (m1 q hq).2.2.1) (fun q hq => (m1 q hq).2.2.2)
    exact loc_change μ _ geom_torus Fr' Fs u14 e610 dd.1 dd.2 hpB
  -- second change: in the gauge, `f^U → f^1`
  have d2 : |loc D s (Fu sg Lg) p k - loc D s (Fu (flat s) Lg) p k|
      ≤ 50 * (Cf * s.κ Lg * t) := by
    have hax := box_axial s.U p k H hk M0 (fun q hq => hol_of_SF H s (hSF q hq))
    have fs : ∀ q ∈ B, Integrable (fun x => (Fu sg Lg q x - Fu (flat s) Lg q x) ^ 2) (Measure.pi μ) ∧
        ∫ x, (Fu sg Lg q x - Fu (flat s) Lg q x) ^ 2 ∂(Measure.pi μ) ≤ (Cf * s.κ Lg * t) ^ 2 := by
      intro q hq
      exact hf L sg hτ N.hτ4 hj1 q t t0 (fun l hl => hax q hq l hl)
    have e0' : 0 ≤ Cf * s.κ Lg * t := mul_nonneg (mul_nonneg hCf.le N.hκ0) t0
    have c1' : loc D s (Fu sg Lg) p k
        = ∫ t in (0 : ℝ)..1, TE μ (restr B (Fu sg Lg)) p B t := congr_loc _
    have c2' : loc D s (Fu (flat s) Lg) p k
        = ∫ t in (0 : ℝ)..1, TE μ (restr B (Fu (flat s) Lg)) p B t := congr_loc _
    rw [c1', c2']
    have dd := restr_diff (ν := Measure.pi μ) B (Fu sg Lg) (Fu (flat s) Lg)
      (e := Cf * s.κ Lg * t) (fun q hq => (fs q hq).1) (fun q hq => (fs q hq).2)
    exact loc_change μ _ geom_torus Fg Ff u14 e0' dd.1 dd.2 hpB
  rw [loc_gauge H hK s hτ (axg s.U p k) p k] at d2
  have tri : |Tt D Lg s p k - T1 D Lg s p k| ≤ 50 * e61 + 50 * (Cf * s.κ Lg * t) := by
    have := abs_sub_le (loc D s (Fr s D Lg) p k) (loc D s (Fu s Lg) p k)
      (loc D s (Fu (flat s) Lg) p k)
    exact this.trans (add_le_add d1 d2)
  refine tri.trans ?_
  set N2 := max N1 d0 with hN2
  have P1 : ℓ ^ N1 ≤ ℓ ^ N2 := pow_le_pow_right₀ ℓ1 (le_max_left _ _)
  have P2 : p0 a ≤ ℓ ^ N2 :=
    (le_abs_self _).trans (hpa.trans (pow_le_pow_right₀ ℓ1 (le_max_right _ _)))
  have k1 : (1 : ℝ) ≤ 2 * k + 1 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
  set Q : ℝ := ℓ ^ N2 * Real.sqrt s.τ with hQ
  have Q0 : 0 ≤ Q := mul_nonneg (pow_nonneg ℓ0 _) s0
  have b1 : e61 ≤ (2 * k + 1) * Q := by
    refine (mul_le_mul_of_nonneg_right P1 s0).trans ?_
    exact le_mul_of_one_le_left Q0 k1
  have b2 : t ≤ (2 * k + 1) * Q :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right P2 s0) (by positivity)
  have b3 : Cf * s.κ Lg * t ≤ Cf * (1 / 16) * ((2 * k + 1) * Q) :=
    mul_le_mul (mul_le_mul_of_nonneg_left N.hκ1 hCf.le) b2 t0 (by positivity)
  have kQ : 0 ≤ (2 * k + 1) * Q := mul_nonneg (by positivity) Q0
  have fin : (50 + 4 * Cf) * ((2 * k + 1) * Q) ≤ ℓ * ((2 * k + 1) * Q) :=
    mul_le_mul_of_nonneg_right hℓ kQ
  have e : (2 * (k : ℝ) + 1) * (ℓ ^ (N2 + 1) * Real.sqrt s.τ) = ℓ * ((2 * k + 1) * Q) := by
    rw [hQ, pow_succ]; ring
  rw [e]
  refine le_trans ?_ fin
  have := mul_nonneg hCf.le kQ
  nlinarith [b1, b3]

end
end UVLean.Eb
