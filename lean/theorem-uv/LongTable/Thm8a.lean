/- Theorem 8a: `S, Sc, Lev1, Tgood ⟹ PartH'`. -/
import LongTable.Env8a
import LongTable.Pointwise

open MeasureTheory Set Filter Topology UVLean.Poly

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section M
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

/-- The constant `γ(λ₀, j)`: it depends on `(c, l₀, j)` and the choices only, not on the torus. -/
noncomputable def gam (ch : Choice2 Lg) (c l0 : ℝ) (j : ℕ) : ℝ :=
  -(((iterD Lg ch (tau c l0 j) (ch.dat1 false l0 j) (ch.c1 false l0 j) (Params.kk (tau c l0 j) - 1)).2 -
      (iterD Lg ch (tau c l0 j) (ch.dat1 true l0 j) (ch.c1 true l0 j) (Params.kk (tau c l0 j) - 1)).2 +
      ((iterD Lg ch (tau c l0 j) (ch.dat1 false l0 j) (ch.c1 false l0 j) (Params.kk (tau c l0 j) - 1)).1.d.ω (fun _ => 1) -
       (iterD Lg ch (tau c l0 j) (ch.dat1 true l0 j) (ch.c1 true l0 j) (Params.kk (tau c l0 j) - 1)).1.d.ω (fun _ => 1))) *
    ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (3 * (Params.r1 (tau c l0 j) + (Params.kk (tau c l0 j) - 1) * Params.rr (tau c l0 j)))))

theorem cells_real_eq {c l0 : ℝ} {L₀ M₀ j : ℕ} {θ : Bool} {tl : Chain.Tail} (hd : Chain.Head tl)
    (hT : TailFor2 (tau c l0 j) tl) (hH : HeadFor c l0 L₀ M₀ j θ hd) (hk : 1 ≤ Params.kk (tau c l0 j)) :
    (cells (tl.m (Params.kk (tau c l0 j) - 1)) : ℝ) =
      (2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (3 * (Params.r1 (tau c l0 j) + (Params.kk (tau c l0 j) - 1) * Params.rr (tau c l0 j))) *
        ((L₀ : ℝ) ^ 2 * M₀) := by
  have h := cells_final hd hT hH hk
  have h' := congrArg (fun n : ℕ => (n : ℝ)) h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  exact h'


theorem tau_pos' {c l0 : ℝ} (hc : 0 < c) (hl : 1 ≤ l0) (j : ℕ) : 0 < tau c l0 j := by
  unfold tau
  have : 0 < Real.sqrt l0 := Real.sqrt_pos.2 (by linarith)
  positivity

theorem collect (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (K : ℕ)
    (hK6 : 6 ≤ K) (hSL : SLmod8 D K) (c : ℝ) (hc : 0 < c) (ch : Choice2 Lg)
    (hs : ∀ l0 j μ, 0 < ch.s l0 j μ) (hE : EnvOK ch.E) (hSS : S Lg K ch) (hSc : Sc Lg ch)
    (hL1 : Lev1Data Lg c ch) (hM1 : Lev1Meas Lg D hK hP K c ch) (hTg : Tgood2 Lg D hK hP K c ch)
    (L₀ M₀ : ℕ) (hL : 0 < L₀) (hM : 0 < M₀) (hLe : Even L₀) (hMe : Even M₀) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∃ Ctot : ℝ, ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < A₀ →
      |(Real.log (Zfun D (lam l0 j) (2 ^ j * L₀) (M₀ * c / Real.sqrt l0)) -
          Real.log (Zfun D (lam l0 (j + 1)) (2 ^ (j + 1) * L₀) (M₀ * c / Real.sqrt l0))) -
        gam Lg ch c l0 j * ((L₀ : ℝ) ^ 2 * M₀)| ≤ Ctot * (tau c l0 j) ^ ((n1 : ℝ) / 2) := by
  obtain ⟨PS, hPS, aS, haS, hSS'⟩ := hSS
  obtain ⟨Pc, hPc, ac, hac, hSc'⟩ := hSc
  obtain ⟨P1, hP1, a1, ha1, hL1'⟩ := hL1
  have hnn : (0 : ℝ) < nn := by norm_num [nn, eps, n1]
  set t : ℝ := (nn : ℝ) / (2 * ((kmax : ℝ) + 6)) with htdef
  have hkm : (0 : ℝ) ≤ kmax := Nat.cast_nonneg _
  have ht : 0 < t := by positivity
  have htK : t * ((kmax : ℝ) + 6) ≤ (nn : ℝ) / 2 := by
    rw [htdef]; field_simp; exact le_refl _
  obtain ⟨at_, hat, htail⟩ := tail_exists L₀ M₀ hL hM c hc
  obtain ⟨an, han, hnu⟩ := nuZero_facts D hK hP hC K hSL L₀ M₀ hL hM c hc
  obtain ⟨am, ham, hmeas⟩ := hM1 L₀ M₀ hL hM hLe hMe
  obtain ⟨aT, haT, htg⟩ := hTg L₀ M₀ hL hM hLe hMe
  obtain ⟨ah, hah, hhyp⟩ := hyp_chain Lg PS hPS
  obtain ⟨aE, haE, henv⟩ := env_bounds hE ht
  obtain ⟨aPc, haPc, hPcb⟩ := polylog_exists_a0 hPc ht
  obtain ⟨aP1, haP1, hP1b⟩ := polylog_exists_a0 hP1 ht
  refine ⟨min aS (min ac (min a1 (min at_ (min an (min am (min aT (min ah (min aE (min aPc (min aP1 (1 / 2))))))))))),
    by simp only [lt_min_iff]; exact ⟨haS, hac, ha1, hat, han, ham, haT, hah, haE, haPc, haP1, by norm_num⟩,
    ((2 * (kmax : ℝ) + 10) + 123 * (1 + 2 ^ 704) * (((L₀ : ℝ) ^ 2 * M₀) * (2 * c) ^ 3)), ?_⟩
  intro l0 hl j hτ
  simp only [lt_min_iff] at hτ
  obtain ⟨hτS, hτc, hτ1, hτt, hτn, hτm, hτT, hτh, hτE, hτPc, hτP1, hτhalf⟩ := hτ
  have hl1 : 1 ≤ l0 := hl.1
  have ha0 := tau_pos' hc hl1 j
  set a := tau c l0 j with hadef
  have ha1' : a < 1 := by linarith
  have haK : a ^ K ≤ 1 / 2 := by
    calc a ^ K ≤ a ^ 1 := pow_le_pow_of_le_one ha0.le ha1'.le (by omega)
      _ = a := pow_one a
      _ ≤ 1 / 2 := hτhalf.le
  obtain ⟨tl, hdI, hdII, hT, hHI, hHII, hsides, hcells⟩ := htail l0 hl j hτt
  have hvI := hnu l0 hl j hτn false tl hdI hHI
  have hvII := hnu l0 hl j hτn true tl hdII hHII
  obtain ⟨hLd, hnear⟩ := hL1' l0 hl j hτ1
  obtain ⟨hx1, hη1⟩ := hLd false
  obtain ⟨hy1, hη1'⟩ := hLd true
  have envb := henv a ha0 hτE
  have hkk1 : 1 ≤ Params.kk a := (Params.kk_spec ha0 ha1').1.1
  have hkkm : Params.kk a ≤ kmax := Params.kk_le_kmax ha0 ha1'
  have hp1 : ∀ i, 1 ≤ i → i ≤ Params.kk a → 1 ≤ ch.E.p i a :=
    fun i _ hi => (envb i (le_trans hi hkkm)).2.2
  have hSa : StepAt Lg K ch PS a := hSS' a ha0 hτS
  have hchI := hhyp a ha0 hτh K ch hSa hp1 _ (ch.c1 false l0 j) hx1 hη1
  have hchII := hhyp a ha0 hτh K ch hSa hp1 _ (ch.c1 true l0 j) hy1 hη1'
  have h1I := hmeas l0 hl j hτm false tl hdI hT hHI
  have h1II := hmeas l0 hl j hτm true tl hdII hT hHII
  have tgI := htg l0 hl j hτT false tl hdI hT hHI
  have tgII := htg l0 hl j hτT true tl hdII hT hHII
  have hScA := hSc' a ha0 hτc
  have hζ1 := near_nonneg Lg hnear
  have hpk : 1 ≤ ch.E.p (Params.kk a) a := hp1 _ hkk1 le_rfl
  obtain ⟨x, y, cI, cII, hInx, hxeq, hyeq, hcIeq, hcIIeq, hbound⟩ :=
    pointwise Lg D hK hP K L₀ M₀ c l0 j ch (hs l0 j) (Pc a) hdI hdII hT hHI hHII ha0 ha1' haK PS hSa hcells hsides
      hchI hchII h1I h1II _ hζ1 hnear hScA hpk tgI tgII hvI hvII
  -- the cells identity
  have hcr := cells_real_eq hdI hT hHI hkk1
  have hcle := cells_real_le hdI hT hHI hc hl1 ha0 ha1'
  have hcells0 : (0 : ℝ) ≤ cells (tl.m (Params.kk a - 1)) := Nat.cast_nonneg _
  -- the bound on the error term
  have hxR : x.R = ch.E.R (Params.kk a) a := hInx.2.1
  have hxp : x.p = ch.E.p (Params.kk a) a := hInx.2.2.1
  have hb := envb (Params.kk a) hkkm
  have hζle : P1 a / (Params.N1 a : ℝ) + 4 * (Params.N1 a : ℝ) ^ 702 * Real.sqrt a ≤
      |P1 a| / (Params.N1 a : ℝ) + 4 * (Params.N1 a : ℝ) ^ 702 * Real.sqrt a := by
    have : P1 a / (Params.N1 a : ℝ) ≤ |P1 a| / (Params.N1 a : ℝ) :=
      div_le_div_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
    linarith
  have hN1a := Params.N1_ge ha0 ha1'
  have hN1b := Params.N1_le ha0 ha1'
  have hT2 := Params.T2_bound (a := a) (t := t) ha0 ha1' ht kmax htK (R := x.R)
    (p := ch.E.p (Params.kk a) a) (Pc := Pc a) (P1 := P1 a)
    (ζ1 := P1 a / (Params.N1 a : ℝ) + 4 * (Params.N1 a : ℝ) ^ 702 * Real.sqrt a) (N1v := (Params.N1 a : ℝ))
    (Cc := (cells (tl.m (Params.kk a - 1)) : ℝ)) (W := (L₀ : ℝ) ^ 2 * M₀) (c := c)
    (n := Params.kk a - 1) (by omega) (Nat.cast_nonneg _) (by rw [hxR]; simpa using hb.1) (by linarith [hpk])
    ((le_abs_self _).trans hb.2.1)
    (hPcb a ha0 hτPc) (hP1b a ha0 hτP1) hN1a hN1b hζ1 hζle hcells0 hcle (by positivity) hc
  subst hxeq hyeq hcIeq hcIIeq
  have hne : (Real.log (Zfun D (lam l0 j) (2 ^ j * L₀) (M₀ * c / Real.sqrt l0)) -
          Real.log (Zfun D (lam l0 (j + 1)) (2 ^ (j + 1) * L₀) (M₀ * c / Real.sqrt l0))) -
        gam Lg ch c l0 j * ((L₀ : ℝ) ^ 2 * M₀) =
      (Real.log (Zfun D (lam l0 j) (2 ^ j * L₀) (M₀ * c / Real.sqrt l0)) -
          Real.log (Zfun D (lam l0 (j + 1)) (2 ^ (j + 1) * L₀) (M₀ * c / Real.sqrt l0))) +
        (((iterD Lg ch a (ch.dat1 false l0 j) (ch.c1 false l0 j) (Params.kk a - 1)).2 -
          (iterD Lg ch a (ch.dat1 true l0 j) (ch.c1 true l0 j) (Params.kk a - 1)).2 +
          ((iterD Lg ch a (ch.dat1 false l0 j) (ch.c1 false l0 j) (Params.kk a - 1)).1.d.ω (fun _ => 1) -
           (iterD Lg ch a (ch.dat1 true l0 j) (ch.c1 true l0 j) (Params.kk a - 1)).1.d.ω (fun _ => 1))) *
          (cells (tl.m (Params.kk a - 1)) : ℝ)) := by
    unfold gam
    rw [hcr]; ring
  rw [hne]
  refine hbound.trans ?_
  have hakn : a ^ K ≤ a ^ ((n1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge ha0 ha1'.le
    have : (6 : ℝ) ≤ K := by exact_mod_cast hK6
    norm_num [n1]; linarith
  have hnk : ((Params.kk a - 1 : ℕ) : ℝ) ≤ kmax := by exact_mod_cast (by omega : Params.kk a - 1 ≤ kmax)
  have hapow : 0 ≤ a ^ K := by positivity
  have hT1 : 2 * ((3 + ((Params.kk a - 1 : ℕ) : ℝ)) * a ^ K) + 2 * a ^ K + 2 * a ^ K ≤
      (2 * (kmax : ℝ) + 10) * a ^ ((n1 : ℝ) / 2) := by
    have h1 : 2 * ((3 + ((Params.kk a - 1 : ℕ) : ℝ)) * a ^ K) + 2 * a ^ K + 2 * a ^ K =
        (2 * ((Params.kk a - 1 : ℕ) : ℝ) + 10) * a ^ K := by ring
    rw [h1]
    calc (2 * ((Params.kk a - 1 : ℕ) : ℝ) + 10) * a ^ K ≤ (2 * (kmax : ℝ) + 10) * a ^ K :=
          mul_le_mul_of_nonneg_right (by linarith) hapow
      _ ≤ (2 * (kmax : ℝ) + 10) * a ^ ((n1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hakn (by positivity)
  linarith

/-- Theorem 8a hypothesis with the explicit positivity of the noise variances (`Choice2.s`). -/
def Hyp8aS (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K : ℕ) : Prop :=
  ∃ c0 > 0, ∀ c ∈ Icc (c0 / 8) (c0 / 2), ∃ ch : Choice2 Lg,
    (∀ l0 j μ, 0 < ch.s l0 j μ) ∧
    EnvOK ch.E ∧ S Lg K ch ∧ Sc Lg ch ∧ Lev1Data Lg c ch ∧ Lev1Meas Lg D hK hP K c ch ∧ Tgood2 Lg D hK hP K c ch

theorem partH'_of_8a (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (K : ℕ)
    (hK6 : 6 ≤ K) (hSL : SLmod8 D K) (h : Hyp8aS Lg D hK hP K) : PartH' (Zfun D) := by
  obtain ⟨c0, hc0, H⟩ := h
  refine ⟨c0, hc0, ?_⟩
  intro c hc
  obtain ⟨ch, hs, hE, hSS, hSc, hL1, hM1, hTg⟩ := H c hc
  have hcpos : 0 < c := lt_of_lt_of_le (by linarith [hc0]) hc.1
  refine ⟨gam Lg ch c, ?_⟩
  intro L0 M0 hL hM hLe hMe
  obtain ⟨A₀, hA, Ctot, hcol⟩ := collect Lg D hK hP hC K hK6 hSL c hcpos ch hs hE hSS hSc hL1 hM1 hTg L0 M0 hL hM hLe hMe
  have hθ : (0 : ℝ) < (n1 : ℝ) / 2 := by norm_num [n1]
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt (c / A₀) (by norm_num : (1 : ℝ) < 2)
  refine ⟨(n1 : ℝ) / 2, |Ctot| * c ^ ((n1 : ℝ) / 2), hθ, j₀, ?_⟩
  intro l0 hl j hj
  have hl1 : 1 ≤ l0 := hl.1
  have hsq : 1 ≤ Real.sqrt l0 := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hl1
  have hp2 : (0 : ℝ) < 2 ^ j := by positivity
  have htau : tau c l0 j ≤ c / 2 ^ j := by
    unfold tau
    have : c / Real.sqrt l0 ≤ c := div_le_self hcpos.le hsq
    exact div_le_div_of_nonneg_right this hp2.le
  have htpos := tau_pos' hcpos hl1 j
  have h2j : (2 : ℝ) ^ j₀ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have hlt : c / 2 ^ j < A₀ := by
    rw [div_lt_iff₀ hp2]
    have h1 : c < A₀ * 2 ^ j₀ := by rwa [div_lt_iff₀ hA, mul_comm] at hj₀
    nlinarith
  have key := hcol l0 hl j (lt_of_le_of_lt htau hlt)
  have hpw : (tau c l0 j) ^ ((n1 : ℝ) / 2) ≤ c ^ ((n1 : ℝ) / 2) * (2 : ℝ) ^ (-(((n1 : ℝ) / 2) * j)) := by
    calc (tau c l0 j) ^ ((n1 : ℝ) / 2) ≤ (c / 2 ^ j) ^ ((n1 : ℝ) / 2) :=
          Real.rpow_le_rpow htpos.le htau hθ.le
      _ = c ^ ((n1 : ℝ) / 2) * (2 : ℝ) ^ (-(((n1 : ℝ) / 2) * j)) := by
          rw [Real.div_rpow hcpos.le hp2.le, div_eq_mul_inv, ← Real.rpow_neg (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 2; ring
  have hlogZ : ∀ m : ℕ, logZ (Zfun D) 1 l0 (M0 * c / Real.sqrt l0) L0 m =
      Real.log (Zfun D (lam l0 m) (2 ^ m * L0) (M0 * c / Real.sqrt l0)) := by
    intro m; simp only [logZ, Nat.cast_one, one_mul]
  rw [hlogZ, hlogZ]
  refine key.trans ?_
  calc Ctot * (tau c l0 j) ^ ((n1 : ℝ) / 2)
      ≤ |Ctot| * (tau c l0 j) ^ ((n1 : ℝ) / 2) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |Ctot| * (c ^ ((n1 : ℝ) / 2) * (2 : ℝ) ^ (-(((n1 : ℝ) / 2) * j))) :=
        mul_le_mul_of_nonneg_left hpw (abs_nonneg _)
    _ = _ := by ring

end M
end Stmt2
end UVLean
