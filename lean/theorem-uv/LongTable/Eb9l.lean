/- Job Eb9, part 12: `E4_main` for U(1) and SU(2). No `sorry`. -/
import LongTable.Eb9k
import LongTable.S7c18

open Finset Filter Topology UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3 MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt UVLean.Stmt2 UVLean.Cluster UVLean.Signed UVLean.Chain

/-- from a bound on the difference of the logarithms to `Approx` -/
theorem approx_of_log {X : Type} [MeasurableSpace X] (η : Measure X) (S : Set X) (W f : X → ℝ) (ε : ℝ)
    (hW : ∀ x, 0 < W x) (h : ∀ x ∈ S, |-Real.log (W x) - f x| ≤ ε) :
    Approx η (η.withDensity fun x => ENNReal.ofReal (W x)) S f ε := by
  intro A hA hAS
  rw [withDensity_apply _ hA]
  have key : ∀ x ∈ A, Real.exp (-ε) * Real.exp (-f x) ≤ W x ∧ W x ≤ Real.exp ε * Real.exp (-f x) := by
    intro x hx
    have q := abs_le.1 (h x (hAS hx))
    have e : W x = Real.exp (Real.log (W x)) := (Real.exp_log (hW x)).symm
    rw [← Real.exp_add, ← Real.exp_add]
    constructor
    · exact (Real.exp_le_exp.2 (show -ε + -f x ≤ Real.log (W x) by linarith [q.2])).trans_eq e.symm
    · exact e.le.trans (Real.exp_le_exp.2 (show Real.log (W x) ≤ ε + -f x by linarith [q.1]))
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hA fun x hx => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (key x hx).1
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hA fun x hx => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (key x hx).2

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G)

/-- a plaquette of the cube read at `x` is the plaquette of the torus -/
theorem holC_shift {n : Tor} {R : ℕ} (U : Conf n G) (x : Site n) (v : Fin 3 → ℕ) (I : Fin 3)
    (h : plaqInCube R v I) :
    holC (fun l : CubeLink R => U (x + (fun i => ((l.1.1 i : ℕ) : ZMod (n i))), l.1.2)) v I
      = hol U (x + (fun i => ((v i : ℕ) : ZMod (n i)))) I :=
  UVLean.Lat3.Cube7.holC_cubeRead U x v I h

/-- the parameters of the slab of theory `θ` at spacing `a` -/
noncomputable def parOf (c : ℝ) (K : ℕ) (θ : Bool) (a : ℝ) : Par :=
  ⟨c, a / (if θ then 2 else 1), jOf K a, mOf a⟩

/-- the invariance under `U ↦ Ū`, asked only when the group is commutative -/
def InvOK : Prop :=
  (∀ a b : G, a * b = b * a) → ∀ (R w k N : ℕ) [NeZero N] (P : Par) (c : CubeLink R → G) (q g : ℝ),
    0 < P.τ → 0 ≤ P.κ Lg → P.κ Lg ≤ 1 / 16 → R = 2 * w + 1 → 2 * w < N → k + P.m + 6 ≤ w →
    0 ≤ q * g → q * g ≤ 1 / 300 →
    (cGood Lg (fun l => (c l)⁻¹) q g ↔ cGood Lg c q g) ∧
    (cGood Lg c q g → cterm D Lg (fun l => (c l)⁻¹) P w k N = cterm D Lg c P w k N)

/-- the polylog factor in the bound of the cube term -/
noncomputable def Qf (Nb : ℕ) (Cr : ℝ) (p0 : ℝ → ℝ) (a : ℝ) : ℝ :=
  Real.log (1 / a) ^ Nb + 3 * Cr * p0 a ^ 3
    + 1064 * (2 * ((mOf a : ℝ) + 1) + 3) ^ 5 * (2 * ((mOf a : ℝ) + 4) + 1) * p0 a ^ 3

theorem div_cube (x u v p g τ : ℝ) (hτ : 0 < τ) (hg : g ^ 2 = τ)
    (h : |x| ≤ 1064 * u * v * (p * g) ^ 3) : |x / τ| ≤ 1064 * u * v * p ^ 3 * g := by
  rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ, ← hg]
  exact h.trans (le_of_eq (by ring))

theorem abs_five (a r0 r1 r2 e : ℝ) :
    |-a + (r0 + r1) + r2 + e| ≤ |a| + |r0| + |r1| + |r2| + |e| := by
  have t1 := abs_add_le (-a + (r0 + r1) + r2) e
  have t2 := abs_add_le (-a + (r0 + r1)) r2
  have t3 := abs_add_le (-a) (r0 + r1)
  have t4 := abs_add_le r0 r1
  rw [abs_neg] at t3
  linarith

theorem cStep_fields {R N : ℕ} [NeZero N] (cc : CubeLink R → G) (P : Par) (w : ℕ) :
    (cStep (N := N) cc P w).U = aU cc w
      ∧ (cStep (N := N) cc P w).θ Lg = cθ Lg cc w
      ∧ (cStep (N := N) cc P w).F Lg = cF Lg cc w
      ∧ (cStep (N := N) cc P w).κ Lg = P.κ Lg
      ∧ (cStep (N := N) cc P w).c = P.c ∧ (cStep (N := N) cc P w).τ = P.τ
      ∧ (cStep (N := N) cc P w).j = P.j ∧ (cStep (N := N) cc P w).m = P.m :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- the remainder `eps` on a good cube -/
theorem cube_eps (hG : GrpOK Lg) (hρ : 1 ≤ Lg.ρ) {R : ℕ} (cc : CubeLink R → G) (S m w N : ℕ)
    [NeZero N] (hS : 2 ≤ S) (κ : ℝ) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 16) {q g : ℝ} (hN : 2 * w < N)
    (h6 : m + 6 ≤ w) (q0 : 0 ≤ q * g) (hR : R = 2 * w + 1)
    (hcc : cGood Lg cc q g) :
    |eps Lg (aU (N := N) cc w) S (m + 1) κ (cθ Lg cc w) (cF Lg cc w) 0|
      ≤ 1064 * (2 * ((m + 1 : ℕ) : ℝ) + 3) ^ 5 * (2 * ((m + 4 : ℕ) : ℝ) + 1) * (q * g) ^ 3 := by
  refine eps_bound Lg hG _ S (m + 1) hS κ κ0 κ1 _ _ 0 (m + 4) le_rfl (by omega) q0 ?_
  intro z z1 z2
  have zz1 : |z.1| ≤ (w : ℤ) - 1 := by omega
  have zz2 : |z.2| ≤ (w : ℤ) - 1 := by omega
  have FF := cF_small Lg cc hR hcc hN z zz1 zz2
  rw [zero_add]
  refine ⟨?_, fun μ => (cθ_small (N := N) Lg cc hR hcc q0 (pt N z, μ)).2, FF.2⟩
  exact (dist_le_log Lg hρ _ FF.1).trans FF.2

/-- **the size of the cube term on a good cube** -/
theorem cube_bound (hG : GrpOK Lg) (hρ : 1 ≤ Lg.ρ)
    (c : ℝ) (hc : 0 < c) (K : ℕ) (p0 : ℝ → ℝ) (θ : Bool) (l0 : ℝ) (j : ℕ)
    (hl : l0 ∈ Set.Icc (1 : ℝ) 4) (nm : Num9 c K p0 (tau c l0 j)) (Nb : ℕ) (Cr : ℝ)
    (κ0' : 0 < c ^ 2 / Lg.ρ ^ 2) (κ1 : c ^ 2 / Lg.ρ ^ 2 ≤ 1 / 16)
    (Hb : ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ s : Step G L, s.c = c → s.At K (tau c l0 j) →
      2 * kOf K (tau c l0 j) + 1 < L → ∀ p : Sites L,
      (∀ q ∈ boxP p (kOf K (tau c l0 j)),
        s.SF Lg (s.m + 2) (p0 (tau c l0 j) * Real.sqrt s.τ) q) →
      |loc D s (Fr s D Lg) p (kOf K (tau c l0 j))
          - T1abs D Lg s.δ s.τ (s.κ Lg) s.j (kOf K (tau c l0 j))|
        ≤ Real.log (1 / tau c l0 j) ^ Nb * Real.sqrt s.τ)
    (Hd : ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ s : Step G L, s.c = c → s.At K (tau c l0 j) →
      ∀ p, s.SF Lg (s.m + 2) (p0 (tau c l0 j) * Real.sqrt s.τ) p →
        (∀ l ∈ linksOf (a := L) (b := L) p,
          |rE Lg s l| ≤ Cr * p0 (tau c l0 j) ^ 3 * Real.sqrt s.τ)
          ∧ |rP D Lg s p| ≤ Cr * p0 (tau c l0 j) ^ 3 * Real.sqrt s.τ)
    (cc : CubeLink (2 * wOf K (tau c l0 j) + 1) → G)
    (hcc : cGood Lg cc (p0 (tau c l0 j)) (g0 θ (tau c l0 j))) :
    |cterm D Lg cc (parOf c K θ (tau c l0 j)) (wOf K (tau c l0 j)) (kOf K (tau c l0 j)) (2 ^ j)|
      ≤ Qf Nb Cr p0 (tau c l0 j) * g0 θ (tau c l0 j) := by
  have fitN := fit hc hl nm
  have a0 := nm.a0
  have a1' := nm.a1
  have p1 := nm.p1
  have τ0 : 0 < (parOf c K θ (tau c l0 j)).τ := by
    show 0 < tau c l0 j / _
    cases θ <;> simp <;> linarith
  generalize tau c l0 j = a at *
  have τle : (parOf c K θ a).τ ≤ a := by
    show a / _ ≤ a
    cases θ <;> simp <;> linarith
  have gle : g0 θ a ≤ Real.sqrt a := Real.sqrt_le_sqrt τle
  have g00 : 0 ≤ g0 θ a := Real.sqrt_nonneg _
  have q0 : 0 ≤ p0 a * g0 θ a := mul_nonneg (by linarith) g00
  have q1 : p0 a * g0 θ a ≤ 1 / 300 :=
    (mul_le_mul_of_nonneg_left gle (by linarith)).trans nm.pM
  have hN1 : 2 * (wOf K a + 1) < 2 ^ j := by omega
  have hN2 : 2 * wOf K a < 2 ^ j := by omega
  have hwk : kOf K a + (parOf c K θ a).m + 6 ≤ wOf K a := le_of_eq rfl
  have S2 : 2 ≤ jOf K a + 1 := by
    have hpos : 0 < ⌈((2 * K + 14 : ℕ) : ℝ) * Real.logb 2 (2 / a)⌉₊ := by
      refine Nat.ceil_pos.2 (mul_pos (by positivity) (Real.logb_pos (by norm_num) ?_))
      rw [lt_div_iff₀ a0]; linarith
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    unfold jOf UVLean.Sfun
    rw [hn, pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  -- the bound on a good cube
  have hR : 2 * wOf K a + 1 = 2 * wOf K a + 1 := rfl
  obtain ⟨s, hs⟩ : ∃ s : Step G (2 ^ j), s = cStep cc (parOf c K θ a) (wOf K a) := ⟨_, rfl⟩
  have fl := cStep_fields Lg (N := 2 ^ j) cc (parOf c K θ a) (wOf K a)
  rw [← hs] at fl
  obtain ⟨sU, sθ, sF, sκ, sc0, sτ, sj0, sm0⟩ := fl
  have sm : s.m = mOf a := sm0
  have sj : s.j = jOf K a := sj0
  have sS : 2 ≤ s.S := by
    show 2 ≤ s.j + 1
    rw [sj]; exact S2
  have sc : s.c = c := sc0
  have sAt : s.At K a := by
    refine ⟨?_, sj, sm⟩
    rw [sτ]
    show a / _ = a ∨ a / _ = a / 2
    cases θ <;> simp
  have L2 : 2 ≤ 2 ^ j := by omega
  have sf : ∀ p ∈ boxP (0 : Sites (2 ^ j)) (kOf K a), s.SF Lg (s.m + 2) (p0 a * Real.sqrt s.τ) p :=
    fun p hp => by
      have h := cStep_SF Lg cc hR hcc hN2 (parOf c K θ a) (kOf K a) hwk q0 p hp
      rw [sm, sτ, hs]
      exact h
  have mem0 : (0 : Sites (2 ^ j)) ∈ boxP (0 : Sites (2 ^ j)) (kOf K a) := by
    refine (mem_boxP _ _ _).2 ⟨(kOf K a), (kOf K a), by omega, by omega, ?_⟩
    refine Prod.ext ?_ ?_ <;> simp
  have B := Hb (2 ^ j) L2 s sc sAt (by omega) 0 sf
  have Dd := (Hd (2 ^ j) L2 s sc sAt 0 (sf 0 mem0))
  have links : ∀ μ : Fin 2, ((0 : Sites (2 ^ j)), μ) ∈ linksOf (a := 2 ^ j) (b := 2 ^ j) 0 := by
    intro μ; fin_cases μ <;> simp [linksOf]
  have E : |eps Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) 0|
      ≤ 1064 * (2 * ((mOf a + 1 : ℕ) : ℝ) + 3) ^ 5 * (2 * ((mOf a + 4 : ℕ) : ℝ) + 1)
        * (p0 a * g0 θ a) ^ 3 := by
    have h6 : mOf a + 6 ≤ wOf K a := by
      show mOf a + 6 ≤ kOf K a + mOf a + 6
      omega
    have hc' : s.κ Lg = c ^ 2 / Lg.ρ ^ 2 := sκ
    rw [sU, sθ, sF, sm, hc']
    exact cube_eps Lg hG hρ cc s.S (mOf a) (wOf K a) (2 ^ j) sS _ κ0'.le κ1 hN2 h6 q0 rfl hcc
  have τs : s.τ = (parOf c K θ a).τ := sτ
  have gs : g0 θ a = Real.sqrt s.τ := by rw [sτ]; rfl
  have gg : g0 θ a ^ 2 = s.τ := by rw [gs]; exact Real.sq_sqrt (by rw [sτ]; exact τ0.le)
  have g1 : g0 θ a ≤ 1 := gle.trans (by rw [Real.sqrt_le_one]; exact a1'.le)
  have p00 : 0 ≤ p0 a := by linarith
  have E2 : |eps Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) 0 / s.τ|
      ≤ 1064 * (2 * ((mOf a : ℝ) + 1) + 3) ^ 5 * (2 * ((mOf a : ℝ) + 4) + 1) * p0 a ^ 3
        * g0 θ a := by
    have τs0 : 0 < s.τ := by rw [sτ]; exact τ0
    have e1 : ((mOf a + 1 : ℕ) : ℝ) = (mOf a : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    have e2 : ((mOf a + 4 : ℕ) : ℝ) = (mOf a : ℝ) + 4 := by rw [Nat.cast_add, Nat.cast_ofNat]
    rw [e1, e2] at E
    refine div_cube _ _ _ _ _ _ τs0 gg ?_
    exact E
  have r1 : ∀ μ : Fin 2, |rE Lg s (0, μ)| ≤ Cr * p0 a ^ 3 * g0 θ a := fun μ => by rw [gs]; exact Dd.1 _ (links μ)
  have r2 : |rP D Lg s 0| ≤ Cr * p0 a ^ 3 * g0 θ a := by rw [gs]; exact Dd.2
  have B' : |loc D s (Fr s D Lg) 0 (kOf K a) - T1abs D Lg s.δ s.τ (s.κ Lg) s.j (kOf K a)|
      ≤ Real.log (1 / a) ^ Nb * g0 θ a := by rw [gs]; exact B
  rw [cterm, ← hs]
  show |slabT D Lg s (kOf K a) 0| ≤ Qf Nb Cr p0 a * g0 θ a
  unfold slabT
  rw [Fin.sum_univ_two]
  have r10 := r1 0
  have r11 := r1 1
  refine (abs_five _ _ _ _ _).trans ?_
  have e : Qf Nb Cr p0 a * g0 θ a = Real.log (1 / a) ^ Nb * g0 θ a + Cr * p0 a ^ 3 * g0 θ a
      + Cr * p0 a ^ 3 * g0 θ a + Cr * p0 a ^ 3 * g0 θ a
      + 1064 * (2 * ((mOf a : ℝ) + 1) + 3) ^ 5 * (2 * ((mOf a : ℝ) + 4) + 1) * p0 a ^ 3
        * g0 θ a := by
    unfold Qf
    generalize (2 * ((mOf a : ℝ) + 1) + 3) ^ 5 = u
    generalize (2 * ((mOf a : ℝ) + 4) + 1) = v
    ring
  rw [e]
  exact add_le_add (add_le_add (add_le_add (add_le_add B' r10) r11) r2) E2

/-- **the class datum built from the cube functional** -/
theorem cube_class (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (hG : GrpOK Lg)
    (hA : AdMeas Lg) (hinv : InvOK D Lg)
    (c : ℝ) (hc : 0 < c) (K : ℕ) (p0 : ℝ → ℝ) (θ : Bool) (l0 : ℝ) (j : ℕ)
    (hl : l0 ∈ Set.Icc (1 : ℝ) 4) (nm : Num9 c K p0 (tau c l0 j)) (η : ℝ)
    (κ0' : 0 < c ^ 2 / Lg.ρ ^ 2) (κ1 : c ^ 2 / Lg.ρ ^ 2 ≤ 1 / 16)
    (bnd : ∀ cc : CubeLink (2 * wOf K (tau c l0 j) + 1) → G,
      cGood Lg cc (p0 (tau c l0 j)) (g0 θ (tau c l0 j)) →
      |cterm D Lg cc (parOf c K θ (tau c l0 j)) (wOf K (tau c l0 j)) (kOf K (tau c l0 j)) (2 ^ j)|
        ≤ η) :
    ∃ d : ClassData Lg (max 48 (1 / (c ^ 2 / Lg.ρ ^ 2))) (2 * wOf K (tau c l0 j) + 1) η
        (p0 (tau c l0 j)) (g0 θ (tau c l0 j)),
      d.m = mK (jOf K (tau c l0 j) + 1) (mOf (tau c l0 j) + 1) (c ^ 2 / Lg.ρ ^ 2) ∧
      d.ω = fun cc => cOm D Lg cc (parOf c K θ (tau c l0 j)) (wOf K (tau c l0 j))
        (kOf K (tau c l0 j)) (2 ^ j) (p0 (tau c l0 j)) (g0 θ (tau c l0 j)) := by
  classical
  have fitN := fit hc hl nm
  have a0 := nm.a0
  have a1' := nm.a1
  have p1 := nm.p1
  have τ0 : 0 < (parOf c K θ (tau c l0 j)).τ := by
    show 0 < tau c l0 j / _
    cases θ <;> simp <;> linarith
  generalize tau c l0 j = a at *
  have τle : (parOf c K θ a).τ ≤ a := by
    show a / _ ≤ a
    cases θ <;> simp <;> linarith
  have gle : g0 θ a ≤ Real.sqrt a := Real.sqrt_le_sqrt τle
  have g00 : 0 ≤ g0 θ a := Real.sqrt_nonneg _
  have q0 : 0 ≤ p0 a * g0 θ a := mul_nonneg (by linarith) g00
  have q1 : p0 a * g0 θ a ≤ 1 / 300 :=
    (mul_le_mul_of_nonneg_left gle (by linarith)).trans nm.pM
  have hN1 : 2 * (wOf K a + 1) < 2 ^ j := by omega
  have hN2 : 2 * wOf K a < 2 ^ j := by omega
  have hwk : kOf K a + (parOf c K θ a).m + 6 ≤ wOf K a := le_of_eq rfl
  have S2 : 2 ≤ jOf K a + 1 := by
    have hpos : 0 < ⌈((2 * K + 14 : ℕ) : ℝ) * Real.logb 2 (2 / a)⌉₊ := by
      refine Nat.ceil_pos.2 (mul_pos (by positivity) (Real.logb_pos (by norm_num) ?_))
      rw [lt_div_iff₀ a0]; linarith
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    unfold jOf UVLean.Sfun
    rw [hn, pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  have mok : KernelOK (max 48 (1 / (c ^ 2 / Lg.ρ ^ 2))) ((2 * wOf K a + 1)) (mK (jOf K a + 1) (mOf a + 1) (c ^ 2 / Lg.ρ ^ 2)) := by
    refine mK_ok _ _ _ S2 (c ^ 2 / Lg.ρ ^ 2) (max 48 (1 / (c ^ 2 / Lg.ρ ^ 2))) κ0' κ1 ?_ (le_max_left _ _) (le_max_right _ _)
    show 2 * (mOf a + 1) + 4 ≤ 2 * (kOf K a + mOf a + 6) + 1
    omega
  refine ⟨{ m := mK (jOf K a + 1) (mOf a + 1) (c ^ 2 / Lg.ρ ^ 2)
            ω := fun cc => cOm D Lg cc (parOf c K θ a) (wOf K a) (kOf K a) (2 ^ j) (p0 a) (g0 θ a)
            m_ok := mok
            ω_meas := m_cOm D Lg (parOf c K θ a) hA hK hP.cont τ0 (kOf K a) _ _
            ω_gauge := ?_
            ω_inv := ?_
            ω_bound := ?_
            ω_default := ?_ }, rfl, rfl⟩
  · intro h cc
    have iff := cGood_gact Lg cc hG h (q := p0 a) (g := g0 θ a)
    unfold cOm
    by_cases gd : cGood Lg cc (p0 a) (g0 θ a)
    · rw [if_pos gd, if_pos (iff.2 gd)]
      exact cterm_gauge D Lg cc hK.conj hC hG hA hK hP.cont (parOf c K θ a) τ0 rfl hN1 (kOf K a) hwk h
    · rw [if_neg gd, if_neg (fun x => gd (iff.1 x))]
  · intro comm cc
    have I := hinv comm ((2 * wOf K a + 1)) (wOf K a) (kOf K a) (2 ^ j) (parOf c K θ a) cc (p0 a) (g0 θ a) τ0 κ0'.le κ1 rfl hN2 hwk q0 q1
    unfold cOm
    by_cases gd : cGood Lg cc (p0 a) (g0 θ a)
    · rw [if_pos gd, if_pos (I.1.2 gd)]; exact I.2 gd
    · rw [if_neg gd, if_neg (fun x => gd (I.1.1 x))]
  · intro cc gd
    have gd' : cGood Lg cc (p0 a) (g0 θ a) := gd
    unfold cOm
    rw [if_pos gd']
    exact bnd cc gd'
  · intro cc gd
    have gd' : ¬ cGood Lg cc (p0 a) (g0 θ a) := gd
    unfold cOm
    rw [if_neg gd', ite_self]

/-- **`ν₀ ≈ e^{-Φ}` on one torus** -/
theorem approx_torus (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) {Cch : ℝ}
    (hch : Chart Lg Cch) (hA : AdMeas Lg)
    (c : ℝ) (hc : 0 < c) (K : ℕ) (p0 : ℝ → ℝ) (θ : Bool) (l0 : ℝ) (j : ℕ)
    (hl : l0 ∈ Set.Icc (1 : ℝ) 4) (nm : Num9 c K p0 (tau c l0 j))
    (κ0 : 0 ≤ c ^ 2 / Lg.ρ ^ 2) (κ1 : c ^ 2 / Lg.ρ ^ 2 ≤ 1 / 16)
    (Ha : ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ s : Step G L, s.c = c → s.At K (tau c l0 j) →
      (∀ p, s.SF Lg (s.m + 2) (p0 (tau c l0 j) * Real.sqrt s.τ) p) →
      |Real.log (∫ u, (∏ e, s.A D Lg u e) * (∏ p, s.B D Lg u p) * dens D s.δ s.τ u
            ∂(Measure.pi fun _ : Fin s.j => μL L G))
          - ∑ p, loc D s (Fr s D Lg) p (kOf K (tau c l0 j))| ≤ (L : ℝ) ^ 2 * tau c l0 j ^ (K + 10))
    (Hd : ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ s : Step G L, s.c = c → s.At K (tau c l0 j) →
      Scl D Lg s.U s.j s.m (s.κ Lg) (s.θ Lg) (s.F Lg) s.c / s.τ
        = Qc Lg s / s.τ + (∑ l, rE Lg s l + ∑ p, rP D Lg s p))
    (L₀ M₀ : ℕ) (M0 : 0 < M₀)
    (small_a : tau c l0 j ≤ 1 / (8 * c ^ 3 * (L₀ : ℝ) ^ 2 * M₀ + 1))
    (tl : Chain.Tail) (hd : Chain.Head tl) (hf : HeadFor c l0 L₀ M₀ j θ hd)
    (dm : Datum Lg)
    (xm : dm.d.m = mK (jOf K (tau c l0 j) + 1) (mOf (tau c l0 j) + 1) (c ^ 2 / Lg.ρ ^ 2))
    (xω : dm.d.ω = fun cc : CubeLink dm.R → G => cOm D Lg cc (parOf c K θ (tau c l0 j)) (wOf K (tau c l0 j))
      (kOf K (tau c l0 j)) (2 ^ j) (p0 (tau c l0 j)) (g0 θ (tau c l0 j)))
    (xg : dm.g = g0 θ (tau c l0 j))
    (xR : dm.R = 2 * wOf K (tau c l0 j) + 1) :
    Approx (Lat3.eta (Chain.n3 hd.L hd.Nt) G) (nuZero D hK hP K L₀ M₀ c l0 j θ hd)
      (Lat3.Dgood Lg (Chain.n3 hd.L hd.Nt) (p0 (tau c l0 j)) (g0 θ (tau c l0 j)))
      (fun U => cvolE D Lg ((parOf c K θ (tau c l0 j)).τ / (jOf K (tau c l0 j) + 1 : ℕ))
          (parOf c K θ (tau c l0 j)).τ (c ^ 2 / Lg.ρ ^ 2) (jOf K (tau c l0 j)) (kOf K (tau c l0 j))
          * cells (Chain.n3 hd.L hd.Nt) + dm.act Lg (Chain.n3 hd.L hd.Nt) U)
      (tau c l0 j ^ K) := by
  classical
  obtain ⟨xκ, xR', xη, xp, xg', xd⟩ := dm
  simp only at xm xω xg xR
  subst xR xg
  have fitN := fit hc hl nm
  have a0 := nm.a0
  have a1' := nm.a1
  have p1 := nm.p1
  have l0p : 0 < l0 := lt_of_lt_of_le one_pos hl.1
  have τsucc : tau c l0 (j + θ.toNat) = (parOf c K θ (tau c l0 j)).τ := by
    show _ = tau c l0 j / _
    unfold tau
    cases θ
    · simp
    · simp [pow_succ]; ring
  have pj0 : (2 : ℝ) ^ j * tau c l0 j ≤ c := by
    have s0 : 0 < Real.sqrt l0 := Real.sqrt_pos.2 l0p
    have s1 : 1 ≤ Real.sqrt l0 := by rw [Real.one_le_sqrt]; exact hl.1
    have e : tau c l0 j * Real.sqrt l0 * 2 ^ j = c := by unfold tau; field_simp
    have m : tau c l0 j * 1 * 2 ^ j ≤ tau c l0 j * Real.sqrt l0 * 2 ^ j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s1 a0.le) (by positivity)
    rw [e, mul_one] at m
    linarith
  have τ0 : 0 < (parOf c K θ (tau c l0 j)).τ := by
    show 0 < tau c l0 j / _
    cases θ <;> simp <;> linarith
  have δeq : (M₀ * c / Real.sqrt l0) / (((hd.Nt * Sfun (2 * K + 14) (tau c l0 j) : ℕ)) : ℝ)
      = (parOf c K θ (tau c l0 j)).τ / (Sfun (2 * K + 14) (tau c l0 j) : ℝ) := by
    rw [hf.Nt_eq, delta_eq c l0 M0, τsucc]
  generalize ha : tau c l0 j = a at *
  set B : ℝ := 8 * c ^ 3 * (L₀ : ℝ) ^ 2 * M₀ with hB
  have B0 : 0 ≤ B := by positivity
  have aB : a ≤ 1 / (B + 1) := small_a
  have τle : (parOf c K θ a).τ ≤ a := by
    show a / _ ≤ a
    cases θ <;> simp <;> linarith
  have gle : g0 θ a ≤ Real.sqrt a := Real.sqrt_le_sqrt τle
  have g00 : 0 ≤ g0 θ a := Real.sqrt_nonneg _
  have q0 : 0 ≤ p0 a * g0 θ a := mul_nonneg (by linarith) g00
  have q1 : p0 a * g0 θ a ≤ 1 / 300 :=
    (mul_le_mul_of_nonneg_left gle (by linarith)).trans nm.pM
  have hwk : kOf K a + (parOf c K θ a).m + 6 ≤ wOf K a := le_of_eq rfl
  set cv : ℝ := cvolE D Lg ((parOf c K θ a).τ / (jOf K a + 1 : ℕ)) (parOf c K θ a).τ
    (c ^ 2 / Lg.ρ ^ 2) (jOf K a) (kOf K a) with hcv
  set dm : Datum Lg := ⟨xκ, 2 * wOf K a + 1, xη, xp, g0 θ a, xd⟩ with hdm
  have xg : dm.g = g0 θ a := rfl
  have hNN : NeZero hd.L := hd.hL
  have hTT : NeZero hd.Nt := hd.hNt
  have Ld : (2 ^ j) ∣ hd.L := by
    rw [hf.L_eq, pow_add, mul_assoc]; exact dvd_mul_right _ _
  have Lge : 2 ^ j ≤ hd.L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) Ld
  have L2 : 2 ≤ hd.L := by omega
  have S1 : 1 ≤ Sfun (2 * K + 14) a := Nat.one_le_two_pow
  have SjOf : Sfun (2 * K + 14) a = jOf K a + 1 := by unfold jOf; omega
  set lm : ℝ := lam l0 (j + θ.toNat) with hlm
  have hlτ : lm * (parOf c K θ a).τ ^ 2 = c ^ 2 := by
    rw [← τsucc]; exact lam_tau c l0 l0p _
  have hδ : 0 < (parOf c K θ a).τ / ((jOf K a + 1 : ℕ) : ℝ) := by
    have : 0 < (parOf c K θ a).τ := τ0
    positivity
  have δe : (M₀ * c / Real.sqrt l0) / (((hd.Nt * Sfun (2 * K + 14) a : ℕ)) : ℝ)
      = (parOf c K θ a).τ / ((jOf K a + 1 : ℕ) : ℝ) := by
    rw [δeq, SjOf]
  have jS : Sfun (2 * K + 14) a - 1 = jOf K a := rfl
  -- the measure
  have nu : nuZero D hK hP K L₀ M₀ c l0 j θ hd
      = (Lat3.eta (Chain.n3 hd.L hd.Nt) G).withDensity fun U => ENNReal.ofReal
          (w0 D hK hP lm hδ (jOf K a) U) := by
    have gen : ∀ (x : ℝ) (e : x = (parOf c K θ a).τ / ((jOf K a + 1 : ℕ) : ℝ)),
        (if h : 0 < x then Chain.nu0 (L := hd.L) D hK hP lm h (jOf K a) hd.Nt else 0)
          = Chain.nu0 (L := hd.L) D hK hP lm hδ (jOf K a) hd.Nt := by
      intro x e
      subst e
      rw [dif_pos hδ]
    unfold nuZero
    rw [ha]
    exact gen _ δe
  rw [nu]
  refine approx_of_log _ _ _ _ _ (fun U => ?_) (fun U hU => ?_)
  · rw [w0_eq_prod hK hP hC lm hδ (jOf K a) U]
    exact Finset.prod_pos fun t _ => kStepSym_pos D hK hP lm hδ (jOf K a) _ _
  -- one slab
  set st : ZMod hd.Nt → Step G hd.L := fun t => stp c (parOf c K θ a).τ (parOf c K θ a).j (parOf c K θ a).m U t with hst
  have sAt : ∀ t, (st t).At K a := by
    intro t
    refine ⟨?_, rfl, rfl⟩
    show a / _ = a ∨ a / _ = a / 2
    cases θ <;> simp
  have sf : ∀ (t : ZMod hd.Nt) (R : ℕ) (p : Sites hd.L),
      (st t).SF Lg R (p0 a * Real.sqrt (st t).τ) p := fun t R p =>
    sf_of_good Lg c (parOf c K θ a).τ (parOf c K θ a).j (parOf c K θ a).m hU t R p
  have slab : ∀ t : ZMod hd.Nt,
      |(-Real.log ((kStepSym (L := hd.L) D hK hP lm hδ (jOf K a)).ev
          (spat U t, UVLean.gact (temp U t) (spat U (t + 1)))))
        - (∑ p, (cv + slabT D Lg (st t) (kOf K a) p) + kin Lg (st t))|
        ≤ (hd.L : ℝ) ^ 2 * a ^ (K + 10) := by
    intro t
    have A7 := Ha hd.L L2 (st t) rfl (sAt t) (fun p => sf t _ p)
    have D7 := Hd hd.L L2 (st t) rfl (sAt t)
    exact slab_formula D Lg hK hP hch lm (st t) hδ hlτ κ0 κ1 (R := 0) q0 q1
      (fun p => sf t 0 p) (kOf K a) A7 D7
  -- the cube functional at every site
  have good_cube : ∀ x : Site (Chain.n3 hd.L hd.Nt),
      cGood Lg (fun l : CubeLink ((2 * wOf K a + 1)) => U (x
        + (fun i => ((l.1.1 i : ℕ) : ZMod (Chain.n3 hd.L hd.Nt i))), l.1.2)) (p0 a) (g0 θ a) := by
    intro x v I hv
    have e : holC (fun l : CubeLink ((2 * wOf K a + 1)) => U (x
          + (fun i => ((l.1.1 i : ℕ) : ZMod (Chain.n3 hd.L hd.Nt i))), l.1.2)) v I
        = hol U (x + (fun i => ((v i : ℕ) : ZMod (Chain.n3 hd.L hd.Nt i)))) I :=
      holC_shift U x v I hv
    have F : Fhol Lg (holC (fun l : CubeLink ((2 * wOf K a + 1)) => U (x
          + (fun i => ((l.1.1 i : ℕ) : ZMod (Chain.n3 hd.L hd.Nt i))), l.1.2)) v I)
        = Fch Lg U (x + (fun i => ((v i : ℕ) : ZMod (Chain.n3 hd.L hd.Nt i)))) I := by
      rw [e]; rfl
    rw [F, e]
    exact hU _ I
  have om : ∀ (X : Sites hd.L) (t : ZMod hd.Nt),
      omegaAt dm.d.ω U (siteE (L := hd.L) (Nt := hd.Nt) (X, t))
        = slabT D Lg (st t) (kOf K a) (X + pt hd.L (((wOf K a) : ℤ), ((wOf K a) : ℤ))) := by
    intro X t
    rw [xω]
    unfold omegaAt cOm
    dsimp only
    rw [if_pos (good_cube _)]
    have hN2 : 2 * (wOf K a) < 2 ^ j := by omega
    exact cube_read D Lg hA hK hP.cont hC Ld (parOf c K θ a) τ0 (w := wOf K a) rfl hN2 hwk U X t
  have omsum : ∑ x, omegaAt dm.d.ω U x
      = ∑ t : ZMod hd.Nt, ∑ p : Sites hd.L, slabT D Lg (st t) (kOf K a) p := by
    rw [← Equiv.sum_comp (siteE (L := hd.L) (Nt := hd.Nt)), Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (pt hd.L (((wOf K a) : ℤ), ((wOf K a) : ℤ))))
      (fun p => slabT D Lg (st t) (kOf K a) p)]
    exact Finset.sum_congr rfl fun X _ => om X t
  -- the quadratic part
  have gg : g0 θ a ^ 2 = (parOf c K θ a).τ := Real.sq_sqrt τ0.le
  have ksum : ∑ t : ZMod hd.Nt, kin Lg (st t)
      = (1 / (2 * g0 θ a ^ 2)) * ∑ z : Site (n3 hd.L hd.Nt), ∑ I : Fin 3, ∑ J : Fin 3,
          ∑ᶠ d : Fin 3 → ℤ, mK (jOf K a + 1) (mOf a + 1) (c ^ 2 / Lg.ρ ^ 2) I J d
            * ⟪Fch Lg U z I, Lg.Ad (Tst U z d) (Fch Lg U (z + dsp (n3 hd.L hd.Nt) d) J)⟫ := by
    have h := kin_sum Lg c (parOf c K θ a).τ (parOf c K θ a).j (parOf c K θ a).m (jOf K a + 1) (mOf a + 1) (c ^ 2 / Lg.ρ ^ 2) hU
    have e : ∑ t : ZMod hd.Nt, kin Lg (st t)
        = (∑ t : ZMod hd.Nt, KF Lg (stp c (parOf c K θ a).τ (parOf c K θ a).j (parOf c K θ a).m U t).U (jOf K a + 1) (mOf a + 1) (c ^ 2 / Lg.ρ ^ 2)
            ((stp c (parOf c K θ a).τ (parOf c K θ a).j (parOf c K θ a).m U t).θ Lg) ((stp c (parOf c K θ a).τ (parOf c K θ a).j (parOf c K θ a).m U t).F Lg)) / (parOf c K θ a).τ := by
      rw [Finset.sum_div]
      rfl
    rw [e, h, gg]
    have : (parOf c K θ a).τ ≠ 0 := τ0.ne'
    field_simp
  have cellsE : (cells (Chain.n3 hd.L hd.Nt) : ℝ) = (hd.Nt : ℝ) * (hd.L : ℝ) ^ 2 := by
    have e : cells (Chain.n3 hd.L hd.Nt) = hd.L * hd.L * hd.Nt := rfl
    rw [e]; push_cast; ring
  have act : dm.act Lg (Chain.n3 hd.L hd.Nt) U
      = (∑ t : ZMod hd.Nt, kin Lg (st t))
        + ∑ t : ZMod hd.Nt, ∑ p : Sites hd.L, slabT D Lg (st t) (kOf K a) p := by
    unfold Datum.act Lat3.Phi
    rw [omsum, xm, ksum]
  have total : cv * cells (Chain.n3 hd.L hd.Nt) + dm.act Lg (Chain.n3 hd.L hd.Nt) U
      = ∑ t : ZMod hd.Nt, (∑ p : Sites hd.L, (cv + slabT D Lg (st t) (kOf K a) p)
          + kin Lg (st t)) := by
    have c1 : ∀ t : ZMod hd.Nt, ∑ p : Sites hd.L, (cv + slabT D Lg (st t) (kOf K a) p)
        = (hd.L : ℝ) ^ 2 * cv + ∑ p : Sites hd.L, slabT D Lg (st t) (kOf K a) p := by
      intro t
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 2
      rw [Fintype.card_prod, ZMod.card]; push_cast; ring
    simp only [c1]
    rw [act, cellsE, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have small : (cells (Chain.n3 hd.L hd.Nt) : ℝ) * a ^ (K + 10) ≤ a ^ K := by
    have pj : (2 : ℝ) ^ j * a ≤ c := pj0
    have pθ : (2 : ℝ) ^ (j + θ.toNat) * a ≤ 2 * c := by
      cases θ
      · simp; linarith
      · simp [pow_succ]; linarith
    have ce : (cells (Chain.n3 hd.L hd.Nt) : ℝ) * a ^ 3
        = ((2 : ℝ) ^ (j + θ.toNat) * a) ^ 3 * (L₀ : ℝ) ^ 2 * M₀ := by
      rw [cellsE, hf.L_eq, hf.Nt_eq]; push_cast; ring
    have c3 : (cells (Chain.n3 hd.L hd.Nt) : ℝ) * a ^ 3 ≤ B := by
      rw [ce, hB]
      have m := pow_le_pow_left₀ (by positivity) pθ 3
      have e : 8 * c ^ 3 * (L₀ : ℝ) ^ 2 * M₀ = (2 * c) ^ 3 * (L₀ : ℝ) ^ 2 * M₀ := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m (by positivity))
        (by positivity)
    have a7 : B * a ^ 7 ≤ 1 := by
      have h1 : a ^ 7 ≤ a := by
        calc a ^ 7 ≤ a ^ 1 := pow_le_pow_of_le_one a0.le a1'.le (by norm_num)
          _ = a := pow_one a
      have h2 : B * a ≤ B * (1 / (B + 1)) := mul_le_mul_of_nonneg_left aB B0
      have h3 : B * (1 / (B + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      exact (mul_le_mul_of_nonneg_left h1 B0).trans (h2.trans h3)
    calc (cells (Chain.n3 hd.L hd.Nt) : ℝ) * a ^ (K + 10)
        = ((cells (Chain.n3 hd.L hd.Nt) : ℝ) * a ^ 3) * a ^ 7 * a ^ K := by
          rw [show K + 10 = 3 + 7 + K by omega, pow_add, pow_add]; ring
      _ ≤ B * a ^ 7 * a ^ K := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c3 (pow_nonneg a0.le _))
            (pow_nonneg a0.le _)
      _ ≤ 1 * a ^ K := mul_le_mul_of_nonneg_right a7 (pow_nonneg a0.le _)
      _ = a ^ K := one_mul _
  rw [total, w0_eq_prod hK hP hC lm hδ (jOf K a) U,
    Real.log_prod (fun t _ => (kStepSym_pos D hK hP lm hδ (jOf K a) _ _).ne'),
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => slab t).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc, ← cellsE]
  exact small

/-- **`E4_main`** from the facts on the group and 7a, 7b, 7d -/
theorem e4_generic (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D)
    (hchart : ∃ C : ℝ, Chart Lg C) (hG : GrpOK Lg) (hA : AdMeas Lg) (hρ : 1 ≤ Lg.ρ)
    (hinv : InvOK D Lg) (h7a : S7a D Lg) (h7b : S7b D Lg) (h7d : S7d D Lg) :
    E4main D Lg hK hP := by
  classical
  obtain ⟨Cch, hch⟩ := hchart
  obtain ⟨ca, hca, h7a'⟩ := h7a
  obtain ⟨cb, hcb, h7b'⟩ := h7b
  obtain ⟨Cr, cd, hCr, hcd, h7d'⟩ := h7d
  have ρ0 := Lg.ρ_pos
  refine ⟨min (min ca cb) (min cd (Lg.ρ / 4)), lt_min (lt_min hca hcb) (lt_min hcd (by positivity)),
    fun c hc hc1 K p0 hp => ?_⟩
  have c_a : c ≤ ca := hc1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have c_b : c ≤ cb := hc1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have c_d : c ≤ cd := hc1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have c_r : c ≤ Lg.ρ / 4 := hc1.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Nb, h7b''⟩ := h7b' K p0 hp
  obtain ⟨aa, haa, Ha⟩ := h7a' K p0 hp c hc c_a
  obtain ⟨ab, hab, Hb⟩ := h7b'' c hc c_b
  obtain ⟨ad, had, Hd⟩ := h7d' K p0 hp c hc c_d
  obtain ⟨an, han, Hn⟩ := num9_exists c hc K p0 hp
  set a1 : ℝ := min (min aa ab) (min ad an) with ha1
  have a1pos : 0 < a1 := lt_min (lt_min haa hab) (lt_min had han)
  -- κ
  set κ : ℝ := c ^ 2 / Lg.ρ ^ 2 with hκ
  have κ0' : 0 < κ := by positivity
  have κ1 : κ ≤ 1 / 16 := by
    have h4 : c / Lg.ρ ≤ 1 / 4 := by rw [div_le_iff₀ ρ0]; linarith
    have h5 : (c / Lg.ρ) ^ 2 ≤ (1 / 4) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    rw [hκ, ← div_pow]; exact h5.trans (le_of_eq (by norm_num))
  set κ0 : ℝ := max 48 (1 / κ) with hκ0d
  have κ0one : 1 ≤ κ0 := le_trans (by norm_num) (le_max_left _ _)
  set R0 : ℝ → ℕ := fun a => 2 * wOf K a + 1 with hR0
  set Q : ℝ → ℝ := Qf Nb Cr p0 with hQ
  have Qpl : IsPolylog Q := by
    have m := (pl_mk K).1
    show IsPolylog fun a => Real.log (1 / a) ^ Nb + 3 * Cr * p0 a ^ 3
      + 1064 * (2 * ((mOf a : ℝ) + 1) + 3) ^ 5 * (2 * ((mOf a : ℝ) + 4) + 1) * p0 a ^ 3
    refine pl_add (pl_add (pl_pow pl_log Nb) (pl_mul (pl_const (3 * Cr)) (pl_pow hp.1 3))) ?_
    refine pl_mul (pl_mul (pl_mul (pl_const 1064) (pl_pow ?_ 5)) ?_) (pl_pow hp.1 3)
    · exact pl_add (pl_mul (pl_const 2) (pl_add m (pl_const 1))) (pl_const 3)
    · exact pl_add (pl_mul (pl_const 2) (pl_add m (pl_const 4))) (pl_const 1)
  have Rpl : IsPolylog fun a => (R0 a : ℝ) := by
    have e : (fun a => (R0 a : ℝ)) = fun a => 2 * (wOf K a : ℝ) + 1 := by
      funext a; simp only [hR0]; push_cast; ring
    rw [e]; exact pl_add (pl_mul (pl_const 2) (pl_mk K).2.2) (pl_const 1)
  -- the data
  set Small : ℝ → ℕ → Prop := fun l0 j => l0 ∈ Set.Icc (1 : ℝ) 4 ∧ tau c l0 j < a1 with hSmall
  have num : ∀ l0 j, Small l0 j → Num9 c K p0 (tau c l0 j) := fun l0 j s =>
    Hn _ (tau_pos' hc s.1.1 j) (lt_of_lt_of_le s.2 ((min_le_right _ _).trans (min_le_right _ _)))
  have lt_a : ∀ l0 j, Small l0 j → tau c l0 j < aa ∧ tau c l0 j < ab ∧ tau c l0 j < ad :=
    fun l0 j s => ⟨lt_of_lt_of_le s.2 ((min_le_left _ _).trans (min_le_left _ _)),
      lt_of_lt_of_le s.2 ((min_le_left _ _).trans (min_le_right _ _)),
      lt_of_lt_of_le s.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
  have cls : ∀ (θ : Bool) (l0 : ℝ) (j : ℕ), Small l0 j →
      ∃ d : ClassData Lg κ0 (R0 (tau c l0 j)) (Q (tau c l0 j) * g0 θ (tau c l0 j)) (p0 (tau c l0 j))
        (g0 θ (tau c l0 j)),
      d.m = mK (jOf K (tau c l0 j) + 1) (mOf (tau c l0 j) + 1) κ ∧
      d.ω = fun cc => cOm D Lg cc (parOf c K θ (tau c l0 j)) (wOf K (tau c l0 j))
        (kOf K (tau c l0 j)) (2 ^ j) (p0 (tau c l0 j)) (g0 θ (tau c l0 j)) := by
    intro θ l0 j sm
    have nm := num l0 j sm
    have a0 := nm.a0
    have l3 := lt_a l0 j sm
    exact cube_class D Lg hK hP hC hG hA hinv c hc K p0 θ l0 j sm.1 nm
      (Q (tau c l0 j) * g0 θ (tau c l0 j)) κ0' κ1 (fun cc hcc =>
        cube_bound D Lg hG hρ c hc K p0 θ l0 j sm.1 nm Nb Cr κ0' κ1
          (Hb _ a0 l3.2.1) (fun L _ hL s sc sA => (Hd _ a0 l3.2.2 L hL s sc sA).2) cc hcc)
  set dat0 : Bool → ℝ → ℕ → Datum Lg := fun θ l0 j =>
    if h : Small l0 j then
      { κ := κ0, R := R0 (tau c l0 j), η := Q (tau c l0 j) * g0 θ (tau c l0 j),
        p := p0 (tau c l0 j), g := g0 θ (tau c l0 j), d := Classical.choose (cls θ l0 j h) }
    else gaussDatum Lg (R0 (tau c l0 j)) 0 (p0 (tau c l0 j)) (g0 θ (tau c l0 j)) le_rfl with hdat
  set cvol : Bool → ℝ → ℕ → ℝ := fun θ l0 j =>
    cvolE D Lg ((parOf c K θ (tau c l0 j)).τ / (jOf K (tau c l0 j) + 1 : ℕ))
      (parOf c K θ (tau c l0 j)).τ κ (jOf K (tau c l0 j)) (kOf K (tau c l0 j)) with hcvol
  refine ⟨κ0, R0, dat0, cvol, κ0one, ⟨Q, Qpl, Rpl, a1, a1pos, ?_⟩, ?_, ?_⟩
  · intro l0 hl j hj θ
    have sm : Small l0 j := ⟨hl, hj⟩
    have e : dat0 θ l0 j = { κ := κ0
                             R := R0 (tau c l0 j)
                             η := Q (tau c l0 j) * g0 θ (tau c l0 j)
                             p := p0 (tau c l0 j)
                             g := g0 θ (tau c l0 j)
                             d := Classical.choose (cls θ l0 j sm) } := by
      simp only [hdat]; rw [dif_pos sm]
    rw [e]
    exact ⟨le_rfl, le_rfl, rfl, rfl, le_rfl⟩
  · intro l0 j
    by_cases sm : Small l0 j
    · have e : ∀ θ, (dat0 θ l0 j).d.m
          = mK (jOf K (tau c l0 j) + 1) (mOf (tau c l0 j) + 1) κ := by
        intro θ
        rw [hdat]; dsimp only; rw [dif_pos sm]
        exact (Classical.choose_spec (cls θ l0 j sm)).1
      rw [e false, e true]
    · have e : ∀ θ, (dat0 θ l0 j).d.m = Lat3.idKernel 1 := by
        intro θ
        rw [hdat]; dsimp only; rw [dif_neg sm]; rfl
      rw [e false, e true]
  · intro L₀ M₀ L0 M0 _ _
    refine ⟨min a1 (1 / (8 * c ^ 3 * (L₀ : ℝ) ^ 2 * M₀ + 1)), lt_min a1pos (by positivity),
      fun l0 hl j hj θ tl hd hf => ?_⟩
    have sm : Small l0 j := ⟨hl, lt_of_lt_of_le hj (min_le_left _ _)⟩
    have nm := num l0 j sm
    have a0 := nm.a0
    have l3 := lt_a l0 j sm
    have edat : dat0 θ l0 j = { κ := κ0
                                R := R0 (tau c l0 j)
                                η := Q (tau c l0 j) * g0 θ (tau c l0 j)
                                p := p0 (tau c l0 j)
                                g := g0 θ (tau c l0 j)
                                d := Classical.choose (cls θ l0 j sm) } := by
      simp only [hdat]; rw [dif_pos sm]
    have spec := Classical.choose_spec (cls θ l0 j sm)
    simp only [hcvol]
    rw [edat]
    exact approx_torus D Lg hK hP hC hch hA c hc K p0 θ l0 j hl nm κ0'.le κ1
      (Ha _ a0 l3.1) (fun L _ hL s sc sA => (Hd _ a0 l3.2.2 L hL s sc sA).1) L₀ M₀ M0
      (lt_of_lt_of_le hj (min_le_right _ _)).le tl hd hf _ spec.1 spec.2 rfl rfl

end
end UVLean.Eb
