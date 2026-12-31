/- Job Eb9, part 11: numerics for small `a`, and the identity `−log w₀ = cvol·cells + Φ` up to the
error. No `sorry`. -/
import LongTable.Eb9j

open Finset Filter Topology UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3 MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt UVLean.Stmt2 UVLean.Cluster UVLean.Signed UVLean.Chain

/-! ## poly-logarithms -/

theorem log_inv_large (B : ℝ) : ∀ᶠ a in 𝓝[>] (0 : ℝ), B ≤ Real.log (1 / a) := by
  have h : Tendsto (fun a : ℝ => Real.log (1 / a)) (𝓝[>] 0) atTop := by
    simp only [one_div, Real.log_inv]
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  exact h.eventually_ge_atTop B

theorem pl_const (C : ℝ) : IsPolylog fun _ => C := by
  refine ⟨1, (log_inv_large |C|).mono fun a h => ?_⟩
  rwa [pow_one]

theorem pl_log : IsPolylog fun a => Real.log (1 / a) := by
  refine ⟨1, (log_inv_large 0).mono fun a h => ?_⟩
  rw [pow_one, abs_of_nonneg h]

theorem pl_add {f g : ℝ → ℝ} (hf : IsPolylog f) (hg : IsPolylog g) : IsPolylog fun a => f a + g a := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨m + n + 1, ?_⟩
  filter_upwards [hm, hn, log_inv_large 2] with a h1 h2 h3
  set l := Real.log (1 / a)
  have l1 : 1 ≤ l := by linarith
  have a1 : l ^ m ≤ l ^ (m + n) := pow_le_pow_right₀ l1 (by omega)
  have a2 : l ^ n ≤ l ^ (m + n) := pow_le_pow_right₀ l1 (by omega)
  have a3 : 2 * l ^ (m + n) ≤ l ^ (m + n + 1) := by
    rw [pow_succ, mul_comm (l ^ (m + n))]
    exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) _)
  exact (abs_add_le _ _).trans (by linarith)

theorem pl_mul {f g : ℝ → ℝ} (hf : IsPolylog f) (hg : IsPolylog g) : IsPolylog fun a => f a * g a := by
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨m + n, ?_⟩
  filter_upwards [hm, hn, log_inv_large 0] with a h1 h2 h3
  rw [abs_mul, pow_add]
  exact mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg h3 _)

theorem pl_pow {f : ℝ → ℝ} (hf : IsPolylog f) (n : ℕ) : IsPolylog fun a => f a ^ n := by
  induction n with
  | zero => simpa using pl_const 1
  | succ n ih =>
    simp only [pow_succ]
    exact pl_mul ih hf

theorem pl_ceil (C : ℝ) (hC : 0 ≤ C) {f : ℝ → ℝ} (hf : IsPolylog f)
    (h0 : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 ≤ f a) : IsPolylog fun a => (⌈C * f a⌉₊ : ℝ) := by
  obtain ⟨n, hn⟩ := pl_add (pl_mul (pl_const C) hf) (pl_const 1)
  refine ⟨n, ?_⟩
  filter_upwards [hn, h0] with a h1 h2
  have x0 : 0 ≤ C * f a := mul_nonneg hC h2
  have c := Nat.ceil_lt_add_one x0
  rw [abs_of_nonneg (by linarith)] at h1
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  linarith

theorem pl_logb : IsPolylog (fun a => Real.logb 2 (2 / a))
    ∧ IsPolylog (fun a => Real.logb 2 (1 / a)) := by
  have l1 : IsPolylog fun a => Real.logb 2 (1 / a) := by
    have e : (fun a => Real.logb 2 (1 / a)) = fun a => (Real.log 2)⁻¹ * Real.log (1 / a) := by
      funext a; rw [Real.logb, div_eq_inv_mul]
    rw [e]; exact pl_mul (pl_const _) pl_log
  refine ⟨?_, l1⟩
  obtain ⟨n, hn⟩ := pl_add (pl_const 1) l1
  refine ⟨n, ?_⟩
  filter_upwards [hn, self_mem_nhdsWithin] with a h ha
  have a0 : (0 : ℝ) < a := ha
  have e : Real.logb 2 (2 / a) = 1 + Real.logb 2 (1 / a) := by
    rw [show (2 : ℝ) / a = 2 * (1 / a) by ring, Real.logb_mul two_ne_zero (by positivity),
      Real.logb_self_eq_one one_lt_two]
  rw [e]; exact h

/-- the half-width of the window -/
noncomputable def wOf (K : ℕ) (a : ℝ) : ℕ := kOf K a + mOf a + 6

theorem pl_mk (K : ℕ) : IsPolylog (fun a => (mOf a : ℝ)) ∧ IsPolylog (fun a => (kOf K a : ℝ))
    ∧ IsPolylog (fun a => (wOf K a : ℝ)) := by
  have small : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a < 1 := by
    have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
    exact Filter.mem_of_superset this fun a h => h
  have hm : IsPolylog fun a => (mOf a : ℝ) := by
    have h := pl_ceil 1 zero_le_one pl_logb.1 (small.mono fun a h => by
      refine (Real.logb_pos one_lt_two ?_).le
      rw [lt_div_iff₀ h.1]; linarith [h.2])
    simpa [mOf] using h
  have hk : IsPolylog fun a => (kOf K a : ℝ) := by
    have h := pl_ceil ((K : ℝ) + 10) (by positivity) pl_logb.2 (small.mono fun a h => by
      refine (Real.logb_pos one_lt_two ?_).le
      rw [lt_div_iff₀ h.1]; linarith [h.2])
    simpa [kOf] using h
  refine ⟨hm, hk, ?_⟩
  have e : (fun a => (wOf K a : ℝ)) = fun a => (kOf K a : ℝ) + (mOf a : ℝ) + 6 := by
    funext a; unfold wOf; push_cast; ring
  rw [e]
  exact pl_add (pl_add hk hm) (pl_const 6)

/-! ## the numerical conditions -/

/-- everything asked of `a` at level `j` -/
structure Num9 (c : ℝ) (K : ℕ) (p0 : ℝ → ℝ) (a : ℝ) : Prop where
  a0 : 0 < a
  a1 : a < 1
  p1 : 1 ≤ p0 a
  pM : p0 a * Real.sqrt a ≤ 1 / 300
  wc : a * (4 * (wOf K a : ℝ) + 12) < c

theorem num9_exists (c : ℝ) (hc : 0 < c) (K : ℕ) (p0 : ℝ → ℝ) (hp : P0 p0) :
    ∃ b > 0, ∀ a, 0 < a → a < b → Num9 c K p0 a := by
  have h1 := UVLean.Poly.polylog_le hp.1 (t := 1 / 4) (by norm_num)
  have h2 := UVLean.Poly.polylog_le (pl_add (pl_mul (pl_const 4) (pl_mk K).2.2) (pl_const 12)) (t := 1 / 2)
    (by norm_num)
  have h3 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < min 1 (min ((1 / 300) ^ 4) (c ^ 2)) := by
    have : Set.Ioo (0 : ℝ) (min 1 (min ((1 / 300) ^ 4) (c ^ 2))) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min one_pos (lt_min (by positivity) (by positivity)))
    exact Filter.mem_of_superset this fun a h => h.2
  obtain ⟨b, hb, h⟩ := UVLean.Poly.exists_a0 (h1.and (h2.and (h3.and hp.2)))
  refine ⟨b, hb, fun a a0 ab => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := h a a0 ab
  have a1 : a < 1 := lt_of_lt_of_le e3 (min_le_left _ _)
  have a2 : a < (1 / 300) ^ 4 := lt_of_lt_of_le e3 (le_trans (min_le_right _ _) (min_le_left _ _))
  have a3 : a < c ^ 2 := lt_of_lt_of_le e3 (le_trans (min_le_right _ _) (min_le_right _ _))
  have sq : Real.sqrt a = a ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow a
  refine ⟨a0, a1, e4, ?_, ?_⟩
  · have q : a ^ (1 / 4 : ℝ) ≤ 1 / 300 := by
      have m := Real.rpow_le_rpow a0.le a2.le (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      have e : ((1 / 300 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 1 / 300 := by
        rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
      rwa [e] at m
    calc p0 a * Real.sqrt a ≤ a ^ (-(1 / 4) : ℝ) * a ^ (1 / 2 : ℝ) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans e1) (Real.rpow_nonneg a0.le _)
      _ = a ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add a0]; norm_num
      _ ≤ 1 / 300 := q
  · have s : Real.sqrt a < c := by
      rw [Real.sqrt_lt' hc]; exact a3
    have w : 4 * (wOf K a : ℝ) + 12 ≤ a ^ (-(1 / 2) : ℝ) := (le_abs_self _).trans e2
    calc a * (4 * (wOf K a : ℝ) + 12) ≤ a * a ^ (-(1 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_left w a0.le
      _ = Real.sqrt a := by
          rw [sq]
          nth_rewrite 1 [← Real.rpow_one a]
          rw [← Real.rpow_add a0]; norm_num
      _ < c := s

/-- the windows fit into the small torus `N = 2^j` -/
theorem fit {c l0 : ℝ} {j K : ℕ} {p0 : ℝ → ℝ} (hc : 0 < c) (hl : l0 ∈ Set.Icc (1 : ℝ) 4)
    (h : Num9 c K p0 (tau c l0 j)) : 2 * (wOf K (tau c l0 j) + 3) < 2 ^ j := by
  set a := tau c l0 j with ha
  have l0p : 0 < l0 := lt_of_lt_of_le one_pos hl.1
  have s0 : 0 < Real.sqrt l0 := Real.sqrt_pos.2 l0p
  have s2 : Real.sqrt l0 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [hl.2]
  have e : a * Real.sqrt l0 * 2 ^ j = c := by
    rw [ha]; unfold tau; field_simp
  have p2 : (0 : ℝ) < 2 ^ j := by positivity
  have h1 : a * (4 * (wOf K a : ℝ) + 12) < a * (2 * 2 ^ j) := by
    refine lt_of_lt_of_le h.wc ?_
    have m : a * Real.sqrt l0 * 2 ^ j ≤ a * 2 * 2 ^ j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s2 h.a0.le) p2.le
    rw [e] at m
    linarith
  have h2 := lt_of_mul_lt_mul_left h1 h.a0.le
  have h3 : ((2 * (wOf K a + 3) : ℕ) : ℝ) < ((2 ^ j : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast h3

/-! ## the identity on one torus -/

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G) {L N : ℕ} [NeZero L] [NeZero N] {Nt : ℕ} [NeZero Nt]

/-- **the cube read at a site is the slab term at the centre of the cube** -/
theorem cube_read (hA : AdMeas Lg) (hK : KernelFacts D) (hf : Continuous D.f)
    (hfc : ∀ g h : G, D.f (h * g * h⁻¹) = D.f g) (hd : N ∣ L) (P : Par) (hτ : 0 < P.τ)
    {w R k : ℕ} (hR : R = 2 * w + 1) (hN : 2 * w < N) (hw : k + P.m + 6 ≤ w)
    (U : Conf (n3 L Nt) G) (X : Sites L) (t : ZMod Nt) :
    cterm D Lg (fun l : CubeLink R => U (mk3 L Nt X.1 X.2 t
        + (fun i => ((l.1.1 i : ℕ) : ZMod (n3 L Nt i))), l.1.2)) P w k N
      = slabT D Lg (stp P.c P.τ P.j P.m U t) k (X + pt L ((w : ℤ), (w : ℤ))) := by
  set c : CubeLink R → G := fun l => U (mk3 L Nt X.1 X.2 t
        + (fun i => ((l.1.1 i : ℕ) : ZMod (n3 L Nt i))), l.1.2) with hc
  set pc : Sites L := X + pt L ((w : ℤ), (w : ℤ)) with hpc
  set t0 : Sites N := -(rr hd pc) with ht0
  have center : ra hd t0 pc = 0 := by unfold ra; rw [ht0, add_neg_cancel]
  have rd : ∀ (y : Z2) (s : ℕ) (μ : Fin 3), -(w : ℤ) ≤ y.1 → y.1 ≤ w + 1 → -(w : ℤ) ≤ y.2 →
      y.2 ≤ w + 1 → s ≤ 1 → cpos w y s μ < R →
      extC c (cpos w y s, μ) = U (mk3 L Nt (pc + pt L y).1 (pc + pt L y).2 (t + (s : ZMod Nt)), μ) := by
    intro y s μ y1 y2 y3 y4 hs hμ
    rw [extC_of c _ μ (cpos_le y s hR y2 y4 hs) hμ]
    show U (_, μ) = U (_, μ)
    refine congrArg (fun z => U (z, μ)) ?_
    have cy : ∀ (b : ℤ), -(w : ℤ) ≤ b → (((b + w).toNat : ℕ) : ZMod L) = (b : ZMod L) + (w : ZMod L) := by
      intro b hb
      have e : (((b + w).toNat : ℕ) : ℤ) = b + w := Int.toNat_of_nonneg (by omega)
      calc (((b + w).toNat : ℕ) : ZMod L) = ((((b + w).toNat : ℕ) : ℤ) : ZMod L) :=
            (Int.cast_natCast _).symm
        _ = ((b + (w : ℤ) : ℤ) : ZMod L) := congrArg (fun a : ℤ => (a : ZMod L)) e
        _ = (b : ZMod L) + (w : ZMod L) := by rw [Int.cast_add, Int.cast_natCast]
    funext i
    fin_cases i
    · show X.1 + (((y.1 + w).toNat : ℕ) : ZMod L) = X.1 + ((w : ℤ) : ZMod L) + (y.1 : ZMod L)
      rw [cy _ y1, Int.cast_natCast]; ring
    · show X.2 + (((y.2 + w).toNat : ℕ) : ZMod L) = X.2 + ((w : ℤ) : ZMod L) + (y.2 : ZMod L)
      rw [cy _ y3, Int.cast_natCast]; ring
    · show t + ((s : ℕ) : ZMod Nt) = t + (s : ZMod Nt)
      rfl
  -- the pulled fields agree with the fields of the torus near the centre
  have pull : ∀ (y : Z2), |y.1| ≤ (w : ℤ) → |y.2| ≤ (w : ℤ) → ∀ μ : Fin 2,
      aU (N := N) c w (rl hd t0 (pc + pt L y, μ)) = spat U t (pc + pt L y, μ) ∧
      aV (N := N) c w (rl hd t0 (pc + pt L y, μ))
        = UVLean.gact (temp U t) (spat U (t + 1)) (pc + pt L y, μ) := by
    intro y y1 y2 μ
    have b1 := abs_le.1 y1
    have b2 := abs_le.1 y2
    have q := pμ_abs μ
    have e : rl hd t0 (pc + pt L y, μ) = (pt N y, μ) := by
      unfold rl; rw [ra_pt, center, zero_add]
    have yw : y ∈ Win w := mem_Win.2 ⟨y1, y2⟩
    have dirR : ∀ (s : ℕ), cpos w y s μ.castSucc < R := by
      intro s
      fin_cases μ
      · show (y.1 + w).toNat < R; omega
      · show (y.2 + w).toNat < R; omega
    have cs : ∀ s : ℕ, s ≤ 1 → cS c w s y μ = spat U (t + (s : ZMod Nt)) (pc + pt L y, μ) := by
      intro s hs
      exact rd y s μ.castSucc b1.1 (by omega) b2.1 (by omega) hs (dirR s)
    have ct : ∀ z : Z2, -(w : ℤ) ≤ z.1 → z.1 ≤ w + 1 → -(w : ℤ) ≤ z.2 → z.2 ≤ w + 1 →
        cT c w z = temp U t (pc + pt L z) := by
      intro z z1 z2 z3 z4
      have := rd z 0 2 z1 z2 z3 z4 (by omega) (by show (0 : ℕ) < R; omega)
      simp only [Nat.cast_zero, add_zero] at this
      exact this
    constructor
    · rw [e]
      show wfield w (cS c w 0) (pt N y, μ) = _
      rw [wfield_at hN _ y yw, cs 0 (by omega), Nat.cast_zero, add_zero]
    · rw [e]
      show wfield w (cV c w) (pt N y, μ) = _
      rw [wfield_at hN _ y yw]
      have sh : UVLean.shift μ (pc + pt L y) = pc + pt L (y + pμ μ) := by
        have s1 : UVLean.shift μ (pc + pt L y) = pc + pt L y + eμ μ := by
          fin_cases μ
          · refine Prod.ext ?_ ?_ <;> simp [UVLean.shift, eμ, e0]
          · refine Prod.ext ?_ ?_ <;> simp [UVLean.shift, eμ, e1]
        rw [s1, pt_add, ← add_assoc]
        exact congrArg (pc + pt L y + ·) (eμ_pt μ)
      unfold cV UVLean.gact
      rw [ct y b1.1 (by omega) b2.1 (by omega),
        ct (y + pμ μ) (by show _ ≤ y.1 + _; omega) (by show y.1 + _ ≤ _; omega)
          (by show _ ≤ y.2 + _; omega) (by show y.2 + _ ≤ _; omega),
        cs 1 le_rfl, Nat.cast_one]
      show _ = temp U t (pc + pt L y) * spat U (t + 1) (pc + pt L y, μ)
        * (temp U t (UVLean.shift μ (pc + pt L y)))⁻¹
      rw [sh]
  have ag : AgreeW Lg (fun l => aU (N := N) c w (rl hd t0 l))
      (pbE Lg (rl hd t0) (fun _ => LinearIsometryEquiv.refl ℝ _) (cθ Lg c w))
      (pbF Lg (ra hd t0) (fun _ => LinearIsometryEquiv.refl ℝ _) (cF Lg c w)) pc (w - 1)
      (stp P.c P.τ P.j P.m U t).U ((stp P.c P.τ P.j P.m U t).θ Lg)
      ((stp P.c P.τ P.j P.m U t).F Lg) := by
    intro y y1 y2 μ
    have w1 : 1 ≤ w := by omega
    have y1' : |y.1| ≤ (w : ℤ) := by omega
    have y2' : |y.2| ≤ (w : ℤ) := by omega
    obtain ⟨lU, lV⟩ := pull y y1' y2' μ
    refine ⟨lU, ?_, ?_⟩
    · show Lg.Log ((aU c w (rl hd t0 (pc + pt L y, μ)))⁻¹ * aV c w (rl hd t0 (pc + pt L y, μ)))
        = Lg.Log _
      rw [lU, lV]
      rfl
    · show Lg.Log (holS (aU c w) (ra hd t0 (pc + pt L y))) = Lg.Log (holS (spat U t) (pc + pt L y))
      refine congrArg Lg.Log ?_
      have s1 := abs_le.1 y1
      have s2 := abs_le.1 y2
      have hol : holS (aU (N := N) c w) (ra hd t0 (pc + pt L y))
          = holS (fun l => aU (N := N) c w (rl hd t0 l)) (pc + pt L y) := by
        simp only [holS, rl, ra_e0, ra_e1]
      rw [hol]
      have e0' : pc + pt L y + e0 = pc + pt L (y + pμ 0) := by
        rw [pt_add, ← add_assoc]; exact congrArg (pc + pt L y + ·) (eμ_pt (L := L) 0)
      have e1' : pc + pt L y + e1 = pc + pt L (y + pμ 1) := by
        rw [pt_add, ← add_assoc]; exact congrArg (pc + pt L y + ·) (eμ_pt (L := L) 1)
      have inw : ∀ ν : Fin 2, |(y + pμ ν).1| ≤ (w : ℤ) ∧ |(y + pμ ν).2| ≤ (w : ℤ) := by
        intro ν
        have q := pμ_abs ν
        constructor
        · rw [abs_le]; show _ ≤ y.1 + _ ∧ y.1 + _ ≤ _; omega
        · rw [abs_le]; show _ ≤ y.2 + _ ∧ y.2 + _ ≤ _; omega
      unfold holS
      dsimp only
      rw [e0', e1', (pull y y1' y2' 0).1, (pull y y1' y2' 1).1,
        (pull _ (inw 0).1 (inw 0).2 1).1, (pull _ (inw 1).1 (inw 1).2 0).1]
  have cov := pterm_cover D Lg hd t0 P (aU (N := N) c w) (cθ Lg c w) (cF Lg c w) hA hK hf hfc hτ pc k
    (by omega)
  rw [center] at cov
  rw [cterm_eq, ← cov, pterm_agree D Lg P (K := w - 1) (k := k) (by omega) ag, slabT_eq]
  rfl

end
end UVLean.Eb
