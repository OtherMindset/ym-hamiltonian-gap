/- Session C, job C8b: the upper bound divided by the lower bound at one level. No `sorry`. -/
import LongTable.Rp29
import LongTable.Rp22
import LongTable.S7d3
import LongTable.S7c12
import LongTable.S10i4
import LongTable.ActionClass

open MeasureTheory Set
open scoped ENNReal

namespace UVLean.Rp
open UVLean.Chain UVLean.Stmt UVLean.Stmt2

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

/-- What 8b uses of the group: the two volume bounds of C5 and three facts about the chord and chart. -/
structure VolData (d : G → ℝ) (D0 : ℕ) : Prop where
  vol5a : Vol5a Lg D0
  vol5b : Vol5b d D0
  chord_le : ∀ g, Lg.dist1 g ≤ d g
  dist1_mul : ∀ a b : G, Lg.dist1 (a * b) ≤ Lg.dist1 a + Lg.dist1 b
  log_chord : ∀ g, Lg.dist1 g < 1 / 4 → ‖Lg.Log g‖ ≤ Real.pi * Lg.dist1 g
  est : Lat3.LieEst2 Lg

/-! ### Counting the bad plaquettes -/

section Count
variable {mc : Fin 3 → ℕ} [∀ i, NeZero (mc i)] {n : Lat3.Tor} [∀ i, NeZero (n i)]

/-- A plaquette is a face of at most two cubes. -/
theorem faces_le_two (hM : ∀ i, n i = 1 * ctor mc i) (z : Lat3.Site n) (I : Fin 3)
    [DecidablePred fun c : Cell mc => blockPlaq 1 c z I] :
    (Finset.univ.filter fun c : Cell mc => blockPlaq 1 c z I).card ≤ 2 := by
  classical
  have hn : ∀ i, n i = ctor mc i := fun i => by rw [hM i, one_mul]
  have val1 : ∀ (c : Cell mc) j, (emb1 (n := ctor mc) (n' := n) 1 j (c j)).val = (c j).val := fun c j => by
    rw [emb1_val 1 hM, one_mul]
  have ne : (Lat3.planeDirs I).1 ≠ (Lat3.planeDirs I).2 := by
    fin_cases I <;> simp [Lat3.planeDirs]
  obtain ⟨ν, hν⟩ : ∃ ν : Fin 3, ∀ j, j ≠ ν → (Lat3.planeDirs I).1 = j ∨ (Lat3.planeDirs I).2 = j := by
    fin_cases I
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have inj : Set.InjOn (fun c : Cell mc => (rel 1 c z ν).val)
      (Finset.univ.filter fun c : Cell mc => blockPlaq 1 c z I) := by
    intro c hc c' hc' h
    have hc := (Finset.mem_filter.1 hc).2
    have hc' := (Finset.mem_filter.1 hc').2
    funext j
    have key : rel 1 c z j = rel 1 c' z j := by
      by_cases hj : j = ν
      · subst hj; exact ZMod.val_injective _ h
      · have h1 := hc j
        have h2 := hc' j
        rw [if_pos (hν j hj)] at h1 h2
        refine ZMod.val_injective _ ?_
        omega
    have : emb1 (n := ctor mc) (n' := n) 1 j (c j) = emb1 (n := ctor mc) (n' := n) 1 j (c' j) := by
        unfold rel at key
        exact sub_right_injective key
    have := congrArg ZMod.val this
    rw [val1, val1] at this
    exact ZMod.val_injective _ this
  refine (Finset.card_le_card_of_injOn (t := Finset.range 2) _ (fun c hc => ?_) inj).trans_eq
    (Finset.card_range 2)
  have hc := (Finset.mem_filter.1 hc).2 ν
  exact Finset.mem_range.2 (by omega)

/-- If every cube has a face outside `S`, at least half as many plaquettes as cubes are outside `S`, so a
nonnegative function that is at least `b` on them sums to at least `(#/2) b`. -/
theorem sum_allBad (hM : ∀ i, n i = 1 * ctor mc i) (S : Set G) (V : Lat3.Conf n G)
    (hV : V ∈ AllBad mc S) (f : Lat3.Site n → Fin 3 → ℝ) (f0 : ∀ z I, 0 ≤ f z I) (b : ℝ) (b0 : 0 ≤ b)
    (hf : ∀ z I, Lat3.hol V z I ∉ S → b ≤ f z I) :
    (Fintype.card (Cell mc) : ℝ) / 2 * b ≤ ∑ z, ∑ I, f z I := by
  classical
  choose z I hb hbad using hV
  set φ : Cell mc → Lat3.Site n × Fin 3 := fun c => (z c, I c) with hφ
  have fib : ∀ p ∈ Finset.univ.image φ, (Finset.univ.filter fun c => φ c = p).card ≤ 2 := by
    intro p _
    refine le_trans (Finset.card_le_card fun c hc => ?_) (faces_le_two (mc := mc) hM p.1 p.2)
    have e := (Finset.mem_filter.1 hc).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have := hb c
    rw [← e]
    exact this
  have half : Fintype.card (Cell mc) ≤ 2 * (Finset.univ.image φ).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_mul_card_image _ 2 fib
  have half' : (Fintype.card (Cell mc) : ℝ) / 2 ≤ ((Finset.univ.image φ).card : ℝ) := by
    have : (Fintype.card (Cell mc) : ℝ) ≤ 2 * ((Finset.univ.image φ).card : ℝ) := by exact_mod_cast half
    linarith
  have s1 : ((Finset.univ.image φ).card : ℝ) * b ≤ ∑ p ∈ Finset.univ.image φ, f p.1 p.2 := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun p hp => ?_
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hp
    exact hf _ _ (hbad c)
  have s2 : ∑ p ∈ Finset.univ.image φ, f p.1 p.2 ≤ ∑ z, ∑ I, f z I := by
    rw [← Fintype.sum_prod_type']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => f0 _ _
  exact (mul_le_mul_of_nonneg_right half' b0).trans (s1.trans s2)

end Count

/-! ### The action -/

section Act
variable {n : Lat3.Tor} [∀ i, NeZero (n i)] (x : Datum Lg)

/-- With `p ≥ 0` the local term is at most `η` on every cube configuration. -/
theorem omega_le (hp : 0 ≤ x.p) (hg : 0 ≤ x.g) (c : Lat3.CubeLink x.R → G) : |x.d.ω c| ≤ x.η := by
  by_cases h : ∀ w I, Lat3.plaqInCube x.R w I → Lg.dist1 (Lat3.holC c w I) < 1 / 4 ∧
      ‖Lat3.Fhol Lg (Lat3.holC c w I)‖ ≤ x.p * x.g
  · exact x.d.ω_bound h
  · rw [x.d.ω_default h]
    refine x.d.ω_bound fun w I _ => ?_
    have e : Lat3.holC (fun _ : Lat3.CubeLink x.R => (1 : G)) w I = 1 := by
      have e1 : ∀ p, Lat3.extC (fun _ : Lat3.CubeLink x.R => (1 : G)) p = 1 := fun p => by
        unfold Lat3.extC; split_ifs <;> rfl
      simp [Lat3.holC, e1]
    rw [e, Lg.dist1_one]
    refine ⟨by norm_num, ?_⟩
    have : Lat3.Fhol Lg (1 : G) = 0 := by simp [Lat3.Fhol, Lg.dist1_one, Lg.Log_one]
    rw [this, norm_zero]
    exact mul_nonneg hp hg

/-- If every `‖F_P‖ ≤ b` then `|Φ| ≤ # (9 (2R+1)³ κ b² / (2g²) + η)`. -/
theorem act_le (hp : 0 ≤ x.p) (hg : 0 < x.g) (U : Lat3.Conf n G) (b : ℝ) (b0 : 0 ≤ b)
    (hb : ∀ z I, ‖Lat3.Fch Lg U z I‖ ≤ b) :
    |x.act Lg n U| ≤ (Fintype.card (Lat3.Site n) : ℝ)
      * (9 * (2 * (x.R : ℝ) + 1) ^ 3 * x.κ * b ^ 2 / (2 * x.g ^ 2) + x.η) := by
  have hm := x.d.m_ok
  have κ1 := hm.one_le
  have hfin : ∀ z I J, ∑ᶠ d : Fin 3 → ℤ, x.d.m I J d * inner ℝ (Lat3.Fch Lg U z I)
        (Lg.Ad (Lat3.Tst U z d) (Lat3.Fch Lg U (z + Lat3.dsp n d) J)) =
      ∑ d ∈ Lat3.Cube7.Bx x.R, x.d.m I J d * inner ℝ (Lat3.Fch Lg U z I)
        (Lg.Ad (Lat3.Tst U z d) (Lat3.Fch Lg U (z + Lat3.dsp n d) J)) := by
    intro z I J
    refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
    rw [Function.mem_support] at hd
    have : x.d.m I J d ≠ 0 := left_ne_zero_of_mul hd
    by_contra hc
    exact this (Lat3.Cov.kernel_support_bx hm I J d hc)
  have card : ((Lat3.Cube7.Bx x.R).card : ℝ) = (2 * (x.R : ℝ) + 1) ^ 3 := by
    rw [Lat3.Cube7.card_Bx]; push_cast; ring
  have term : ∀ z I J, |∑ d ∈ Lat3.Cube7.Bx x.R, x.d.m I J d * inner ℝ (Lat3.Fch Lg U z I)
        (Lg.Ad (Lat3.Tst U z d) (Lat3.Fch Lg U (z + Lat3.dsp n d) J))|
      ≤ (2 * (x.R : ℝ) + 1) ^ 3 * (x.κ * b ^ 2) := by
    intro z I J
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← card, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun d _ => ?_
    rw [abs_mul]
    refine mul_le_mul (Lat3.Cov.abs_m_le hm I J d) ?_ (abs_nonneg _) (by linarith)
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, sq]
    exact mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) b0
  have om : |∑ y : Lat3.Site n, Lat3.omegaAt x.d.ω U y| ≤ (Fintype.card (Lat3.Site n) : ℝ) * x.η := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.card_univ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun y _ => omega_le Lg x hp hg.le _
  have quad : |∑ z : Lat3.Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Lat3.Cube7.Bx x.R,
        x.d.m I J d * inner ℝ (Lat3.Fch Lg U z I)
          (Lg.Ad (Lat3.Tst U z d) (Lat3.Fch Lg U (z + Lat3.dsp n d) J))|
      ≤ (Fintype.card (Lat3.Site n) : ℝ) * (9 * ((2 * (x.R : ℝ) + 1) ^ 3 * (x.κ * b ^ 2))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.card_univ, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun z _ => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have row : ∀ I : Fin 3, |∑ J : Fin 3, ∑ d ∈ Lat3.Cube7.Bx x.R, x.d.m I J d * inner ℝ (Lat3.Fch Lg U z I)
          (Lg.Ad (Lat3.Tst U z d) (Lat3.Fch Lg U (z + Lat3.dsp n d) J))|
        ≤ 3 * ((2 * (x.R : ℝ) + 1) ^ 3 * (x.κ * b ^ 2)) := fun I => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun J _ => term z I J).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    refine (Finset.sum_le_sum fun I _ => row I).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  unfold Datum.act Lat3.Phi
  simp only [hfin]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * x.g ^ 2))]
  refine (add_le_add (mul_le_mul_of_nonneg_left quad (by positivity)) om).trans_eq ?_
  ring

theorem Fch_le_two_pi (U : Lat3.Conf n G) (z : Lat3.Site n) (I : Fin 3) :
    ‖Lat3.Fch Lg U z I‖ ≤ Lg.ρ * Real.pi := by
  unfold Lat3.Fch Lat3.Fhol
  split_ifs with h
  · exact Lg.Log_le _ h
  · rw [norm_zero]
    exact le_trans (norm_nonneg _) (Lg.Log_le 1 (by rw [Lg.dist1_one]; norm_num))

end Act

/-! ### 8b -/

/-- **C8b.** At one level, with the upper bound (Up) and the lower bound (Lo) with the same `c'`: the
relative measure of "every cube has a bad face" is at most
`(C κ̂^{D₀} (κ(R+1))^{6 D₀})^# g^{-D₀(2 ℓ₂ ℓ₃ + 1)} exp(-# q²/(4κ̂))`, with `C` depending on the group
only. -/
theorem onelevel_bound {d : G → ℝ} {D0 : ℕ} (V : VolData Lg d D0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (mc : Fin 3 → ℕ) [∀ i, NeZero (mc i)] (n : Lat3.Tor) [∀ i, NeZero (n i)],
      (∀ i, n i = 2 * mc i) →
      ∀ (ν : Measure (Lat3.Conf n G)) [IsFiniteMeasure ν] (Z c' g κh q : ℝ) (x : Datum Lg),
        ν.real univ ≤ Z → 0 < g → g ≤ 1 → 1 ≤ κh → 0 ≤ q → x.g = g → 0 ≤ x.p → x.η ≤ 1 →
        -- (Up)
        (∀ A : Set (Lat3.Conf n G), MeasurableSet A → ν A ≤ ∫⁻ U in A, ENNReal.ofReal
          ({U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4}.indicator
            (fun U => Real.exp (-c' * cells n + cells n
              - (1 / (κh * g ^ 2)) * ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2)) U) ∂(Lat3.eta n G)) →
        -- (Lo)
        (∀ A : Set (Lat3.Conf n G), MeasurableSet A → A ⊆ Lat3.Dgood Lg n q g →
          ENNReal.ofReal (Real.exp (-1)) * ∫⁻ U in A, ENNReal.ofReal
            (Real.exp (-c' * cells n - x.act Lg n U)) ∂(Lat3.eta n G) ≤ ν A) →
        ν.real (AllBad mc (gset Lg q g)) / Z
          ≤ (C * κh ^ D0 * (x.κ * ((x.R : ℝ) + 1)) ^ (6 * D0)) ^ cells n
            * (g ^ (D0 * (2 * n 1 * n 2 + 1)))⁻¹
            * Real.exp (-((cells n : ℝ) * q ^ 2 / (4 * κh))) := by
  obtain ⟨Ca, Ca1, hA⟩ := V.vol5a
  obtain ⟨Cb, Cb1, hB⟩ := V.vol5b
  set C : ℝ := Real.exp 4 * Ca ^ 2 * Cb ^ 3 * 2 ^ D0 * 100 ^ (3 * D0) with hCd
  have Ca0 : (0 : ℝ) ≤ Ca := by linarith
  have Cb0 : (0 : ℝ) < Cb := by linarith
  have e4 : Real.exp 4 ≤ C := by
    have h1 : (1 : ℝ) ≤ Ca ^ 2 * Cb ^ 3 * 2 ^ D0 * 100 ^ (3 * D0) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ Ca1) (one_le_pow₀ Cb1)) (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num))
    calc Real.exp 4 = Real.exp 4 * 1 := (mul_one _).symm
      _ ≤ Real.exp 4 * (Ca ^ 2 * Cb ^ 3 * 2 ^ D0 * 100 ^ (3 * D0)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = C := by rw [hCd]; ring
  have C1 : 1 ≤ C := le_trans (Real.one_le_exp (by norm_num)) e4
  refine ⟨C, C1, fun mc _ n _ hn ν _ Z c' g κh q x hZ g0 g1 hκ q0 hxg hp hη Up Lo => ?_⟩
  classical
  have hM : ∀ i, n i = 1 * ctor mc i := fun i => by rw [one_mul]; exact hn i
  have cardS : Fintype.card (Lat3.Site n) = cells n := by
    simp [Lat3.Site, cells, Fintype.card_pi, Fin.prod_univ_three]
  have cardC : Fintype.card (Cell mc) = cells n := by
    simp [cells, Fintype.card_pi, Fin.prod_univ_three, hn]
  set N := cells n with hNd
  have N1 : 1 ≤ N := by rw [← cardS]; exact Fintype.card_pos
  have n2 : ∀ i, 2 ≤ n i := fun i => by
    rw [hn i]; have := NeZero.pos (mc i); omega
  have n12 : n 1 * n 2 ≤ N := by
    rw [hNd]; unfold cells
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (NeZero.pos (n 0))
  have κ1 : 1 ≤ x.κ := x.d.m_ok.one_le
  set k : ℝ := x.κ * ((x.R : ℝ) + 1) with hk
  have k1 : 1 ≤ k := one_le_mul_of_one_le_of_one_le κ1 (by
    have : (0 : ℝ) ≤ x.R := Nat.cast_nonneg _
    linarith)
  have Z0' : 0 ≤ Z := le_trans measureReal_nonneg hZ
  have ratio1 : ν.real (AllBad mc (gset Lg q g)) / Z ≤ 1 :=
    div_le_one_of_le₀ (le_trans (measureReal_mono (subset_univ _)) hZ) Z0'
  have gi : (1 : ℝ) ≤ (g ^ (D0 * (2 * n 1 * n 2 + 1)))⁻¹ :=
    one_le_inv_iff₀.2 ⟨pow_pos g0 _, pow_le_one₀ g0.le g1⟩
  have κp : (1 : ℝ) ≤ κh ^ D0 := one_le_pow₀ hκ
  have kp : (1 : ℝ) ≤ k ^ (6 * D0) := one_le_pow₀ k1
  have eexp : Real.exp (-((N : ℝ) * q ^ 2 / (4 * κh))) = Real.exp (-(q ^ 2 / (4 * κh))) ^ N := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rcases lt_or_ge q 1 with hq | hq
  · -- small thresholds: the right side is at least `1`
    refine ratio1.trans ?_
    rw [eexp]
    have base : 1 ≤ C * κh ^ D0 * k ^ (6 * D0) * Real.exp (-(q ^ 2 / (4 * κh))) := by
      have h1 : q ^ 2 / (4 * κh) ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]
        have : q ^ 2 ≤ 1 := pow_le_one₀ q0 hq.le
        linarith
      have h2 : 1 ≤ C * Real.exp (-(q ^ 2 / (4 * κh))) := by
        have h3 : Real.exp 4 * Real.exp (-4) = 1 := by rw [← Real.exp_add]; norm_num
        rw [← h3]
        exact mul_le_mul e4 (Real.exp_le_exp.2 (neg_le_neg h1)) (Real.exp_pos _).le (by linarith)
      have h4 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 κp) kp
      calc (1 : ℝ) ≤ C * Real.exp (-(q ^ 2 / (4 * κh))) * κh ^ D0 * k ^ (6 * D0) := h4
        _ = _ := by ring
    have h5 := one_le_pow₀ (n := N) base
    rw [mul_pow] at h5
    have h6 : (1 : ℝ) ≤ (C * κh ^ D0 * k ^ (6 * D0)) ^ N * Real.exp (-(q ^ 2 / (4 * κh))) ^ N
        * (g ^ (D0 * (2 * n 1 * n 2 + 1)))⁻¹ := one_le_mul_of_one_le_of_one_le h5 gi
    exact h6.trans_eq (by ring)
  -- the main case
  set σ : ℝ := g * Real.sqrt (2 * κh) with hσ
  have sq1 : 1 ≤ Real.sqrt (2 * κh) := Real.one_le_sqrt.2 (by linarith)
  have σ0 : 0 < σ := mul_pos g0 (lt_of_lt_of_le one_pos sq1)
  have σ2 : σ ^ 2 = 2 * κh * g ^ 2 := by
    rw [hσ, mul_pow, Real.sq_sqrt (by linarith)]; ring
  set P : ℝ := 100 * k ^ 2 with hP
  have P100 : 100 ≤ P := by
    have : 1 ≤ k ^ 2 := one_le_pow₀ k1
    rw [hP]; linarith
  have P0' : 0 < P := by linarith
  set σb : ℝ := g / P with hσb
  have σb0 : 0 < σb := div_pos g0 P0'
  have σb1 : σb ≤ 1 := (div_le_one P0').2 (by linarith)
  -- numerator
  set I : ℝ := ∫ U in {U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4},
    Real.exp (-(σ ^ 2)⁻¹ * ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2) ∂(Lat3.eta n G) with hI
  haveI : IsProbabilityMeasure (Lat3.eta n G) := by unfold Lat3.eta; infer_instance
  have mS : Measurable (fun U : Lat3.Conf n G => ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2) :=
    Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun I _ =>
      (Lat3.measurable_Fch Lg z I).norm.pow_const 2
  have mchart : MeasurableSet {U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun I =>
      measurableSet_lt (Lg.dist1_cont.measurable.comp (measurable_hol n z I)) measurable_const
  have le1 : ∀ U : Lat3.Conf n G,
      Real.exp (-(σ ^ 2)⁻¹ * ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2) ≤ 1 := fun U => by
    refine Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) ?_)
    exact Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun I _ => sq_nonneg _
  have iI : Integrable (fun U : Lat3.Conf n G =>
      Real.exp (-(σ ^ 2)⁻¹ * ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2)) (Lat3.eta n G) :=
    Integrable.of_bound (Real.measurable_exp.comp (mS.const_mul _)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact le1 U)
  set e2 : ℕ := 2 * N - 2 * n 1 * n 2 with he2
  have Ibound : I ≤ (Ca * σ ^ D0) ^ e2 := by
    rcases le_or_gt σ 1 with h | h
    · have := hA n n2 σ σ0 h
      rwa [cardS, ← he2] at this
    · have I1 : I ≤ 1 := by
        refine (setIntegral_le_integral iI
          (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le)).trans ?_
        refine (integral_mono iI (integrable_const 1) le1).trans_eq ?_
        rw [integral_const, probReal_univ, one_smul]
      exact I1.trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le Ca1 (one_le_pow₀ h.le)))
  set K : ℝ := Real.exp (-c' * N + N - (N : ℝ) * q ^ 2 / (4 * κh)) with hKd
  have K0 : 0 < K := Real.exp_pos _
  have num : ν.real (AllBad mc (gset Lg q g)) ≤ K * I := by
    have mBad : MeasurableSet (AllBad (n := n) mc (gset Lg q g)) := by
      unfold AllBad
      simp only [setOf_forall, setOf_exists]
      refine MeasurableSet.iInter fun c => MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun I => ?_
      refine (MeasurableSet.const _).inter ?_
      exact (measurable_hol n z I) (invariant_gset Lg q g).meas.compl
    have pt : ∀ U ∈ AllBad mc (gset Lg q g),
        ENNReal.ofReal ({U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4}.indicator
          (fun U => Real.exp (-c' * N + N - (1 / (κh * g ^ 2)) * ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2)) U)
        ≤ ENNReal.ofReal K * {U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4}.indicator
          (fun U => ENNReal.ofReal
            (Real.exp (-(σ ^ 2)⁻¹ * ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2))) U := by
      intro U hU
      by_cases h : U ∈ {U : Lat3.Conf n G | ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4}
      · rw [indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul K0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hKd, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        set S := ∑ z, ∑ I, ‖Lat3.Fch Lg U z I‖ ^ 2 with hS
        have low : (N : ℝ) / 2 * (q * g) ^ 2 ≤ S := by
          rw [← cardC]
          refine sum_allBad (mc := mc) hM (gset Lg q g) U hU (fun z I => ‖Lat3.Fch Lg U z I‖ ^ 2)
            (fun z I => sq_nonneg _) _ (sq_nonneg _) fun z I hb => ?_
          have d1 := h z I
          have : q * g < ‖Lat3.Fhol Lg (Lat3.hol U z I)‖ := by
            by_contra hc
            exact hb ⟨d1, not_lt.1 hc⟩
          exact pow_le_pow_left₀ (mul_nonneg q0 g0.le) this.le 2
        have e1 : (1 / (κh * g ^ 2)) * S = (σ ^ 2)⁻¹ * S + (σ ^ 2)⁻¹ * S := by
          rw [σ2]; field_simp; ring
        have e2' : (N : ℝ) * q ^ 2 / (4 * κh) ≤ (σ ^ 2)⁻¹ * S := by
          have h1 := mul_le_mul_of_nonneg_left low (inv_nonneg.2 (sq_nonneg σ))
          refine le_trans (le_of_eq ?_) h1
          rw [σ2]; field_simp; ring
        rw [e1, neg_mul (σ ^ 2)⁻¹ S]
        linarith
      · rw [indicator_of_notMem h, ENNReal.ofReal_zero]
        exact zero_le
    have h1 : ν (AllBad mc (gset Lg q g)) ≤ ENNReal.ofReal (K * I) := by
      refine (Up _ mBad).trans ((setLIntegral_mono
        (((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (mS.const_mul _))).indicator
          mchart).const_mul _) pt).trans ((setLIntegral_le_lintegral _ _).trans_eq ?_))
      rw [lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (mS.const_mul _))).indicator mchart),
        lintegral_indicator mchart, ENNReal.ofReal_mul K0.le, hI,
        ofReal_integral_eq_lintegral_ofReal iI.restrict
          (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le)]
      rfl
    have I0 : 0 ≤ I := integral_nonneg fun U => (Real.exp_pos _).le
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg K0.le I0) h1
  -- denominator
  set D := Lat3.Dgood Lg n q g with hD
  have mD : MeasurableSet D := measurableSet_Dgood Lg n q g
  set f : Lat3.Conf n G → ℝ := D.indicator (fun U => Real.exp (-(x.act Lg n U))) with hf
  have mact : Measurable (fun U : Lat3.Conf n G => x.act Lg n U) :=
    Lat3.measurable_Phi Lg V.est x.g x.κ x.d.m x.d.m_ok x.d.ω x.d.ω_meas
  have mf : Measurable f := (Real.measurable_exp.comp mact.neg).indicator mD
  have xg0 : 0 < x.g := by rw [hxg]; exact g0
  have if_ : Integrable f (Lat3.eta n G) := by
    set F : ℝ := Lg.ρ * Real.pi with hF
    have F0 : 0 ≤ F := le_trans (norm_nonneg _) (Lg.Log_le 1 (by rw [Lg.dist1_one]; norm_num))
    set B : ℝ := (Fintype.card (Lat3.Site n) : ℝ)
      * (9 * (2 * (x.R : ℝ) + 1) ^ 3 * x.κ * F ^ 2 / (2 * x.g ^ 2) + x.η) with hBd
    have bnd : ∀ U : Lat3.Conf n G, ‖f U‖ ≤ Real.exp B := by
      intro U
      have a : |x.act Lg n U| ≤ B := act_le Lg x hp xg0 U F F0 (fun z I => Fch_le_two_pi Lg U z I)
      have fle : f U ≤ Real.exp (-(x.act Lg n U)) :=
        indicator_le_self' (fun _ _ => (Real.exp_pos _).le) U
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)]
      exact fle.trans (Real.exp_le_exp.2 ((neg_le_abs _).trans a))
    exact Integrable.of_bound mf.aestronglyMeasurable (Real.exp B) (Filter.Eventually.of_forall bnd)
  have f0 : ∀ U, 0 ≤ f U := fun U => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have fg : ∀ (h : Lat3.Site n → G) U, f (Lat3.gact h U) = f U := by
    intro h U
    have m1 : Lat3.gact h U ∈ D ↔ U ∈ D := by
      rw [hD, mem_Dgood_iff, mem_Dgood_iff]
      refine forall_congr' fun z => forall_congr' fun I => ?_
      rw [Lat3.hol_gauge]
      exact (invariant_gset Lg q g).conj _ _
    have a1 : x.act Lg n (Lat3.gact h U) = x.act Lg n U :=
      Lat3.Phi_gauge Lg x.g x.d.m x.d.ω x.d.ω_gauge h U
    by_cases hU : U ∈ D
    · rw [hf, indicator_of_mem (m1.2 hU), indicator_of_mem hU, a1]
    · rw [hf, indicator_of_notMem (mt m1.1 hU), indicator_of_notMem hU]
  have small : ∀ U : Lat3.Conf n G, (∀ l, d (U l) ≤ σb) → Real.exp (-(2 * N)) ≤ f U := by
    intro U hU
    have link : ∀ l, Lg.dist1 (U l) ≤ σb := fun l => (V.chord_le _).trans (hU l)
    have s100 : σb ≤ 1 / 100 := by
      rw [hσb, div_le_iff₀ P0']; linarith
    have plaq : ∀ z I, Lg.dist1 (Lat3.hol U z I) ≤ 4 * σb := by
      intro z I
      unfold Lat3.hol
      have h1 := link (z, (Lat3.planeDirs I).1)
      have h2 := link (Lat3.shift (Lat3.planeDirs I).1 z, (Lat3.planeDirs I).2)
      have h3 := link (Lat3.shift (Lat3.planeDirs I).2 z, (Lat3.planeDirs I).1)
      have h4 := link (z, (Lat3.planeDirs I).2)
      rw [← Lg.dist1_inv (U (Lat3.shift (Lat3.planeDirs I).2 z, (Lat3.planeDirs I).1))] at h3
      rw [← Lg.dist1_inv (U (z, (Lat3.planeDirs I).2))] at h4
      refine (V.dist1_mul _ _).trans ?_
      have a := V.dist1_mul (U (z, (Lat3.planeDirs I).1) * U (Lat3.shift (Lat3.planeDirs I).1 z,
        (Lat3.planeDirs I).2)) (U (Lat3.shift (Lat3.planeDirs I).2 z, (Lat3.planeDirs I).1))⁻¹
      have b := V.dist1_mul (U (z, (Lat3.planeDirs I).1))
        (U (Lat3.shift (Lat3.planeDirs I).1 z, (Lat3.planeDirs I).2))
      linarith
    have chart : ∀ z I, Lg.dist1 (Lat3.hol U z I) < 1 / 4 := fun z I =>
      lt_of_le_of_lt (plaq z I) (by linarith)
    have F : ∀ z I, ‖Lat3.Fch Lg U z I‖ ≤ 16 * σb := by
      intro z I
      unfold Lat3.Fch Lat3.Fhol
      rw [if_pos (chart z I)]
      refine (V.log_chord _ (chart z I)).trans ?_
      calc Real.pi * Lg.dist1 (Lat3.hol U z I) ≤ 4 * (4 * σb) :=
            mul_le_mul Real.pi_le_four (plaq z I) (Lg.dist1_nonneg _) (by norm_num)
        _ = 16 * σb := by ring
    have inD : U ∈ D := by
      intro z I
      refine ⟨chart z I, (F z I).trans ?_⟩
      have h1 : 16 * σb ≤ g := by
        rw [hσb, ← mul_div_assoc, div_le_iff₀ P0', mul_comm g]
        exact mul_le_mul_of_nonneg_right (by linarith) g0.le
      exact h1.trans (le_mul_of_one_le_left g0.le hq)
    have a := act_le Lg x hp xg0 U (16 * σb) (by positivity) F
    have a2 : x.act Lg n U ≤ 2 * N := by
      refine (le_abs_self _).trans (a.trans ?_)
      rw [cardS]
      have main : 9 * (2 * (x.R : ℝ) + 1) ^ 3 * x.κ * (16 * σb) ^ 2 / (2 * x.g ^ 2) ≤ 1 := by
        have e : 9 * (2 * (x.R : ℝ) + 1) ^ 3 * x.κ * (16 * σb) ^ 2 / (2 * x.g ^ 2)
            = 1152 * (2 * (x.R : ℝ) + 1) ^ 3 * x.κ / P ^ 2 := by
          rw [hxg, hσb]; field_simp; ring
        rw [e, div_le_one (pow_pos P0' 2)]
        have R0 : (0 : ℝ) ≤ x.R := Nat.cast_nonneg _
        have h1 : (2 * (x.R : ℝ) + 1) ^ 3 ≤ 8 * ((x.R : ℝ) + 1) ^ 3 := by
          have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (x.R : ℝ) + 1)
            (by linarith : 2 * (x.R : ℝ) + 1 ≤ 2 * ((x.R : ℝ) + 1)) 3
          refine this.trans_eq ?_
          ring
        have h2 : ((x.R : ℝ) + 1) ^ 3 * x.κ ≤ k ^ 4 := by
          have r1 : (1 : ℝ) ≤ (x.R : ℝ) + 1 := by linarith
          have h3 : ((x.R : ℝ) + 1) ^ 3 * x.κ ≤ ((x.R : ℝ) + 1) ^ 4 * x.κ ^ 4 :=
            mul_le_mul (pow_le_pow_right₀ r1 (by norm_num)) (le_self_pow₀ κ1 (by norm_num))
              (by linarith) (by positivity)
          refine h3.trans_eq ?_
          rw [hk]; ring
        have k4 : 0 ≤ k ^ 4 := by positivity
        calc 1152 * (2 * (x.R : ℝ) + 1) ^ 3 * x.κ ≤ 1152 * (8 * ((x.R : ℝ) + 1) ^ 3) * x.κ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by linarith)
          _ = 9216 * (((x.R : ℝ) + 1) ^ 3 * x.κ) := by ring
          _ ≤ 10000 * k ^ 4 := mul_le_mul (by norm_num) h2 (by positivity) (by norm_num)
          _ = P ^ 2 := by rw [hP]; ring
      have := mul_le_mul_of_nonneg_left (add_le_add main hη) (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      refine this.trans_eq ?_
      ring
    rw [hf, indicator_of_mem inD]
    exact Real.exp_le_exp.2 (neg_le_neg a2)
  have vol := hB n σb σb0 σb1 f (Real.exp (-(2 * N))) if_ mf f0 fg small
  rw [cardS] at vol
  set J : ℝ := Real.exp (-(2 * N)) * (σb ^ D0 / Cb) ^ (2 * N + 1) with hJ
  have J0 : 0 < J := mul_pos (Real.exp_pos _) (pow_pos (div_pos (pow_pos σb0 _) Cb0) _)
  set L : ℝ := Real.exp (-1) * Real.exp (-c' * N) * J with hL
  have L0 : 0 < L := mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) J0
  have den : L ≤ Z := by
    have h1 := Lo D mD Set.Subset.rfl
    have e : ∫⁻ U in D, ENNReal.ofReal (Real.exp (-c' * N - x.act Lg n U)) ∂(Lat3.eta n G)
        = ENNReal.ofReal (Real.exp (-c' * N) * ∫ U, f U ∂(Lat3.eta n G)) := by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
        ofReal_integral_eq_lintegral_ofReal if_ (Filter.Eventually.of_forall f0),
        ← lintegral_const_mul _ mf.ennreal_ofReal, ← lintegral_indicator mD]
      refine lintegral_congr fun U => ?_
      by_cases hU : U ∈ D
      · rw [indicator_of_mem hU, hf, indicator_of_mem hU, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, sub_eq_add_neg]
      · rw [indicator_of_notMem hU, hf, indicator_of_notMem hU, ENNReal.ofReal_zero, mul_zero]
    rw [e, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
    have h2 : ENNReal.ofReal L ≤ ν D := by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
      rw [hL, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left vol (Real.exp_pos _).le)
        (Real.exp_pos _).le
    have h3 := ENNReal.toReal_mono (measure_ne_top ν D) h2
    rw [ENNReal.toReal_ofReal L0.le] at h3
    exact h3.trans (le_trans (measureReal_mono (subset_univ _)) hZ)
  -- the quotient
  have I0 : 0 ≤ I := integral_nonneg fun U => (Real.exp_pos _).le
  have quo : ν.real (AllBad mc (gset Lg q g)) / Z ≤ K * (Ca * σ ^ D0) ^ e2 / L :=
    div_le_div₀ (mul_nonneg K0.le (pow_nonneg (mul_nonneg Ca0 (pow_nonneg σ0.le _)) _))
      (num.trans (mul_le_mul_of_nonneg_left Ibound K0.le)) L0 den
  refine quo.trans ?_
  rw [div_le_iff₀ L0, eexp]
  -- collect the powers
  set m : ℕ := n 1 * n 2 with hm
  have e2m : e2 + 2 * m = 2 * N := by
    have h : 2 * n 1 * n 2 = 2 * m := by rw [hm, mul_assoc]
    rw [he2, h]; omega
  have expo : D0 * (2 * n 1 * n 2 + 1) = D0 * (2 * m + 1) := by rw [hm, mul_assoc]
  rw [expo]
  have s1 : (Ca * σ ^ D0) ^ e2 ≤ Ca ^ (2 * N) * g ^ (D0 * e2) * (2 ^ D0 * κh ^ D0) ^ N := by
    have sq2 : Real.sqrt (2 * κh) ^ (D0 * e2) ≤ (2 ^ D0 * κh ^ D0) ^ N := by
      have h1 : Real.sqrt (2 * κh) ^ (D0 * e2) ≤ Real.sqrt (2 * κh) ^ (D0 * (2 * N)) :=
        pow_le_pow_right₀ sq1 (Nat.mul_le_mul_left _ (by omega))
      refine h1.trans_eq ?_
      rw [show D0 * (2 * N) = 2 * (D0 * N) by ring, pow_mul, Real.sq_sqrt (by linarith),
        ← mul_pow 2 κh, ← pow_mul]
    rw [mul_pow, ← pow_mul, hσ, mul_pow, ← mul_assoc]
    refine mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ Ca1 (by omega))
      (pow_nonneg g0.le _)) sq2 (pow_nonneg (Real.sqrt_nonneg _) _)
      (mul_nonneg (pow_nonneg Ca0 _) (pow_nonneg g0.le _))
  have gpow : g ^ (D0 * e2) = g ^ (D0 * (2 * N + 1)) * (g ^ (D0 * (2 * m + 1)))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ g0.ne'), ← pow_add]
    congr 1
    have : D0 * e2 + D0 * (2 * m + 1) = D0 * (e2 + 2 * m + 1) := by ring
    rw [this, e2m]
  have Jeq : J = Real.exp (-(2 * N)) * (g ^ (D0 * (2 * N + 1)) / (P ^ (D0 * (2 * N + 1))
      * Cb ^ (2 * N + 1))) := by
    rw [hJ, hσb, div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, div_div]
  have PC : P ^ (D0 * (2 * N + 1)) * Cb ^ (2 * N + 1)
      ≤ (100 ^ (3 * D0) * k ^ (6 * D0) * Cb ^ 3) ^ N := by
    have h1 : P ^ (D0 * (2 * N + 1)) ≤ P ^ (D0 * (3 * N)) :=
      pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ (by omega))
    have h2 : Cb ^ (2 * N + 1) ≤ Cb ^ (3 * N) := pow_le_pow_right₀ Cb1 (by omega)
    refine (mul_le_mul h1 h2 (pow_nonneg Cb0.le _) (pow_nonneg P0'.le _)).trans_eq ?_
    have e : P ^ (D0 * (3 * N)) = 100 ^ (D0 * (3 * N)) * k ^ (2 * (D0 * (3 * N))) := by
      rw [pow_mul k, ← mul_pow, ← hP]
    rw [e, mul_pow (100 ^ (3 * D0) * k ^ (6 * D0)), mul_pow (100 ^ (3 * D0) : ℝ),
      ← pow_mul (100 : ℝ), ← pow_mul k, ← pow_mul Cb]
    ring
  have PC0 : 0 < P ^ (D0 * (2 * N + 1)) * Cb ^ (2 * N + 1) :=
    mul_pos (pow_pos P0' _) (pow_pos Cb0 _)
  have expb : Real.exp N * Real.exp 1 * Real.exp (2 * N) ≤ Real.exp 4 ^ N := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have : (1 : ℝ) ≤ N := by exact_mod_cast N1
    linarith
  set E := Real.exp (-(q ^ 2 / (4 * κh))) with hEd
  have Kf : K = Real.exp (-c' * N) * Real.exp N * E ^ N := by
    rw [hKd, ← eexp, ← Real.exp_add, ← Real.exp_add, ← sub_eq_add_neg]
  set T : ℝ := (g ^ (D0 * (2 * m + 1)))⁻¹ with hT
  have T0 : 0 ≤ T := inv_nonneg.2 (pow_nonneg g0.le _)
  set X : ℝ := Real.exp (-c' * N) * E ^ N * g ^ (D0 * (2 * N + 1)) * T with hX
  have X0 : 0 ≤ X := mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (Real.exp_pos _).le _)) (pow_nonneg g0.le _)) T0
  set W : ℝ := Ca ^ (2 * N) * (2 ^ D0 * κh ^ D0) ^ N with hW
  have W0 : 0 ≤ W := by
    have : (0 : ℝ) ≤ κh := by linarith
    positivity
  have lhs : K * (Ca * σ ^ D0) ^ e2 ≤ X * (W * Real.exp N) := by
    refine (mul_le_mul_of_nonneg_left s1 K0.le).trans_eq ?_
    rw [Kf, gpow, hX, hW]
    ring
  set Y : ℝ := P ^ (D0 * (2 * N + 1)) * Cb ^ (2 * N + 1) with hY
  have rhs : (C * κh ^ D0 * k ^ (6 * D0)) ^ N * T * E ^ N * L
      = X * ((C * κh ^ D0 * k ^ (6 * D0)) ^ N * (Real.exp (-1) * Real.exp (-(2 * N)) / Y)) := by
    rw [hL, Jeq, hX]
    ring
  have goal : W * Real.exp N
      ≤ (C * κh ^ D0 * k ^ (6 * D0)) ^ N * (Real.exp (-1) * Real.exp (-(2 * N)) / Y) := by
    have inv : Real.exp (-1) * Real.exp (-(2 * N))
        = (Real.exp 1 * Real.exp (2 * N))⁻¹ := by
      rw [mul_inv, ← Real.exp_neg, ← Real.exp_neg]
    have d0 : 0 < Real.exp 1 * Real.exp (2 * N) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    rw [inv, ← mul_div_assoc, ← div_eq_mul_inv, div_div, le_div_iff₀ (mul_pos d0 PC0)]
    have κ0 : (0 : ℝ) ≤ κh := by linarith
    calc W * Real.exp N * (Real.exp 1 * Real.exp (2 * N) * Y)
        = W * ((Real.exp N * Real.exp 1 * Real.exp (2 * N)) * Y) := by ring
      _ ≤ W * (Real.exp 4 ^ N * (100 ^ (3 * D0) * k ^ (6 * D0) * Cb ^ 3) ^ N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul expb PC PC0.le (pow_nonneg (Real.exp_pos _).le _)) W0
      _ = (C * κh ^ D0 * k ^ (6 * D0)) ^ N := by
          rw [hW, hCd, pow_mul Ca, ← mul_pow (Ca ^ 2), ← mul_pow (Real.exp 4), ← mul_pow]
          congr 1
          ring
  rw [rhs]
  exact lhs.trans (mul_le_mul_of_nonneg_left goal X0)

/-! ### The data of `U(1)` and `SU(2)` -/

theorem volData_U1 : VolData Lat3.lieU1 Gauss.dist1 1 where
  vol5a := vol5a_U1
  vol5b := vol5b_U1
  chord_le g := Gauss.norm_sub_one_le_dist1 g
  dist1_mul a b := by
    show ‖((a * b : Circle) : ℂ) - 1‖ ≤ ‖(a : ℂ) - 1‖ + ‖(b : ℂ) - 1‖
    have e : ((a * b : Circle) : ℂ) - 1 = (a : ℂ) * ((b : ℂ) - 1) + ((a : ℂ) - 1) := by
      rw [Circle.coe_mul]; ring
    rw [e]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Circle.norm_coe, one_mul, add_comm]
  log_chord g _ := by
    show ‖Complex.arg (g : ℂ)‖ ≤ Real.pi * ‖(g : ℂ) - 1‖
    have h := dist1_le_chord g
    refine le_trans (le_of_eq (Real.norm_eq_abs _)) (le_trans h ?_)
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (norm_nonneg _)
  est := Lat3.lieEst2U1

theorem volData_SU2 : VolData Lat3.lieSU2 Gauss.dist2 3 where
  vol5a := vol5a_SU2
  vol5b := vol5b_SU2
  chord_le g := Gauss.norm_sub_one_le_dist2 g
  dist1_mul a b := by
    show ‖S3.val (a * b) - 1‖ ≤ ‖S3.val a - 1‖ + ‖S3.val b - 1‖
    have e : S3.val (a * b) - 1 = S3.val a * (S3.val b - 1) + (S3.val a - 1) := by
      rw [S3_val_mul, mul_sub, mul_one]; abel
    rw [e]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, S3.norm_val, one_mul, add_comm]
  log_chord g hg := by
    show ‖Lat3.LieSU2.logq g‖ ≤ Real.pi * ‖S3.val g - 1‖
    rw [Lat3.LieSU2.norm_logq hg]
    exact dist2_le_chord g
  est := Lat3.lieEst2SU2

end UVLean.Rp
