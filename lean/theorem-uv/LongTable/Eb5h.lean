/- Job Eb5: 5d, `|log ℬ_p + 𝒱_p| ≤ C Λ³p₀³√τ` on the good events of the four links. -/
import LongTable.Eb5g
import LongTable.Eb3c

open Finset UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 UVLean.Chain MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp

/-! ### the plaquette potential near `1` -/

theorem quart_cos (t : ℝ) (ht : |t| ≤ 1 / 2) : |2 - 2 * Real.cos t - t ^ 2| ≤ t ^ 4 := by
  have h := Real.cos_bound (show |t| ≤ 1 by linarith)
  have e : 2 - 2 * Real.cos t - t ^ 2 = -2 * (Real.cos t - (1 - t ^ 2 / 2)) := by ring
  have e4 : |t| ^ 4 = t ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [e4] at h
  rw [e, abs_mul]
  have : |(-2 : ℝ)| = 2 := by norm_num
  rw [this]
  have : 0 ≤ t ^ 4 := by positivity
  linarith

theorem f_quart_U1 (g : Circle) (_ : lieU1.dist1 g < 1 / 4) (h : ‖lieU1.Log g‖ ≤ 1 / 2) :
    |U1.f g - ‖lieU1.Log g‖ ^ 2 / lieU1.ρ ^ 2| ≤ ‖lieU1.Log g‖ ^ 4 := by
  change ‖Complex.arg (g : ℂ)‖ ≤ 1 / 2 at h
  show |2 - 2 * (g : ℂ).re - ‖Complex.arg (g : ℂ)‖ ^ 2 / (1 : ℝ) ^ 2|
    ≤ ‖Complex.arg (g : ℂ)‖ ^ 4
  rw [Real.norm_eq_abs] at h ⊢
  have e : (g : ℂ).re = Real.cos (Complex.arg (g : ℂ)) := by
    have h1 := Circle.exp_arg g
    conv_lhs => rw [← h1, Circle.coe_exp]
    exact Complex.exp_ofReal_mul_I_re _
  have e4 : |Complex.arg (g : ℂ)| ^ 4 = Complex.arg (g : ℂ) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [e, one_pow, div_one, sq_abs, e4]
  exact quart_cos _ h

theorem f_quart_SU2 (g : S3) (hg : lieSU2.dist1 g < 1 / 4) (h : ‖lieSU2.Log g‖ ≤ 1 / 2) :
    |SU2.f g - ‖lieSU2.Log g‖ ^ 2 / lieSU2.ρ ^ 2| ≤ ‖lieSU2.Log g‖ ^ 4 := by
  change ‖S3.val g - 1‖ < 1 / 4 at hg
  change ‖LieSU2.logq g‖ ≤ 1 / 2 at h
  show |2 - 2 * (S3.val g).re - ‖LieSU2.logq g‖ ^ 2 / (2 : ℝ) ^ 2| ≤ ‖LieSU2.logq g‖ ^ 4
  have n := LieSU2.norm_logq hg
  have hab := abs_le.1 (LieSU2.re_abs_le g)
  set t := ‖LieSU2.logq g‖ with ht
  have t0 : 0 ≤ t := norm_nonneg _
  have e : (S3.val g).re = Real.cos (t / 2) := by
    rw [n, mul_div_cancel_left₀ _ (two_ne_zero), Real.cos_arccos hab.1 hab.2]
  have q := quart_cos (t / 2) (by rw [abs_of_nonneg (by positivity)]; linarith)
  rw [e, show t ^ 2 / (2 : ℝ) ^ 2 = (t / 2) ^ 2 by ring]
  refine q.trans ?_
  have : 0 ≤ t ^ 4 := by positivity
  nlinarith

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G} {L : ℕ} [NeZero L]

/-- chord length bounds the chart -/
theorem Log_le_chord (hρ : Lg.ρ ≤ 2) (g : G) (hg : Lg.dist1 g < 1 / 4) :
    ‖Lg.Log g‖ ≤ 4 * Lg.dist1 g := by
  have h1 := Lg.norm_Log g hg
  have h2 := Lg.Log_le g hg
  have hρ0 := Lg.ρ_pos
  set x := ‖Lg.Log g‖ / (2 * Lg.ρ) with hx
  have x0 : 0 ≤ x := by positivity
  have x1 : x ≤ Real.pi / 2 := by
    rw [hx, div_le_iff₀ (by positivity)]; linarith
  have s := Real.mul_le_sin x0 x1
  have e : ‖Lg.Log g‖ = 2 * Lg.ρ * x := by rw [hx]; field_simp
  have s2 : 2 / Real.pi * x ≤ Lg.dist1 g / 2 := by rw [h1]; linarith
  have pi4 := Real.pi_lt_four.le
  have pi0 := Real.pi_pos
  have s3 : x ≤ Lg.dist1 g := by
    have : 2 * x ≤ Lg.dist1 g / 2 * Real.pi := by
      have := mul_le_mul_of_nonneg_right s2 pi0.le
      have e2 : 2 / Real.pi * x * Real.pi = 2 * x := by field_simp
      rwa [e2] at this
    have : Lg.dist1 g / 2 * Real.pi ≤ Lg.dist1 g / 2 * 4 :=
      mul_le_mul_of_nonneg_left pi4 (by have := Lg.dist1_nonneg g; linarith)
    linarith
  rw [e]
  exact mul_le_mul (by linarith) s3 x0 (by norm_num)

/-- the holonomy of a perturbed field, in chord length -/
theorem dist_holS {Cc : ℝ} (hC : Chart Lg Cc) (U : Link L → G) (z : Link L → Lg.𝔤) (p : Sites L) :
    Lg.dist1 (holS (fun l => U l * Lg.expo (z l)) p)
      ≤ Lg.dist1 (holS U p)
        + (‖z (p, 0)‖ + ‖z (p + e0, 1)‖ + ‖z (p + e1, 0)‖ + ‖z (p, 1)‖) := by
  unfold holS
  set U1' := U (p, 0); set U2 := U (p + e0, 1); set U3 := U (p + e1, 0); set U4 := U (p, 1)
  set z1 := z (p, 0); set z2 := z (p + e0, 1); set z3 := z (p + e1, 0); set z4 := z (p, 1)
  have e : U1' * Lg.expo z1 * (U2 * Lg.expo z2) * (U3 * Lg.expo z3)⁻¹ * (U4 * Lg.expo z4)⁻¹
      = (U1' * Lg.expo z1 * U1'⁻¹) * ((U1' * U2) * Lg.expo z2 * (U1' * U2)⁻¹)
        * ((U1' * U2) * (Lg.expo z3)⁻¹ * (U1' * U2)⁻¹)
        * ((U1' * U2 * U3⁻¹) * (Lg.expo z4)⁻¹ * (U1' * U2 * U3⁻¹)⁻¹)
        * (U1' * U2 * U3⁻¹ * U4⁻¹) := by group
  rw [e]
  have b : ∀ (h : G) (w : Lg.𝔤), Lg.dist1 (h * Lg.expo w * h⁻¹) ≤ ‖w‖ := fun h w => by
    rw [Lg.dist1_conj]; exact hC.dist_expo w
  have b' : ∀ (h : G) (w : Lg.𝔤), Lg.dist1 (h * (Lg.expo w)⁻¹ * h⁻¹) ≤ ‖w‖ := fun h w => by
    rw [Lg.dist1_conj, Lg.dist1_inv]; exact hC.dist_expo w
  have m := hC.dist_mul
  refine (m _ _).trans ?_
  have h4 := (m _ _).trans (add_le_add ((m _ _).trans (add_le_add
    ((m _ _).trans (add_le_add (b U1' z1) (b (U1' * U2) z2))) (b' (U1' * U2) z3)))
    (b' (U1' * U2 * U3⁻¹) z4))
  linarith

/-- the adjoint action of a nearby element -/
theorem Ad_near (had : ∀ g v, ‖Lg.Ad g v - v‖ ≤ 2 * Lg.dist1 g * ‖v‖) (g h : G) (v : Lg.𝔤)
    {d r : ℝ} (hd : Lg.dist1 (g * h⁻¹) ≤ d) (hv : ‖v‖ ≤ r) :
    ‖Lg.Ad g v - Lg.Ad h v‖ ≤ 2 * d * r := by
  have e : Lg.Ad g v = Lg.Ad (g * h⁻¹) (Lg.Ad h v) := by
    conv_lhs => rw [show g = (g * h⁻¹) * h by group]
    rw [map_mul]; rfl
  rw [e]
  refine (had _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  have d0 := Lg.dist1_nonneg (g * h⁻¹)
  exact mul_le_mul (by linarith) hv (norm_nonneg _) (by linarith)

/-- `curlU` at a perturbed base field -/
theorem curlU_near {Cc : ℝ} (hC : Chart Lg Cc)
    (had : ∀ g v, ‖Lg.Ad g v - v‖ ≤ 2 * Lg.dist1 g * ‖v‖)
    (U : Link L → G) (z : Link L → Lg.𝔤) (y : EE L L Lg.𝔤) (p : Sites L) {M R : ℝ}
    (hz : ∀ l ∈ linksOf (a := L) (b := L) p, ‖z l‖ ≤ (5 / 4) * M)
    (hy : ∀ l ∈ linksOf (a := L) (b := L) p, ‖y l‖ ≤ R) :
    ‖curlU Lg (fun l => U l * Lg.expo (z l)) y p - curlU Lg U y p‖ ≤ 20 * M * R := by
  have l1 : (p, (0 : Fin 2)) ∈ linksOf (a := L) (b := L) p := by simp [linksOf]
  have l2 : (p + e0, (1 : Fin 2)) ∈ linksOf (a := L) (b := L) p := by simp [linksOf]
  have l3 : (p + e1, (0 : Fin 2)) ∈ linksOf (a := L) (b := L) p := by simp [linksOf]
  have l4 : (p, (1 : Fin 2)) ∈ linksOf (a := L) (b := L) p := by simp [linksOf]
  set U1' := U (p, 0) with h1'; set U2 := U (p + e0, 1) with h2'
  set U3 := U (p + e1, 0) with h3'; set U4 := U (p, 1) with h4'
  set z1 := z (p, 0) with g1; set z2 := z (p + e0, 1) with g2; set z3 := z (p + e1, 0) with g3
  have m := hC.dist_mul
  have b : ∀ (h : G) (w : Lg.𝔤), Lg.dist1 (h * Lg.expo w * h⁻¹) ≤ ‖w‖ := fun h w => by
    rw [Lg.dist1_conj]; exact hC.dist_expo w
  have b' : ∀ (h : G) (w : Lg.𝔤), Lg.dist1 (h * (Lg.expo w)⁻¹ * h⁻¹) ≤ ‖w‖ := fun h w => by
    rw [Lg.dist1_conj, Lg.dist1_inv]; exact hC.dist_expo w
  have d1 : Lg.dist1 ((U1' * Lg.expo z1) * U1'⁻¹) ≤ (5 / 4) * M := (b _ _).trans (hz _ l1)
  have d2 : Lg.dist1 ((U1' * Lg.expo z1 * (U2 * Lg.expo z2)) * (U1' * U2)⁻¹) ≤ (5 / 2) * M := by
    have e : (U1' * Lg.expo z1 * (U2 * Lg.expo z2)) * (U1' * U2)⁻¹
        = (U1' * Lg.expo z1 * U1'⁻¹) * ((U1' * U2) * Lg.expo z2 * (U1' * U2)⁻¹) := by group
    rw [e]
    have := (m _ _).trans (add_le_add (b U1' z1) (b (U1' * U2) z2))
    have := hz _ l1; have := hz _ l2; linarith
  have d4 : Lg.dist1 ((U1' * Lg.expo z1 * (U2 * Lg.expo z2) * (U3 * Lg.expo z3)⁻¹)
      * (U1' * U2 * U3⁻¹)⁻¹) ≤ (15 / 4) * M := by
    have e : (U1' * Lg.expo z1 * (U2 * Lg.expo z2) * (U3 * Lg.expo z3)⁻¹) * (U1' * U2 * U3⁻¹)⁻¹
        = (U1' * Lg.expo z1 * U1'⁻¹) * ((U1' * U2) * Lg.expo z2 * (U1' * U2)⁻¹)
          * ((U1' * U2) * (Lg.expo z3)⁻¹ * (U1' * U2)⁻¹) := by group
    rw [e]
    have := (m _ _).trans (add_le_add ((m _ _).trans (add_le_add (b U1' z1) (b (U1' * U2) z2)))
      (b' (U1' * U2) z3))
    have := hz _ l1; have := hz _ l2; have := hz _ l3; linarith
  have t1 := Ad_near had _ _ (y (p, 0)) d1 (hy _ l1)
  have t2 := Ad_near had _ _ (y (p + e0, 1)) d2 (hy _ l2)
  have t3 := Ad_near had _ _ (y (p + e1, 0)) d2 (hy _ l3)
  have t4 := Ad_near had _ _ (y (p, 1)) d4 (hy _ l4)
  have e : curlU Lg (fun l => U l * Lg.expo (z l)) y p - curlU Lg U y p
      = (Lg.Ad (U1' * Lg.expo z1) (y (p, 0)) - Lg.Ad U1' (y (p, 0)))
        + (Lg.Ad (U1' * Lg.expo z1 * (U2 * Lg.expo z2)) (y (p + e0, 1))
            - Lg.Ad (U1' * U2) (y (p + e0, 1)))
        - (Lg.Ad (U1' * Lg.expo z1 * (U2 * Lg.expo z2)) (y (p + e1, 0))
            - Lg.Ad (U1' * U2) (y (p + e1, 0)))
        - (Lg.Ad (U1' * Lg.expo z1 * (U2 * Lg.expo z2) * (U3 * Lg.expo z3)⁻¹) (y (p, 1))
            - Lg.Ad (U1' * U2 * U3⁻¹) (y (p, 1))) := by
    simp only [curlU, curlL_apply, ← h1', ← h2', ← h3', ← g1, ← g2, ← g3]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add t1 t2)) t3)) t4).trans (le_of_eq (by ring))

open Step

set_option maxHeartbeats 1600000 in
-- the elaborator's time limit only; the kernel is unaffected
theorem s5d (hρ2 : Lg.ρ ≤ 2)
    (hf : ∀ g, Lg.dist1 g < 1 / 4 → ‖Lg.Log g‖ ≤ 1 / 2 →
      |D.f g - ‖Lg.Log g‖ ^ 2 / Lg.ρ ^ 2| ≤ ‖Lg.Log g‖ ^ 4)
    (hρ1 : 1 ≤ Lg.ρ)
    (h3d : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℕ) [NeZero a] [NeZero b]
      (U : LinkS a b → G) (y : EE a b Lg.𝔤) (z : Curl2.P a b),
      Lg.dist1 (holS U z) < 1 / 4 → ‖Lg.Log (holS U z)‖ ≤ 1 / 100 →
      ‖y (z, 0)‖ ≤ 1 / 100 → ‖y (z + e0, 1)‖ ≤ 1 / 100 → ‖y (z + e1, 0)‖ ≤ 1 / 100 →
      ‖y (z, 1)‖ ≤ 1 / 100 →
      ‖Lg.Log (holS (fun l => U l * Lg.expo (y l)) z) - Lg.Log (holS U z) - curlU Lg U y z‖
        ≤ C * (‖Lg.Log (holS U z)‖
                * (‖y (z, 0)‖ + ‖y (z + e0, 1)‖ + ‖y (z + e1, 0)‖ + ‖y (z, 1)‖)
            + (‖y (z, 0)‖ + ‖y (z + e0, 1)‖ + ‖y (z + e1, 0)‖ + ‖y (z, 1)‖) ^ 2))
    (hchart : ∃ C : ℝ, Chart Lg C)
    (had : ∀ g v, ‖Lg.Ad g v - v‖ ≤ 2 * Lg.dist1 g * ‖v‖) : S5d D Lg := by
  obtain ⟨C3, hC3, h3⟩ := h3d
  obtain ⟨Cc, hC⟩ := hchart
  have hρ := Lg.ρ_pos
  set K0 : ℝ := 1000 * (C3 + 1) with hK0
  -- the constant
  set α : ℝ := 30 * C3 + 1 with hα
  set β : ℝ := 16 * C3 + 20 with hβ
  set E : ℝ := 8 * α + 22 * β + β ^ 2 + 24 ^ 4 + 7 ^ 4 with hE
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hE0 : 0 < E := by positivity
  refine ⟨2 * E, Lg.ρ / 4, by positivity, by positivity, ?_⟩
  intro K p0 hp c hc hc1
  obtain ⟨a0, ha0, hnum⟩ := num_exists (Lg := Lg) K0 (by positivity) K p0 hp c hc hc1
  refine ⟨a0, ha0, ?_⟩
  intro a ha haa L _ hL s hsc hAt p hSF Λ hΛ hΛτ u hGood
  obtain ⟨k, N⟩ := hnum a ha haa L s hsc hAt
  set τ := s.τ with hτd
  set M : ℝ := p0 a * Real.sqrt τ with hMd
  have hτ : 0 < τ := N.hτ
  have hp1 : 1 ≤ p0 a := N.hp1
  have hsτ0 : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hsτ1 : Real.sqrt τ ≤ 1 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [N.hτ4]
  have hM0 : 0 < M := by rw [hMd]; exact mul_pos (lt_of_lt_of_le one_pos hp1) hsτ0
  have hMs : Real.sqrt τ ≤ M := by rw [hMd]; exact le_mul_of_one_le_left hsτ0.le hp1
  have hMK : 8 * K0 * M ≤ 1 := N.hM2
  have hM8 : M ≤ 1 / 8000 := by
    have : 8 * 1000 * M ≤ 8 * K0 * M := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hM0.le
      rw [hK0]; linarith
    linarith
  have hC3M : C3 * M ≤ 1 / 8000 := by
    have : 8 * (1000 * C3) * M ≤ 8 * K0 * M := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hM0.le
      rw [hK0]; linarith
    linarith
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  set R : ℝ := Λ * Real.sqrt τ with hR
  have hR0 : 0 < R := mul_pos hΛ0 hsτ0
  have hR1 : R ≤ 1 / 100 := hΛτ
  set sm : ℝ := M + R with hsm_def
  have hs0 : 0 < sm := add_pos hM0 hR0
  have hs1 : sm ≤ 1 / 50 := by rw [hsm_def]; linarith
  have hsτs : Real.sqrt τ ≤ sm := by rw [hsm_def]; linarith
  have hS0 : 0 < s.S := by unfold Step.S; omega
  set n : ℕ := s.S with hnd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hS0
  set m := s.m with hm
  have hmA : m = mOf a := hAt.2.2
  set κ := s.κ Lg with hκ
  have hκ0 : 0 ≤ κ := N.hκ0
  have hκ1 : κ ≤ 1 / 16 := N.hκ1
  have hpow : (2 * κ) ^ m ≤ Real.sqrt τ := by
    have h1 : (2 * κ) ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) _
    have h2 : (1 / 2 : ℝ) ^ m ≤ a / 2 := by
      have h3 : (2 / a : ℝ) ≤ 2 ^ m := by
        have h4 : Real.logb 2 (2 / a) ≤ (m : ℝ) := by rw [hmA]; exact Nat.le_ceil _
        have := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).1 h4
        rwa [Real.rpow_natCast] at this
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := (div_le_iff₀ ha).1 h3
      linarith
    have h5 : a / 2 ≤ τ := by
      rcases hAt.1 with h | h <;> rw [← hτd] at h <;> rw [h]
      linarith
    have h6 : τ ≤ Real.sqrt τ := by
      have := Real.mul_self_sqrt hτ.le
      nlinarith
    linarith
  -- the good links
  have hsmall : ∀ l ∈ linksOf (a := L) (b := L) p, Small Lg (s.θ Lg) (s.F Lg) l (m + 1) M :=
    fun l hl => small_of_SF s hSF l hl
  have l1 : (p, (0 : Fin 2)) ∈ linksOf (a := L) (b := L) p := by simp [linksOf]
  have l2 : (p + e0, (1 : Fin 2)) ∈ linksOf (a := L) (b := L) p := by simp [linksOf]
  have l3 : (p + e1, (0 : Fin 2)) ∈ linksOf (a := L) (b := L) p := by simp [linksOf]
  have l4 : (p, (1 : Fin 2)) ∈ linksOf (a := L) (b := L) p := by simp [linksOf]
  have hpq : p ∈ plaqOf (a := L) (b := L) (p, 0) := mem_plaqOf_linksOf l1
  have hhol : Lg.dist1 (holS s.U p) < 1 / 4 ∧ ‖s.F Lg p‖ ≤ M := by
    have h := hSF (p, 0) l1 (p, 0) (ball_mono (p, 0) (Nat.zero_le _) (by simp [Ball]))
    exact h.2.2 p hpq
  have hF : Lg.Log (holS s.U p) = s.F Lg p := rfl
  have hdU : Lg.dist1 (holS s.U p) ≤ M := by
    have h := Lg.expo_Log _ hhol.1
    rw [hF] at h
    rw [← h]; exact (hC.dist_expo _).trans hhol.2
  set q : ℕ → ℝ := fun i =>
    D.f (holS (xF Lg s.U n (m + 1) κ (s.θ Lg) (s.F Lg) i * uext u i) p)
      - D.f (holS (xF Lg s.U n (m + 1) κ (s.θ Lg) (s.F Lg) i) p)
      - 1 / Lg.ρ ^ 2 * (2 * ⟪PhiF Lg s.U n m κ (s.θ Lg) (s.F Lg) i p, curlU Lg s.U (yF Lg u i) p⟫
          + ‖curlU Lg s.U (yF Lg u i) p‖ ^ 2) with hq
  have key : ∀ i ∈ Ioo 0 n, |q i| ≤ E * sm ^ 3 := by
    intro i hi
    obtain ⟨_, hin⟩ := mem_Ioo.1 hi
    set z : EE L L Lg.𝔤 := zF Lg s.U n (m + 1) κ (s.θ Lg) (s.F Lg) i with hz
    set y : EE L L Lg.𝔤 := yF Lg u i with hy
    have hzl : ∀ l ∈ linksOf (a := L) (b := L) p, ‖z l‖ ≤ (5 / 4) * M := fun l hl =>
      z_le Lg s.U n κ (s.θ Lg) (s.F Lg) hS0 hκ0 hκ1 hM0.le (hsmall l hl) i hin.le
    have hyl : ∀ l ∈ linksOf (a := L) (b := L) p, ‖y l‖ ≤ R ∧ Lg.expo (y l) = uext u i l := by
      intro l hl
      have h := (hGood l hl).2.1 i hin.le
      exact ⟨h.2, Lg.expo_Log _ h.1⟩
    have z1 := hzl _ l1; have z2 := hzl _ l2; have z3 := hzl _ l3; have z4 := hzl _ l4
    have y1 := (hyl _ l1).1; have y2 := (hyl _ l2).1
    have y3 := (hyl _ l3).1; have y4 := (hyl _ l4).1
    set x : Link L → G := xF Lg s.U n (m + 1) κ (s.θ Lg) (s.F Lg) i with hx
    have hxz : x = fun l => s.U l * Lg.expo (z l) := rfl
    have hxy : holS (x * uext u i) p = holS (fun l => x l * Lg.expo (y l)) p := by
      have h1 := (hyl _ l1).2; have h2 := (hyl _ l2).2
      have h3' := (hyl _ l3).2; have h4 := (hyl _ l4).2
      simp only [holS, Pi.mul_apply, h1, h2, h3', h4]
    have dx : Lg.dist1 (holS x p) ≤ 6 * M := by
      rw [hxz]
      have := dist_holS hC s.U (fun l => z l) p
      linarith
    have dxy : Lg.dist1 (holS (fun l => x l * Lg.expo (y l)) p) ≤ 6 * M + 4 * R := by
      have := dist_holS hC x (fun l => y l) p
      linarith
    have dx4 : Lg.dist1 (holS x p) < 1 / 4 := lt_of_le_of_lt dx (by linarith)
    have dxy4 : Lg.dist1 (holS (fun l => x l * Lg.expo (y l)) p) < 1 / 4 :=
      lt_of_le_of_lt dxy (by linarith)
    set A := Lg.Log (holS x p) with hA
    set B1 := Lg.Log (holS (fun l => x l * Lg.expo (y l)) p) with hB1
    set Ly := curlU Lg s.U y p with hLy
    -- the base plaquette
    have hA0 : ‖A - s.F Lg p - curlU Lg s.U z p‖ ≤ 30 * C3 * M ^ 2 := by
      have h := h3 L L s.U z p hhol.1 (by rw [hF]; exact hhol.2.trans (by linarith))
        (z1.trans (by linarith)) (z2.trans (by linarith)) (z3.trans (by linarith))
        (z4.trans (by linarith))
      rw [← hxz, hF] at h
      refine h.trans ?_
      have S4 : ‖z (p, 0)‖ + ‖z (p + e0, 1)‖ + ‖z (p + e1, 0)‖ + ‖z (p, 1)‖ ≤ 5 * M := by
        linarith
      have : ‖s.F Lg p‖ * (‖z (p, 0)‖ + ‖z (p + e0, 1)‖ + ‖z (p + e1, 0)‖ + ‖z (p, 1)‖)
          + (‖z (p, 0)‖ + ‖z (p + e0, 1)‖ + ‖z (p + e1, 0)‖ + ‖z (p, 1)‖) ^ 2
          ≤ M * (5 * M) + (5 * M) ^ 2 :=
        add_le_add (mul_le_mul hhol.2 S4 (by positivity) hM0.le)
          (pow_le_pow_left₀ (by positivity) S4 2)
      exact (mul_le_mul_of_nonneg_left this hC3).trans (le_of_eq (by ring))
    have hLz : ‖curlU Lg s.U z p‖ ≤ 4 * ((5 / 4) * M) := curl_le _ _ _ _ _ p hzl
    have hA7 : ‖A‖ ≤ 7 * M := by
      have t := norm_le_norm_add_norm_sub' A (s.F Lg p + curlU Lg s.U z p)
      rw [← sub_sub] at t
      have u1 := norm_add_le (s.F Lg p) (curlU Lg s.U z p)
      have u2 : 30 * C3 * M ^ 2 ≤ M := by
        have : C3 * M * M ≤ 1 / 8000 * M := mul_le_mul_of_nonneg_right hC3M hM0.le
        nlinarith
      have := hhol.2
      linarith
    have hyR : ∀ l ∈ linksOf (a := L) (b := L) p, ‖y l‖ ≤ R := fun l hl => (hyl l hl).1
    have hLyR : ‖Ly‖ ≤ 4 * R := curl_le _ _ _ _ _ p hyR
    -- the perturbed plaquette
    have hcurl : curlU Lg x y p = curlU Lg x y p := rfl
    have hBa : ‖B1 - A - curlU Lg x y p‖ ≤ C3 * (‖A‖ * (4 * R) + (4 * R) ^ 2) := by
      have h := h3 L L x y p dx4 (hA7.trans (by linarith))
        (y1.trans hR1) (y2.trans hR1) (y3.trans hR1) (y4.trans hR1)
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hC3)
      have S4 : ‖y (p, 0)‖ + ‖y (p + e0, 1)‖ + ‖y (p + e1, 0)‖ + ‖y (p, 1)‖ ≤ 4 * R := by
        linarith
      exact add_le_add (mul_le_mul_of_nonneg_left S4 (norm_nonneg _))
        (pow_le_pow_left₀ (by positivity) S4 2)
    have hsm2 : sm ^ 2 = M ^ 2 + 2 * M * R + R ^ 2 := by rw [hsm_def]; ring
    have hMR : 0 ≤ M * R := mul_nonneg hM0.le hR0.le
    have hMs' : M ≤ sm := by rw [hsm_def]; linarith
    have hRs : R ≤ sm := by rw [hsm_def]; linarith
    set e := B1 - A - Ly with he
    have he1 : ‖e‖ ≤ β * sm ^ 2 := by
      have hn : ‖curlU Lg x y p - Ly‖ ≤ 20 * M * R := by
        rw [hxz, hLy]
        exact curlU_near hC had s.U (fun l => z l) y p hzl hyR
      have hs' : ‖B1 - A - curlU Lg x y p‖ ≤ C3 * (16 * sm ^ 2) := by
        refine hBa.trans (mul_le_mul_of_nonneg_left ?_ hC3)
        have : ‖A‖ * (4 * R) ≤ 7 * M * (4 * R) := mul_le_mul_of_nonneg_right hA7 (by linarith)
        nlinarith only [this, hsm2, hMR, sq_nonneg M]
      have ee : e = (B1 - A - curlU Lg x y p) + (curlU Lg x y p - Ly) := by rw [he]; abel
      rw [ee]
      refine (norm_add_le _ _).trans ((add_le_add hs' hn).trans ?_)
      have : 20 * M * R ≤ 20 * sm ^ 2 := by nlinarith only [hsm2, hMR, sq_nonneg M, sq_nonneg R]
      rw [hβ]
      linarith only [this]
    set Φ := PhiF Lg s.U n m κ (s.θ Lg) (s.F Lg) i p with hΦ
    have hAΦ : ‖A - Φ‖ ≤ α * sm ^ 2 := by
      have e1' : PhiF Lg s.U n (m + 1) κ (s.θ Lg) (s.F Lg) i p = s.F Lg p + curlU Lg s.U z p := by
        rw [hz]
        simp only [PhiF, zF, wU, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply]
        abel
      have d := phi_diff Lg s.U n κ (s.θ Lg) (s.F Lg) hS0 hκ0 hκ1 hM0.le m p hsmall i hin.le
      rw [e1'] at d
      have d2 : 12 * κ * M * (2 * κ) ^ m ≤ M ^ 2 := by
        have h1 : 12 * κ * M ≤ 1 * M := mul_le_mul_of_nonneg_right (by linarith) hM0.le
        have h2 : (2 * κ) ^ m ≤ M := hpow.trans hMs
        refine (mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (by linarith)).trans
          (le_of_eq (by ring))
      have ee : A - Φ = (A - s.F Lg p - curlU Lg s.U z p)
          + (s.F Lg p + curlU Lg s.U z p - Φ) := by abel
      rw [ee]
      refine (norm_add_le _ _).trans ((add_le_add hA0 (d.trans d2)).trans ?_)
      have : M ^ 2 ≤ sm ^ 2 := pow_le_pow_left₀ hM0.le hMs' 2
      have := mul_le_mul_of_nonneg_left this hα0
      rw [hα] at this ⊢
      linarith only [this]
    have hB7 : ‖B1‖ ≤ 24 * sm := by
      refine (Log_le_chord hρ2 _ dxy4).trans ?_
      rw [hsm_def]; linarith only [dxy, hM0.le, hR0.le]
    have hs3 : sm ^ 4 ≤ sm ^ 3 := pow_le_pow_of_le_one hs0.le (by linarith) (by norm_num)
    have s30 : 0 ≤ sm ^ 3 := pow_nonneg hs0.le 3
    have f1 := hf _ dxy4 (hB7.trans (by linarith))
    have f2 := hf _ dx4 (hA7.trans (by linarith))
    rw [← hB1] at f1; rw [← hA] at f2
    have f1' : ‖B1‖ ^ 4 ≤ 24 ^ 4 * sm ^ 3 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) hB7 4).trans ?_
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs3 (by norm_num)
    have f2' : ‖A‖ ^ 4 ≤ 7 ^ 4 * sm ^ 3 := by
      have h : ‖A‖ ≤ 7 * sm := hA7.trans (by linarith)
      refine (pow_le_pow_left₀ (norm_nonneg _) h 4).trans ?_
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs3 (by norm_num)
    have hLys : ‖Ly‖ ≤ 4 * sm := hLyR.trans (by linarith)
    have hAs : ‖A‖ ≤ 7 * sm := hA7.trans (by linarith)
    have B1e : B1 = A + Ly + e := by rw [he]; abel
    have alg : ‖B1‖ ^ 2 - ‖A‖ ^ 2 - (2 * ⟪Φ, Ly⟫ + ‖Ly‖ ^ 2)
        = 2 * ⟪A - Φ, Ly⟫ + 2 * ⟪A, e⟫ + 2 * ⟪Ly, e⟫ + ‖e‖ ^ 2 := by
      rw [B1e]
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
        real_inner_comm Ly A, real_inner_comm e A, real_inner_comm e Ly]
      ring
    have ct : |‖B1‖ ^ 2 - ‖A‖ ^ 2 - (2 * ⟪Φ, Ly⟫ + ‖Ly‖ ^ 2)|
        ≤ (8 * α + 22 * β + β ^ 2) * sm ^ 3 := by
      rw [alg]
      have c1' : |⟪A - Φ, Ly⟫| ≤ α * sm ^ 2 * (4 * sm) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hAΦ hLys (norm_nonneg _) (by positivity))
      have c2' : |⟪A, e⟫| ≤ 7 * sm * (β * sm ^ 2) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hAs he1 (norm_nonneg _) (by positivity))
      have c3' : |⟪Ly, e⟫| ≤ 4 * sm * (β * sm ^ 2) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hLys he1 (norm_nonneg _) (by positivity))
      have c4' : ‖e‖ ^ 2 ≤ β ^ 2 * sm ^ 3 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) he1 2).trans ?_
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_left hs3 (sq_nonneg _)
      have a1 := abs_le.1 c1'; have a2 := abs_le.1 c2'; have a3 := abs_le.1 c3'
      have e0' := sq_nonneg ‖e‖
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, c4', e0']
    have hr : (1 : ℝ) / Lg.ρ ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hρ1
    have hr0 : (0 : ℝ) ≤ 1 / Lg.ρ ^ 2 := by positivity
    have qe : q i = (D.f (holS (fun l => x l * Lg.expo (y l)) p) - ‖B1‖ ^ 2 / Lg.ρ ^ 2)
        - (D.f (holS x p) - ‖A‖ ^ 2 / Lg.ρ ^ 2)
        + 1 / Lg.ρ ^ 2 * (‖B1‖ ^ 2 - ‖A‖ ^ 2 - (2 * ⟪Φ, Ly⟫ + ‖Ly‖ ^ 2)) := by
      rw [hq]; simp only [← hx, hxy, ← hy, ← hLy, ← hΦ]; ring
    rw [qe]
    have t3 : |1 / Lg.ρ ^ 2 * (‖B1‖ ^ 2 - ‖A‖ ^ 2 - (2 * ⟪Φ, Ly⟫ + ‖Ly‖ ^ 2))|
        ≤ (8 * α + 22 * β + β ^ 2) * sm ^ 3 := by
      rw [abs_mul, abs_of_nonneg hr0]
      exact (mul_le_mul hr ct (abs_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add (f1.trans f1') (f2.trans f2'))) t3).trans (le_of_eq ?_))
    rw [hE]; ring
  have hy0 := yF_ends Lg s.j u
  have hsp : Sp n q = ∑ i ∈ Ioo 0 n, q i := by
    have zero : ∀ i, uext u i = 1 → yF Lg u i = 0 → q i = 0 := by
      intro i h1 h2
      rw [hq]; simp only [h1, h2, mul_one, map_zero, PiLp.zero_apply, inner_zero_right, mul_zero,
        norm_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact sp_interior n hS0 q (zero 0 rfl hy0.1)
      (zero n (by rw [show n = s.j + 1 from rfl]; simp [uext]) hy0.2)
  have hsum : |Sp n q| ≤ n * (E * sm ^ 3) := by
    rw [hsp]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum key).trans ?_)
    rw [sum_const, Nat.card_Ioo, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hE0.le (pow_nonneg hs0.le 3))
    exact_mod_cast (by omega : n - 0 - 1 ≤ n)
  have hB0 : 0 < s.B D Lg u p := Real.exp_pos _
  refine ⟨hB0, ?_⟩
  have hlog : Real.log (s.B D Lg u p) + s.V Lg u p = -(s.c ^ 2 / τ) * (1 / (n : ℝ) * Sp n q) := by
    have hk : s.κ Lg = s.c ^ 2 / Lg.ρ ^ 2 := rfl
    have hq' : q = fun i =>
        (D.f (holS (xF Lg s.U n (m + 1) κ (s.θ Lg) (s.F Lg) i * uext u i) p)
          - D.f (holS (xF Lg s.U n (m + 1) κ (s.θ Lg) (s.F Lg) i) p))
        - (2 / Lg.ρ ^ 2 * ⟪PhiF Lg s.U n m κ (s.θ Lg) (s.F Lg) i p, curlU Lg s.U (yF Lg u i) p⟫
          + 1 / Lg.ρ ^ 2 * ‖curlU Lg s.U (yF Lg u i) p‖ ^ 2) := by
      funext i; rw [hq]; ring
    have lin : Sp n q
        = Sp n (fun i => D.f (holS (xF Lg s.U n (m + 1) κ (s.θ Lg) (s.F Lg) i * uext u i) p)
            - D.f (holS (xF Lg s.U n (m + 1) κ (s.θ Lg) (s.F Lg) i) p))
          - 2 / Lg.ρ ^ 2 * Sp n (fun i =>
              ⟪PhiF Lg s.U n m κ (s.θ Lg) (s.F Lg) i p, curlU Lg s.U (yF Lg u i) p⟫)
          - 1 / Lg.ρ ^ 2 * Sp n (fun i => ‖curlU Lg s.U (yF Lg u i) p‖ ^ 2) := by
      rw [hq']
      simp only [Sp, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring
    unfold Step.B Step.V Bfac LamP
    rw [Real.log_exp, lin, hk, ← hτd]
    have hjn : s.j + 1 = n := rfl
    rw [hjn, show s.S = n from rfl, ← hm, show s.c ^ 2 / Lg.ρ ^ 2 = κ from rfl]
    have hk' : κ = s.c ^ 2 / Lg.ρ ^ 2 := rfl
    rw [hk']
    ring
  rw [hlog, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) hτ.le), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / n)]
  have h1 : 1 / (n : ℝ) * |Sp n q| ≤ E * sm ^ 3 := by
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h2 : s.c ^ 2 ≤ 1 / 4 := by
    rw [hsc]
    have : c ≤ 1 / 2 := by linarith
    nlinarith only [this, hc]
  have h3 : sm ≤ 2 * Λ * p0 a * Real.sqrt τ := by
    have : p0 a + Λ ≤ 2 * Λ * p0 a := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hΛ) (sub_nonneg.2 hp1), hΛ, hp1]
    have := mul_le_mul_of_nonneg_right this hsτ0.le
    rw [hsm_def, hMd, hR]; linarith only [this]
  have h4 : Real.sqrt τ ^ 3 = τ * Real.sqrt τ := by
    rw [pow_succ, Real.sq_sqrt hτ.le]
  have h5 : sm ^ 3 ≤ 8 * Λ ^ 3 * p0 a ^ 3 * (τ * Real.sqrt τ) := by
    refine (pow_le_pow_left₀ hs0.le h3 3).trans (le_of_eq ?_)
    rw [mul_pow, h4]; ring
  have h6 : s.c ^ 2 / τ * (E * sm ^ 3)
      ≤ 1 / 4 / τ * (E * (8 * Λ ^ 3 * p0 a ^ 3 * (τ * Real.sqrt τ))) := by
    refine mul_le_mul (div_le_div_of_nonneg_right h2 hτ.le)
      (mul_le_mul_of_nonneg_left h5 hE0.le) (mul_nonneg hE0.le (pow_nonneg hs0.le 3))
      (by positivity)
  refine (mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg _) hτ.le)).trans
    (h6.trans (le_of_eq ?_))
  field_simp
  ring

end

end UVLean.Eb
