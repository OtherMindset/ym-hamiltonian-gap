/- `Curl2`: the covariant curl on a two-dimensional torus and the bound `‖L y‖² ≤ 8 ‖y‖²`.

   (a) For isometric transports `t₀ … t₃`, `(L y)(z) = t₀ y(z,0) + t₁ y(z+e₀,1) − t₂ y(z+e₁,0) − t₃ y(z,1)`.
   (b) The covariant curl `L_U` (transports `Ad U₁`, `Ad (U₁U₂)` twice, `Ad (U₁U₂U₃⁻¹)`) and its covariance.
       Comment only, not proved: `L_U` is the linear part, at `y = 0`, of `Log` of the holonomy of
       `U_e · expo(y_e)` times the inverse holonomy of `U`.
   (c) The bounds of `QuadBound` for `L = L_U`. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import LongTable.Lattice3
import LongTable.QuadBound

open scoped BigOperators

namespace UVLean
namespace Curl2
set_option linter.unusedSectionVars false

/-- Sites of the spatial torus. -/
abbrev P (a b : ℕ) := ZMod a × ZMod b
/-- Links of the spatial torus: `P × Fin 2`. -/
abbrev LinkS (a b : ℕ) := P a b × Fin 2

section general
variable {a b : ℕ} [NeZero a] [NeZero b] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `e₀ = (1,0)`. -/
def e0 : P a b := (1, 0)
/-- `e₁ = (0,1)`. -/
def e1 : P a b := (0, 1)

/-- The edge space `E`, with the `ℓ²` norm. -/
abbrev EE (a b : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  PiLp 2 (fun _ : LinkS a b => V)
/-- The plaquette space `F`, with the `ℓ²` norm. -/
abbrev FF (a b : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  PiLp 2 (fun _ : P a b => V)

/-- The function `(L y)(z)` for transports `t₀, …, t₃`. -/
def curlFn (t0 t1 t2 t3 : P a b → V ≃ₗᵢ[ℝ] V) (y : EE a b V) : P a b → V := fun z =>
  t0 z (y (z, 0)) + t1 z (y (z + e0, 1)) - t2 z (y (z + e1, 0)) - t3 z (y (z, 1))

/-- The linear map `L`. -/
noncomputable def curlL (t0 t1 t2 t3 : P a b → V ≃ₗᵢ[ℝ] V) : EE a b V →ₗ[ℝ] FF a b V where
  toFun y := WithLp.toLp 2 (curlFn t0 t1 t2 t3 y)
  map_add' x y := by
    ext z
    simp only [curlFn, PiLp.add_apply, map_add]
    abel
  map_smul' c y := by
    ext z
    simp only [curlFn, PiLp.smul_apply, map_smul, RingHom.id_apply, smul_sub, smul_add]

theorem curlL_apply (t0 t1 t2 t3 : P a b → V ≃ₗᵢ[ℝ] V) (y : EE a b V) (z : P a b) :
    curlL t0 t1 t2 t3 y z =
      t0 z (y (z, 0)) + t1 z (y (z + e0, 1)) - t2 z (y (z + e1, 0)) - t3 z (y (z, 1)) := rfl

theorem four_sq (p q r s : ℝ) : (p + q + r + s) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) := by
  nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - s), sq_nonneg (q - r),
    sq_nonneg (q - s), sq_nonneg (r - s)]

theorem sum_shift (c : P a b) (g : P a b → ℝ) : ∑ z, g (z + c) = ∑ z, g z :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)

/-- **(a)** `‖L y‖² ≤ 8 ‖y‖²`. -/
theorem curlL_bound (t0 t1 t2 t3 : P a b → V ≃ₗᵢ[ℝ] V) (y : EE a b V) :
    ‖curlL t0 t1 t2 t3 y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2 := by
  have e : ‖curlL t0 t1 t2 t3 y‖ ^ 2 = ∑ z, ‖curlFn t0 t1 t2 t3 y z‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 _ _
  rw [e, PiLp.norm_sq_eq_of_L2]
  have hpt : ∀ z : P a b, ‖curlFn t0 t1 t2 t3 y z‖ ^ 2 ≤
      4 * (‖y (z, 0)‖ ^ 2 + ‖y (z + e0, 1)‖ ^ 2 + ‖y (z + e1, 0)‖ ^ 2 + ‖y (z, 1)‖ ^ 2) := by
    intro z
    have h1 : ‖curlFn t0 t1 t2 t3 y z‖ ≤
        ‖y (z, 0)‖ + ‖y (z + e0, 1)‖ + ‖y (z + e1, 0)‖ + ‖y (z, 1)‖ := by
      unfold curlFn
      calc _ ≤ ‖t0 z (y (z, 0))‖ + ‖t1 z (y (z + e0, 1))‖ + ‖t2 z (y (z + e1, 0))‖ +
            ‖t3 z (y (z, 1))‖ := by
            refine (norm_sub_le _ _).trans ?_
            refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
            exact add_le_add ((norm_add_le _ _)) le_rfl
        _ = _ := by simp only [LinearIsometryEquiv.norm_map]
    calc ‖curlFn t0 t1 t2 t3 y z‖ ^ 2 ≤ (‖y (z, 0)‖ + ‖y (z + e0, 1)‖ + ‖y (z + e1, 0)‖ +
          ‖y (z, 1)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := four_sq _ _ _ _
  calc ∑ z, ‖curlFn t0 t1 t2 t3 y z‖ ^ 2
      ≤ ∑ z : P a b, 4 * (‖y (z, 0)‖ ^ 2 + ‖y (z + e0, 1)‖ ^ 2 + ‖y (z + e1, 0)‖ ^ 2 +
          ‖y (z, 1)‖ ^ 2) := Finset.sum_le_sum fun z _ => hpt z
    _ = 4 * (∑ z : P a b, ‖y (z, 0)‖ ^ 2 + ∑ z : P a b, ‖y (z + e0, 1)‖ ^ 2 +
          ∑ z : P a b, ‖y (z + e1, 0)‖ ^ 2 + ∑ z : P a b, ‖y (z, 1)‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = 8 * ∑ z : P a b, (‖y (z, 0)‖ ^ 2 + ‖y (z, 1)‖ ^ 2) := by
        rw [sum_shift e0 (fun z => ‖y (z, 1)‖ ^ 2), sum_shift e1 (fun z => ‖y (z, 0)‖ ^ 2),
          Finset.sum_add_distrib]
        ring
    _ = 8 * ∑ l : LinkS a b, ‖y l‖ ^ 2 := by
        rw [Fintype.sum_prod_type (f := fun l : LinkS a b => ‖y l‖ ^ 2)]
        simp only [Fin.sum_univ_two]
end general

section covariant
open Lat3
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {a b : ℕ} [NeZero a] [NeZero b]

theorem ad_cancel (x g w : G) (v : Lg.𝔤) :
    Lg.Ad (x * g * w⁻¹) (Lg.Ad w v) = Lg.Ad x (Lg.Ad g v) := by
  have e : Lg.Ad (x * g * w⁻¹) (Lg.Ad w v) = Lg.Ad (x * g * w⁻¹ * w) v := by
    rw [map_mul Lg.Ad (x * g * w⁻¹) w]; rfl
  rw [e, show x * g * w⁻¹ * w = x * g by group, map_mul Lg.Ad x g]
  rfl

/-- The step `e_μ` of the spatial torus, `μ ∈ {0,1}`. -/
def eμ (μ : Fin 2) : P a b := if μ = 0 then e0 else e1

/-- Gauge action on spatial links: `U^h(z,μ) = h_z U(z,μ) h_{z+e_μ}⁻¹`. -/
def gactS (h : P a b → G) (U : LinkS a b → G) : LinkS a b → G :=
  fun l => h l.1 * U l * (h (l.1 + eμ l.2))⁻¹

/-- The gauge action on edge fields: `y^h(z,μ) = Ad(h_{z+e_μ}) y(z,μ)`. -/
noncomputable def gaugeY (h : P a b → G) (y : EE a b Lg.𝔤) : EE a b Lg.𝔤 :=
  WithLp.toLp 2 fun l => Lg.Ad (h (l.1 + eμ l.2)) (y l)

/-- **The covariant curl `L_U`.** Transports `t₀ = Ad U₁`, `t₁ = t₂ = Ad(U₁U₂)`,
`t₃ = Ad(U₁U₂U₃⁻¹)`, with `U₁ = U(z,0)`, `U₂ = U(z+e₀,1)`, `U₃ = U(z+e₁,0)`.
(Comment, not proved: this is the linear part at `y = 0` of `Log` of the holonomy of
`U_e · expo(y_e)` times the inverse holonomy of `U`.) -/
noncomputable def curlU (U : LinkS a b → G) : EE a b Lg.𝔤 →ₗ[ℝ] FF a b Lg.𝔤 :=
  curlL (fun z => Lg.Ad (U (z, 0)))
    (fun z => Lg.Ad (U (z, 0) * U (z + e0, 1)))
    (fun z => Lg.Ad (U (z, 0) * U (z + e0, 1)))
    (fun z => Lg.Ad (U (z, 0) * U (z + e0, 1) * (U (z + e1, 0))⁻¹))

theorem curlU_bound (U : LinkS a b → G) (y : EE a b Lg.𝔤) :
    ‖curlU Lg U y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2 := curlL_bound _ _ _ _ y

/-- **Covariance:** `(L_{U^h} y^h)(z) = Ad(h_z) (L_U y)(z)`. -/
theorem curlU_covariant (h : P a b → G) (U : LinkS a b → G) (y : EE a b Lg.𝔤) (z : P a b) :
    curlU Lg (gactS h U) (gaugeY Lg h y) z = Lg.Ad (h z) (curlU Lg U y z) := by
  unfold curlU
  have h0 : (eμ 0 : P a b) = e0 := by simp [eμ]
  have h1 : (eμ 1 : P a b) = e1 := by simp [eμ]
  simp only [curlL_apply, gactS, gaugeY, h0, h1]
  have c : z + e1 + e0 = z + e0 + e1 := by abel
  have p2 : h z * U (z, 0) * (h (z + e0))⁻¹ * (h (z + e0) * U (z + e0, 1) * (h (z + e0 + e1))⁻¹) =
      h z * (U (z, 0) * U (z + e0, 1)) * (h (z + e0 + e1))⁻¹ := by group
  have p3 : h z * (U (z, 0) * U (z + e0, 1)) * (h (z + e0 + e1))⁻¹ *
      (h (z + e1) * U (z + e1, 0) * (h (z + e0 + e1))⁻¹)⁻¹ =
      h z * (U (z, 0) * U (z + e0, 1) * (U (z + e1, 0))⁻¹) * (h (z + e1))⁻¹ := by group
  rw [c, p2, p3]
  simp only [map_add, map_sub, ad_cancel]

/-- **(c)** `quad_lower` for `L = L_U`. -/
theorem curlU_quad_lower (U : LinkS a b → G) {S : ℕ} (hS : 2 ≤ S) {κ : ℝ}
    (θ : EE a b Lg.𝔤) (f : FF a b Lg.𝔤) (w : ℕ → EE a b Lg.𝔤) (hw0 : w 0 = 0) (hwS : w S = 0)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) :
    (1 / 4) * ‖θ‖ ^ 2 + (κ / 2) * ‖f‖ ^ 2 ≤ QuadBound.Qfun (curlU Lg U) S κ θ f w :=
  QuadBound.quad_lower (curlU Lg U) (curlU_bound Lg U) hS θ f w hw0 hwS hκ0 hκ1

/-- **(c)** `quad_upper` for `L = L_U`. -/
theorem curlU_quad_upper (U : LinkS a b → G) {S : ℕ} (hS : 2 ≤ S) {κ : ℝ}
    (θ : EE a b Lg.𝔤) (f : FF a b Lg.𝔤) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) :
    QuadBound.Qfun (curlU Lg U) S κ θ f (fun _ => 0) ≤ ‖θ‖ ^ 2 + 2 * κ * ‖f‖ ^ 2 :=
  QuadBound.quad_upper (curlU Lg U) (curlU_bound Lg U) hS θ f hκ0 hκ1

end covariant

end Curl2
end UVLean
