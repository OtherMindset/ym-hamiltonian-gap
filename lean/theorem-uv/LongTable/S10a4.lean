/- Reply 22, job A3 and the positivity part of A6. No `sorry`. -/
import LongTable.S10a3
import LongTable.S7d9

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] (Lg : LieData G)
  {n : Tor} [∀ i, NeZero (n i)]

/-- The part of `L_u` that is linear in `x` (A2): `x_{(z,μ)} + Ad(v_{(z,μ)})x_{(z+e_μ,ν)}
 − Ad(v_{(z,ν)})x_{(z+e_ν,μ)} − x_{(z,ν)}`. -/
def L0 (v : Conf n G) (x : Link n → Lg.𝔤) : Site n → Fin 3 → Lg.𝔤 := fun z I =>
  x (z, (planeDirs I).1) + Lg.Ad (v (z, (planeDirs I).1)) (x (shift (planeDirs I).1 z, (planeDirs I).2))
    - Lg.Ad (v (z, (planeDirs I).2)) (x (shift (planeDirs I).2 z, (planeDirs I).1))
    - x (z, (planeDirs I).2)

/-- `φ_u(V) = g⁻¹ Log hol(v,u)` (as `Fhol`; `0` when `dist1 ≥ 1/4`). -/
noncomputable def phiC (g : ℝ) (v : Conf n G) : Site n → Fin 3 → Lg.𝔤 := fun z I =>
  g⁻¹ • Fhol Lg (hol v z I)

/-- `L_u(x;V) = L⁰x + φ_u`. -/
noncomputable def Lc (g : ℝ) (v : Conf n G) (x : Link n → Lg.𝔤) : Site n → Fin 3 → Lg.𝔤 :=
  fun z I => L0 Lg v x z I + phiC Lg g v z I

theorem L0_add (v : Conf n G) (x y : Link n → Lg.𝔤) :
    L0 Lg v (x + y) = L0 Lg v x + L0 Lg v y := by
  funext z I; simp only [L0, Pi.add_apply, map_add]; abel

theorem L0_smul (v : Conf n G) (c : ℝ) (x : Link n → Lg.𝔤) :
    L0 Lg v (c • x) = c • L0 Lg v x := by
  funext z I; simp only [L0, Pi.smul_apply, map_smul, smul_add, smul_sub]

/-- the bilinear form behind `qT` -/
noncomputable def qb (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (T : Site n → ZP → Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)
    (a b : Site n → Fin 3 → Lg.𝔤) : ℝ :=
  ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
    m I J d * inner ℝ (a z I) (T z d (b (z + dsp n d) J))

theorem qT_eq_qb (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (T : Site n → ZP → Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)
    (a : Site n → Fin 3 → Lg.𝔤) : qT R m T a = qb Lg R m T a a := rfl

theorem qb_add_left (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (T : Site n → ZP → Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)
    (a a' b : Site n → Fin 3 → Lg.𝔤) :
    qb Lg R m T (a + a') b = qb Lg R m T a b + qb Lg R m T a' b := by
  unfold qb
  simp only [Pi.add_apply, inner_add_left, mul_add, Finset.sum_add_distrib]

theorem qb_add_right (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (T : Site n → ZP → Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)
    (a b b' : Site n → Fin 3 → Lg.𝔤) :
    qb Lg R m T a (b + b') = qb Lg R m T a b + qb Lg R m T a b' := by
  unfold qb
  simp only [Pi.add_apply, map_add, inner_add_right, mul_add, Finset.sum_add_distrib]

theorem qb_smul_left (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (T : Site n → ZP → Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)
    (c : ℝ) (a b : Site n → Fin 3 → Lg.𝔤) :
    qb Lg R m T (c • a) b = c * qb Lg R m T a b := by
  unfold qb
  simp only [Pi.smul_apply, real_inner_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem qb_smul_right (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (T : Site n → ZP → Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)
    (c : ℝ) (a b : Site n → Fin 3 → Lg.𝔤) :
    qb Lg R m T a (c • b) = c * qb Lg R m T a b := by
  unfold qb
  simp only [Pi.smul_apply, map_smul, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (v : Conf n G)

/-- `T⁰(z,d) = Ad Tst(v,z,d)` (does not depend on `x`) -/
noncomputable def T0 : Site n → ZP → Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤 := fun z d => Lg.Ad (Tst v z d)

/-- `Q(x;V)` -/
noncomputable def Qf (x : Link n → Lg.𝔤) : ℝ := qT R m (T0 Lg v) (Lc Lg g v x)

/-- the bilinear form of `H_V`: `⟨y, H_V x⟩ = Hb x y` (symmetrised) -/
noncomputable def Hb (x y : Link n → Lg.𝔤) : ℝ :=
  (qb Lg R m (T0 Lg v) (L0 Lg v x) (L0 Lg v y) + qb Lg R m (T0 Lg v) (L0 Lg v y) (L0 Lg v x)) / 2

/-- the linear form `x ↦ ⟨ℓ_V, x⟩` -/
noncomputable def lb (x : Link n → Lg.𝔤) : ℝ :=
  (qb Lg R m (T0 Lg v) (L0 Lg v x) (phiC Lg g v) + qb Lg R m (T0 Lg v) (phiC Lg g v) (L0 Lg v x)) / 2

/-- `k_V` -/
noncomputable def kb : ℝ := qb Lg R m (T0 Lg v) (phiC Lg g v) (phiC Lg g v)

/-- A3: `Q(x;V) = ⟨x,H_Vx⟩ + 2⟨ℓ_V,x⟩ + k_V`. -/
theorem Q_decomp (x : Link n → Lg.𝔤) :
    Qf Lg R m g v x = Hb Lg R m v x x + 2 * lb Lg R m g v x + kb Lg R m g v := by
  unfold Qf Hb lb kb Lc
  rw [qT_eq_qb]
  have : (fun z I => L0 Lg v x z I + phiC Lg g v z I) = L0 Lg v x + phiC Lg g v := rfl
  rw [this, qb_add_left, qb_add_right, qb_add_right]
  ring

theorem Hb_symm (x y : Link n → Lg.𝔤) : Hb Lg R m v x y = Hb Lg R m v y x := by
  unfold Hb; ring

theorem Hb_add_left (x x' y : Link n → Lg.𝔤) :
    Hb Lg R m v (x + x') y = Hb Lg R m v x y + Hb Lg R m v x' y := by
  unfold Hb
  rw [L0_add, qb_add_left, qb_add_right]; ring

theorem Hb_smul_left (c : ℝ) (x y : Link n → Lg.𝔤) :
    Hb Lg R m v (c • x) y = c * Hb Lg R m v x y := by
  unfold Hb
  rw [L0_smul, qb_smul_left, qb_smul_right]; ring

theorem lb_add (x x' : Link n → Lg.𝔤) :
    lb Lg R m g v (x + x') = lb Lg R m g v x + lb Lg R m g v x' := by
  unfold lb
  rw [L0_add, qb_add_left, qb_add_right]; ring

theorem lb_smul (c : ℝ) (x : Link n → Lg.𝔤) :
    lb Lg R m g v (c • x) = c * lb Lg R m g v x := by
  unfold lb
  rw [L0_smul, qb_smul_left, qb_smul_right]; ring

/-- A6 (positivity, general form of `lemma76`): for every plaquette field `φ`, in particular
`φ = L⁰x` on `P_Y` and `0` elsewhere. -/
theorem A6_pos (E : LieEst Lg) (κ : ℝ) (W : ℕ) (hm : KernelOK κ R m) (hW1 : 1 ≤ W)
    (hW : 24 * κ ^ 2 * R * cR R ≤ W) (hn : ∀ i, W + R + 1 ≤ n i) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : 6 * R * W * E.C * s ≤ (8 * κ ^ 2 * cR R)⁻¹)
    (hpl : ∀ z I, Lg.dist1 (hol v z I) ≤ s) (φ : Site n → Fin 3 → Lg.𝔤) :
    3 / (4 * κ) * sq φ ≤ qb Lg R m (T0 Lg v) φ φ ∧
      qb Lg R m (T0 Lg v) φ φ ≤ (κ + 1 / (4 * κ)) * sq φ :=
  lemma76 Lg E n κ R W m hm hW1 hW hn s hs0 hs v hpl φ

/-- A6 for `Q_Y`: `φ = L⁰x` on the plaquettes of `Y`, `0` elsewhere. -/
theorem A6_pos_Y (E : LieEst Lg) (κ : ℝ) (W : ℕ) (hm : KernelOK κ R m) (hW1 : 1 ≤ W)
    (hW : 24 * κ ^ 2 * R * cR R ≤ W) (hn : ∀ i, W + R + 1 ≤ n i) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : 6 * R * W * E.C * s ≤ (8 * κ ^ 2 * cR R)⁻¹)
    (hpl : ∀ z I, Lg.dist1 (hol v z I) ≤ s) (Y : Site n → Fin 3 → Prop) [∀ z I, Decidable (Y z I)]
    (x : Link n → Lg.𝔤) :
    3 / (4 * κ) * sq (fun z I => if Y z I then L0 Lg v x z I else 0) ≤
      qb Lg R m (T0 Lg v) (fun z I => if Y z I then L0 Lg v x z I else 0)
        (fun z I => if Y z I then L0 Lg v x z I else 0) :=
  (A6_pos Lg R m v E κ W hm hW1 hW hn s hs0 hs hpl _).1

end Ext
end Lat3
end UVLean
