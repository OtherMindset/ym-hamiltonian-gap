/- Reply 33, job K3: the objects of the abstract K3 and the one-link chart facts. No `sorry`. -/
import LongTable.S13e8
import LongTable.S13e9
import LongTable.S13e6
import LongTable.S11s4

open MeasureTheory MeasureTheory.Measure Module

namespace UVLean
namespace Lat3
namespace K3

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] (Lg : LieData G)
variable {Ex : Type} [Fintype Ex]

/-- `κ₀ = πρ/2` -/
noncomputable def kap0 : ℝ := Real.pi * Lg.ρ / 2

theorem kap0_nonneg : 0 ≤ kap0 Lg := by
  have := Lg.ρ_pos; unfold kap0; positivity

/-- the smallness threshold `σ₀(Lg)` -/
noncomputable def sig0 : ℝ := 1 / (2000 * (1 + kap0 Lg))

theorem sig0_pos : 0 < sig0 Lg := by
  have := kap0_nonneg Lg; unfold sig0; positivity

/-- the right translation constants `c_e = b_e⁻¹ α_e⁻¹ b̂_e` -/
noncomputable def cEl (g : ℝ) (x v : Ex → Lg.𝔤) (α : Ex → G) : Ex → G :=
  fun e => (Lg.expo (g • x e))⁻¹ * (α e)⁻¹ * Lg.expo (g • v e)

/-- `h̃(y)` -/
noncomputable def htil (g : ℝ) (x : Ex → Lg.𝔤) (α c : Ex → G) (y : Ex → Lg.𝔤) : Ex → G :=
  fun e => α e * Lg.expo (g • (x e + y e)) * c e

/-- `y¹(k)` -/
noncomputable def Y1 (g : ℝ) (x : Ex → Lg.𝔤) (α c : Ex → G) (k : Ex → G) : Ex → Lg.𝔤 :=
  fun e => g⁻¹ • Lg.Log ((α e)⁻¹ * k e * (c e)⁻¹) - x e

/-- `y²(k)` -/
noncomputable def Y2 (g : ℝ) (v : Ex → Lg.𝔤) (k : Ex → G) : Ex → Lg.𝔤 :=
  fun e => g⁻¹ • Lg.Log (k e) - v e

/-- the set `S` of group configurations -/
def Sset (g Y : ℝ) (x : Ex → Lg.𝔤) (α c : Ex → G) : Set (Ex → G) :=
  {k | (∀ e, (α e)⁻¹ * k e * (c e)⁻¹ ∈ Chart Lg) ∧ ‖Y1 Lg g x α c k‖ ≤ Y}

/-- a bundle of the numerical hypotheses of K3 -/
structure Hyp (g σ Y : ℝ) (x v : Ex → Lg.𝔤) (α : Ex → G) : Prop where
  g_pos : 0 < g
  σ_nonneg : 0 ≤ σ
  σ_small : σ ≤ sig0 Lg
  Y_nonneg : 0 ≤ Y
  hx : g * (‖x‖ + Y) ≤ σ
  hv : g * ‖v‖ ≤ σ
  hα : ∀ e, Lg.dist1 (α e) ≤ σ

variable {Lg}

theorem Hyp.small_σ {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G} (H : Hyp Lg g σ Y x v α) :
    5 * σ ≤ 1 / 400 ∧ kap0 Lg * (5 * σ) ≤ 1 / 8 := by
  have h0 := kap0_nonneg Lg
  have h1 : σ * (2000 * (1 + kap0 Lg)) ≤ 1 := by
    have := H.σ_small
    unfold sig0 at this
    rw [le_div_iff₀ (by positivity)] at this; exact this
  constructor
  · nlinarith [H.σ_nonneg]
  · nlinarith [H.σ_nonneg, mul_nonneg h0 H.σ_nonneg]

theorem Hyp.xe {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G} (H : Hyp Lg g σ Y x v α) (e : Ex) :
    g * ‖x e‖ ≤ σ := by
  have h1 : ‖x e‖ ≤ ‖x‖ := norm_le_pi_norm x e
  have := H.hx
  nlinarith [H.g_pos, H.Y_nonneg]

theorem Hyp.ve {g σ Y : ℝ} {x v : Ex → Lg.𝔤} {α : Ex → G} (H : Hyp Lg g σ Y x v α) (e : Ex) :
    g * ‖v e‖ ≤ σ := by
  have h1 : ‖v e‖ ≤ ‖v‖ := norm_le_pi_norm v e
  nlinarith [H.hv, H.g_pos]

end K3
end Lat3
end UVLean
