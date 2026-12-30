/- Reply 25, job C1: the maps `E_c`. Linear stationary problem on `𝓧_S` with source `y ↦ Hb(ζ,y)`:
existence, uniqueness, additivity and homogeneity. No `sorry`. -/
import LongTable.S11o2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

/-- `y₀ ∈ 𝓧_S` with `Hb(ζ + y₀, y) = 0` for all `y ∈ 𝓧_S`. -/
def Estat (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) (S : Finset (Cube.CS n' N))
    (ζ y0 : Link n' → Lg.𝔤) : Prop :=
  XSL Lg N S y0 ∧ ∀ y, XSL Lg N S y → Ext.Hb Lg R m U (ζ + y0) y = 0

theorem Estat_exists (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) (S : Finset (Cube.CS n' N))
    (hcoer : ∀ y, XSL Lg N S y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y) (ζ : Link n' → Lg.𝔤) :
    ∃ y0, Estat Lg R m U N S ζ y0 := by
  let K := XSsub Lg N S
  let B : K →ₗ[ℝ] K →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => Ext.Hb Lg R m U a.1 b.1)
    (fun a a' b => Ext.Hb_add_left Lg R m U a.1 a'.1 b.1)
    (fun c a b => Ext.Hb_smul_left Lg R m U c a.1 b.1)
    (fun a b b' => Ext.Hb_add_right Lg R m U a.1 b.1 b'.1)
    (fun c a b => Ext.Hb_smul_right Lg R m U c a.1 b.1)
  let ℓ : K →ₗ[ℝ] ℝ :=
    { toFun := fun a => Ext.Hb Lg R m U ζ a.1
      map_add' := fun a b => Ext.Hb_add_right Lg R m U ζ a.1 b.1
      map_smul' := fun c a => Ext.Hb_smul_right Lg R m U c ζ a.1 }
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    by_contra hne
    have h1 : a.1 ≠ 0 := fun h => hne (Subtype.ext h)
    have := hcoer a.1 a.2 h1
    have h2 : Ext.Hb Lg R m U a.1 a.1 = 0 := by
      have := LinearMap.congr_fun ha a
      simpa [B] using this
    linarith
  have hsurj : Function.Surjective B := by
    have hfd : FiniteDimensional ℝ K := inferInstance
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := K)).symm).1 hinj
  obtain ⟨a, ha⟩ := hsurj (-ℓ)
  refine ⟨a.1, a.2, fun y hy => ?_⟩
  have := LinearMap.congr_fun ha ⟨y, hy⟩
  simp only [B, ℓ, LinearMap.mk₂_apply, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [Ext.Hb_add_left]; linarith

theorem Estat_unique (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) (S : Finset (Cube.CS n' N))
    (hcoer : ∀ y, XSL Lg N S y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y) (ζ a b : Link n' → Lg.𝔤)
    (ha : Estat Lg R m U N S ζ a) (hb : Estat Lg R m U N S ζ b) : a = b := by
  have hd : XSL Lg N S (a - b) := (XSsub Lg N S).sub_mem ha.1 hb.1
  have h1 := ha.2 _ hd
  have h2 := hb.2 _ hd
  have hs : ∀ p q c : Link n' → Lg.𝔤, Ext.Hb Lg R m U (p - q) c = Ext.Hb Lg R m U p c - Ext.Hb Lg R m U q c := by
    intro p q c
    have : p - q = p + (-1 : ℝ) • q := by simp [sub_eq_add_neg]
    rw [this, Ext.Hb_add_left, Ext.Hb_smul_left]; ring
  have e : Ext.Hb Lg R m U (a - b) (a - b) = 0 := by
    have : Ext.Hb Lg R m U (ζ + a - (ζ + b)) (a - b) = Ext.Hb Lg R m U (a - b) (a - b) := by
      congr 1; abel
    rw [← this, hs, h1, h2]; ring
  by_contra hne
  have := hcoer _ hd (sub_ne_zero.2 hne)
  linarith

theorem Estat_add (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) (S : Finset (Cube.CS n' N))
    (ζ ζ' a a' : Link n' → Lg.𝔤) (ha : Estat Lg R m U N S ζ a) (ha' : Estat Lg R m U N S ζ' a') :
    Estat Lg R m U N S (ζ + ζ') (a + a') := by
  refine ⟨(XSsub Lg N S).add_mem ha.1 ha'.1, fun y hy => ?_⟩
  have : ζ + ζ' + (a + a') = (ζ + a) + (ζ' + a') := by abel
  rw [this, Ext.Hb_add_left, ha.2 y hy, ha'.2 y hy]; ring

theorem Estat_smul (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) (S : Finset (Cube.CS n' N))
    (c : ℝ) (ζ a : Link n' → Lg.𝔤) (ha : Estat Lg R m U N S ζ a) :
    Estat Lg R m U N S (c • ζ) (c • a) := by
  refine ⟨(XSsub Lg N S).smul_mem c ha.1, fun y hy => ?_⟩
  rw [← smul_add, Ext.Hb_smul_left, ha.2 y hy]; ring

/-- the `a_c` form value: `Hb(ζ + y₀, ζ + y₀)` is `Hb(ζ + y₀, ζ)` (stationarity against `y₀`) -/
theorem Estat_energy (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) (S : Finset (Cube.CS n' N))
    (ζ y0 : Link n' → Lg.𝔤) (h : Estat Lg R m U N S ζ y0) :
    Ext.Hb Lg R m U (ζ + y0) (ζ + y0) = Ext.Hb Lg R m U (ζ + y0) ζ := by
  have := h.2 y0 h.1
  rw [Ext.Hb_add_right, this]; ring

end Blk
end Lat3
end UVLean
