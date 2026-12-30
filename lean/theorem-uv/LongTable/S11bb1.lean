/- Reply 28 (B3 lift), step 1: representation of a linear functional on `𝓧_S` by the form `Hb`.
No `sorry`. -/
import LongTable.S11p1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

/-- for every linear functional `ℓ` there is a unique `D ∈ 𝓧_S` with `Hb U D y = ℓ y` on `𝓧_S`. -/
theorem Estat_exists_lin (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ)
    (S : Finset (Cube.CS n' N))
    (hcoer : ∀ y, XSL Lg N S y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
    (ℓ : (Link n' → Lg.𝔤) →ₗ[ℝ] ℝ) :
    ∃ D, XSL Lg N S D ∧ ∀ y, XSL Lg N S y → Ext.Hb Lg R m U D y = ℓ y := by
  let K := XSsub Lg N S
  let B : K →ₗ[ℝ] K →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => Ext.Hb Lg R m U a.1 b.1)
    (fun a a' b => Ext.Hb_add_left Lg R m U a.1 a'.1 b.1)
    (fun c a b => Ext.Hb_smul_left Lg R m U c a.1 b.1)
    (fun a b b' => Ext.Hb_add_right Lg R m U a.1 b.1 b'.1)
    (fun c a b => Ext.Hb_smul_right Lg R m U c a.1 b.1)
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
  obtain ⟨a, ha⟩ := hsurj (ℓ.comp K.subtype)
  refine ⟨a.1, a.2, fun y hy => ?_⟩
  have := LinearMap.congr_fun ha ⟨y, hy⟩
  simpa [B] using this

end Blk
end Lat3
end UVLean
