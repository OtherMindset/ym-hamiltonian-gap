/- Reply 24, job B2 (part 1): the Dirichlet minimiser `x^{(c)}(V)` as the stationary point of `Q` on `𝓧_S`:
definition, existence and uniqueness from coercivity, and the minimising property. No `sorry`. -/
import LongTable.S11i6

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

/-- `𝓧_S` for Lie-algebra valued fields -/
def XSL (N : ℕ) (S : Finset (Cube.CS n' N)) (x : Link n' → Lg.𝔤) : Prop :=
  (∀ l, ¬ isFree N l → x l = 0) ∧ ∀ c, c ∉ S → ∀ l, linkInClosedCell N c l → x l = 0

/-- the submodule `𝓧_S` -/
def XSsub (N : ℕ) (S : Finset (Cube.CS n' N)) : Submodule ℝ (Link n' → Lg.𝔤) where
  carrier := {x | XSL Lg N S x}
  add_mem' := fun {a b} ha hb => ⟨fun l hl => by simp [ha.1 l hl, hb.1 l hl],
    fun c hc l hcl => by simp [ha.2 c hc l hcl, hb.2 c hc l hcl]⟩
  zero_mem' := ⟨fun l _ => rfl, fun c _ l _ => rfl⟩
  smul_mem' := fun a x hx => ⟨fun l hl => by simp [hx.1 l hl], fun c hc l hcl => by simp [hx.2 c hc l hcl]⟩

/-- `x` is the Dirichlet minimiser of `Q(·; U)` over `𝓧_S`: it lies in `𝓧_S` and is stationary there. -/
def DirStat (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U : Conf n' G) (N : ℕ)
    (S : Finset (Cube.CS n' N)) (x : Link n' → Lg.𝔤) : Prop :=
  XSL Lg N S x ∧ ∀ y, XSL Lg N S y → Ext.Hb Lg R m U x y + Ext.lb Lg R m g U y = 0

theorem DirStat_min (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U : Conf n' G) (N : ℕ)
    (S : Finset (Cube.CS n' N)) (x : Link n' → Lg.𝔤) (hx : DirStat Lg R m g U N S x)
    (hpos : ∀ y, XSL Lg N S y → 0 ≤ Ext.Hb Lg R m U y y) (y : Link n' → Lg.𝔤) (hy : XSL Lg N S y) :
    Ext.Qf Lg R m g U x ≤ Ext.Qf Lg R m g U y := by
  have hd : XSL Lg N S (y - x) := (XSsub Lg N S).sub_mem hy hx.1
  have h1 := hx.2 (y - x) hd
  have e1 : y = x + (y - x) := by abel
  rw [Ext.Q_decomp, Ext.Q_decomp]
  have e2 : Ext.Hb Lg R m U y y = Ext.Hb Lg R m U x x + 2 * Ext.Hb Lg R m U x (y - x) + Ext.Hb Lg R m U (y - x) (y - x) := by
    conv_lhs => rw [e1]
    rw [Ext.Hb_add_left, Ext.Hb_add_right, Ext.Hb_add_right, Ext.Hb_symm Lg R m U (y - x) x]; ring
  have e3 : Ext.lb Lg R m g U y = Ext.lb Lg R m g U x + Ext.lb Lg R m g U (y - x) := by
    conv_lhs => rw [e1]
    rw [Ext.lb_add]
  have := hpos (y - x) hd
  nlinarith


theorem DirStat_exists (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U : Conf n' G) (N : ℕ)
    (S : Finset (Cube.CS n' N))
    (hcoer : ∀ y, XSL Lg N S y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y) :
    ∃ x, DirStat Lg R m g U N S x := by
  let K := XSsub Lg N S
  let B : K →ₗ[ℝ] K →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => Ext.Hb Lg R m U a.1 b.1)
    (fun a a' b => Ext.Hb_add_left Lg R m U a.1 a'.1 b.1)
    (fun c a b => Ext.Hb_smul_left Lg R m U c a.1 b.1)
    (fun a b b' => Ext.Hb_add_right Lg R m U a.1 b.1 b'.1)
    (fun c a b => Ext.Hb_smul_right Lg R m U c a.1 b.1)
  let ℓ : K →ₗ[ℝ] ℝ :=
    { toFun := fun a => Ext.lb Lg R m g U a.1
      map_add' := fun a b => Ext.lb_add Lg R m g U a.1 b.1
      map_smul' := fun c a => Ext.lb_smul Lg R m g U c a.1 }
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
  simp [B, ℓ] at this
  linarith


theorem DirStat_unique (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (U : Conf n' G) (N : ℕ)
    (S : Finset (Cube.CS n' N))
    (hcoer : ∀ y, XSL Lg N S y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
    (x x' : Link n' → Lg.𝔤) (hx : DirStat Lg R m g U N S x) (hx' : DirStat Lg R m g U N S x') :
    x = x' := by
  have hd : XSL Lg N S (x - x') := (XSsub Lg N S).sub_mem hx.1 hx'.1
  have h1 := hx.2 (x - x') hd
  have h2 := hx'.2 (x - x') hd
  have e : Ext.Hb Lg R m U x (x - x') - Ext.Hb Lg R m U x' (x - x') = Ext.Hb Lg R m U (x - x') (x - x') := by
    have hs : ∀ a b c : Link n' → Lg.𝔤, Ext.Hb Lg R m U (a - b) c = Ext.Hb Lg R m U a c - Ext.Hb Lg R m U b c := by
      intro a b c
      have : a - b = a + (-1 : ℝ) • b := by simp [sub_eq_add_neg]
      rw [this, Ext.Hb_add_left, Ext.Hb_smul_left]; ring
    rw [hs]
  by_contra hne
  have := hcoer (x - x') hd (sub_ne_zero.2 hne)
  linarith

end Blk
end Lat3
end UVLean
