/- Reply 22, A5, part 8: **A5**, the fibre integral. No `sorry`. -/
import LongTable.S10j2
import LongTable.S8m9
import LongTable.S10e4

open MeasureTheory
open scoped ENNReal

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

open Classical in
/-- `𝒢(V) = {x : |x_e| ≤ N⁴, U(x,V) ∈ 𝒟(p g)}` -/
def Gset (N : ℕ) (V : Conf n G) (p g : ℝ) [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] :
    Set (Xfree n' N → Lg.𝔤) :=
  {x | (∀ e, ‖x e‖ ≤ (N : ℝ) ^ 4) ∧
    Ext.Uxv Lg g (Ucfg N (1 : Link n' → G) V) (ext0 Lg N x) ∈ Dgood Lg n' p g}

section
variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]

theorem measurableSet_Gset (N : ℕ) (V : Conf n G) (p g : ℝ) : MeasurableSet (Gset (n' := n') Lg N V p g) := by
  have h1 : MeasurableSet {x : Xfree n' N → Lg.𝔤 | ∀ e, ‖x e‖ ≤ (N : ℝ) ^ 4} := by
    have : {x : Xfree n' N → Lg.𝔤 | ∀ e, ‖x e‖ ≤ (N : ℝ) ^ 4} = ⋂ e, {x | ‖x e‖ ≤ (N : ℝ) ^ 4} := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun e => measurableSet_le ((measurable_pi_apply e).norm) measurable_const
  have hU : Measurable (fun x : Xfree n' N → Lg.𝔤 =>
      Ext.Uxv Lg g (Ucfg N (1 : Link n' → G) V) (ext0 Lg N x)) := by
    refine measurable_pi_iff.2 fun l => ?_
    unfold Ext.Uxv
    refine (Lg.expo_cont.measurable.comp ((measurable_pi_apply l).comp (measurable_ext0 Lg N) |>.const_smul g)).mul
      measurable_const
  exact h1.inter ((Stmt2.measurableSet_Dgood Lg n' p g).preimage hU)


open Classical in
/-- the value of the integrand on `𝒢(V)` -/
theorem A5_val {R : ℕ} (κ : ℝ) (cG : ℝ) (hcG : 0 < cG) (j : Lg.𝔤 → ℝ)
    (hjb : ∀ y : Lg.𝔤, ‖y‖ ≤ 1 / 8 → 0 < j y ∧ |Real.log (j y)| ≤ ‖y‖ ^ 2)
    (m : Fin 3 → Fin 3 → Cube7.ZP → ℝ) (hm : KernelOK κ R m) (ω : (CubeLink R → G) → ℝ)
    (N : ℕ) (V : Conf n G) (g : ℝ) (hg : 0 < g) (x : Xfree n' N → Lg.𝔤)
    (hx : ∀ e, ‖g • x e‖ ≤ 1 / 8) (hxN : ∀ e, ‖x e‖ ≤ (N : ℝ) ^ 4) :
    ENNReal.ofReal (Real.exp (-Phi Lg g m ω (Ext.Uxv Lg g (Ucfg N (1 : Link n' → G) V) (ext0 Lg N x)))) *
      ∏ e : Xfree n' N, ENNReal.ofReal (cG * g ^ Module.finrank ℝ Lg.𝔤 * j (g • x e)) =
    ENNReal.ofReal ((cG * g ^ Module.finrank ℝ Lg.𝔤) ^ Fintype.card (Xfree n' N)) *
      ENNReal.ofReal (Real.exp (-((1 / 2) * Ext.Qf Lg R m g (Ucfg N (1 : Link n' → G) V) (ext0 Lg N x) +
        ∑ z : Site n', Ext.rtz Lg N j m ω g (Ucfg N (1 : Link n' → G) V) (ext0 Lg N x) z))) := by
  set v : Conf n' G := Ucfg N (1 : Link n' → G) V with hv
  set c : ℝ := cG * g ^ Module.finrank ℝ Lg.𝔤 with hc
  have hc0 : 0 < c := by positivity
  have hjpos : ∀ e, 0 < j (g • x e) := fun e => (hjb _ (hx e)).1
  -- Φ
  have hPhi := Ext.Phi_Uxv Lg κ N j m hm ω g v (ext0 Lg N x)
  -- the truncation is inactive
  have hrt : ∀ z, Ext.rtz Lg N j m ω g v (ext0 Lg N x) z = Ext.rz Lg N j m ω g v (ext0 Lg N x) z := by
    intro z
    unfold Ext.rtz
    rw [if_pos]
    intro e _ ν hf
    unfold ext0; rw [dif_pos hf]; exact hxN _
  -- the log j sum
  have hS3 : ∑ z : Site n', ∑ μ : Fin 3, (if isFree N (z, μ) then Real.log (j (g • ext0 Lg N x (z, μ))) else 0) =
      ∑ e : Xfree n' N, Real.log (j (g • x e)) := by
    have e1 : ∑ z : Site n', ∑ μ : Fin 3, (if isFree N (z, μ) then Real.log (j (g • ext0 Lg N x (z, μ))) else 0) =
        ∑ l : Link n', (if isFree N l then Real.log (j (g • ext0 Lg N x l)) else 0) :=
      (Fintype.sum_prod_type' (fun (z : Site n') (μ : Fin 3) =>
        if isFree N (z, μ) then Real.log (j (g • ext0 Lg N x (z, μ))) else 0)).symm
    rw [e1, ← Finset.sum_filter]
    rw [Finset.sum_subtype (Finset.univ.filter fun l : Link n' => isFree N l) (p := fun l => isFree N l)
      (by intro l; simp)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ext0_free]
  have hprod : ∏ e : Xfree n' N, (c * j (g • x e)) = c ^ Fintype.card (Xfree n' N) *
      Real.exp (∑ e : Xfree n' N, Real.log (j (g • x e))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Real.exp_log (hjpos e)]
  have hnn : ∀ e : Xfree n' N, 0 ≤ c * j (g • x e) := fun e => (mul_pos hc0 (hjpos e)).le
  rw [← ENNReal.ofReal_prod_of_nonneg (fun e _ => hnn e), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (pow_pos hc0 _).le, hprod]
  congr 1
  rw [hPhi, hS3]
  simp only [hrt]
  set A : ℝ := 1 / 2 * Ext.Qf Lg R m g v (ext0 Lg N x) + ∑ z, Ext.rz Lg N j m ω g v (ext0 Lg N x) z with hA
  set L : ℝ := ∑ e : Xfree n' N, Real.log (j (g • x e)) with hL
  have h1 : Real.exp (-(A + L)) * Real.exp L = Real.exp (-A) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(A + L)) * (c ^ Fintype.card (Xfree n' N) * Real.exp L)
      = c ^ Fintype.card (Xfree n' N) * (Real.exp (-(A + L)) * Real.exp L) := by ring
    _ = _ := by rw [h1]

end
end Blk
end Lat3
end UVLean
