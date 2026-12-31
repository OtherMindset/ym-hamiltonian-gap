/- Job Eb9, part 2: temporal plaquettes, (SF) on good fields, and the kinetic term. No `sorry`. -/
import LongTable.Eb9a

open Finset Filter Topology UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt UVLean.Stmt2 UVLean.Chain

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {L Nt : ℕ} [NeZero L] [NeZero Nt]

theorem shift0_mk3 (x : Sites L) (t : ZMod Nt) :
    Lat3.shift 0 (mk3 L Nt x.1 x.2 t) = mk3 L Nt (x + e0).1 (x + e0).2 t := by
  funext i; fin_cases i <;> simp [Lat3.shift, Lat3.ee, mk3, e0] <;> first | rfl | exact add_zero (M := ZMod L) _ | exact add_zero (M := ZMod Nt) _

theorem shift1_mk3 (x : Sites L) (t : ZMod Nt) :
    Lat3.shift 1 (mk3 L Nt x.1 x.2 t) = mk3 L Nt (x + e1).1 (x + e1).2 t := by
  funext i; fin_cases i <;> simp [Lat3.shift, Lat3.ee, mk3, e1] <;> first | rfl | exact add_zero (M := ZMod L) _ | exact add_zero (M := ZMod Nt) _

theorem shift2_mk3 (x : Sites L) (t : ZMod Nt) :
    Lat3.shift 2 (mk3 L Nt x.1 x.2 t) = mk3 L Nt x.1 x.2 (t + 1) := by
  funext i; fin_cases i <;> simp [Lat3.shift, Lat3.ee, mk3] <;> first | rfl | exact add_zero (M := ZMod L) _ | exact add_zero (M := ZMod Nt) _

theorem hol_spatial (U : Conf (n3 L Nt) G) (t : ZMod Nt) (x : Sites L) :
    hol U (mk3 L Nt x.1 x.2 t) 0 = holS (spat U t) x := by
  show U (_, 0) * U (Lat3.shift 0 _, 1) * (U (Lat3.shift 1 _, 0))⁻¹ * (U (_, 1))⁻¹ = _
  rw [shift0_mk3, shift1_mk3]
  rfl

/-- the temporal plaquette is `U U'⁻¹`, with `U'` the next slice transported back -/
theorem hol_temporal (U : Conf (n3 L Nt) G) (t : ZMod Nt) (x : Sites L) (μ : Fin 2) :
    hol U (mk3 L Nt x.1 x.2 t) μ.succ
      = spat U t (x, μ) * (UVLean.gact (temp U t) (spat U (t + 1)) (x, μ))⁻¹ := by
  have hs : UVLean.shift μ x = x + eμ μ := by
    fin_cases μ
    · refine Prod.ext ?_ ?_ <;> simp [UVLean.shift, eμ, e0]
    · refine Prod.ext ?_ ?_ <;> simp [UVLean.shift, eμ, e1]
  unfold UVLean.gact
  rw [hs]
  fin_cases μ
  · show U (_, 0) * U (Lat3.shift 0 _, 2) * (U (Lat3.shift 2 _, 0))⁻¹ * (U (_, 2))⁻¹ = _
    rw [shift0_mk3, shift2_mk3]
    show U (mk3 L Nt x.1 x.2 t, 0) * U (mk3 L Nt (x + e0).1 (x + e0).2 t, 2)
        * (U (mk3 L Nt x.1 x.2 (t + 1), 0))⁻¹ * (U (mk3 L Nt x.1 x.2 t, 2))⁻¹
      = U (mk3 L Nt x.1 x.2 t, 0) * (U (mk3 L Nt x.1 x.2 t, 2) * U (mk3 L Nt x.1 x.2 (t + 1), 0)
          * (U (mk3 L Nt (x + e0).1 (x + e0).2 t, 2))⁻¹)⁻¹
    group
  · show U (_, 1) * U (Lat3.shift 1 _, 2) * (U (Lat3.shift 2 _, 1))⁻¹ * (U (_, 2))⁻¹ = _
    rw [shift1_mk3, shift2_mk3]
    show U (mk3 L Nt x.1 x.2 t, 1) * U (mk3 L Nt (x + e1).1 (x + e1).2 t, 2)
        * (U (mk3 L Nt x.1 x.2 (t + 1), 1))⁻¹ * (U (mk3 L Nt x.1 x.2 t, 2))⁻¹
      = U (mk3 L Nt x.1 x.2 t, 1) * (U (mk3 L Nt x.1 x.2 t, 2) * U (mk3 L Nt x.1 x.2 (t + 1), 1)
          * (U (mk3 L Nt (x + e1).1 (x + e1).2 t, 2))⁻¹)⁻¹
    group

/-- `dist1` of the relative link is that of the temporal plaquette -/
theorem rel_dist (a b : G) : Lg.dist1 (a⁻¹ * b) = Lg.dist1 (a * b⁻¹) := by
  rw [← Lg.dist1_inv (a * b⁻¹), ← Lg.dist1_conj (a * b⁻¹)⁻¹ a⁻¹]
  congr 1; group

theorem rel_log (a b : G) (h : Lg.dist1 (a * b⁻¹) < 1 / 4) :
    Lg.Log (a * b⁻¹) = -Lg.Ad a (Lg.Log (a⁻¹ * b)) := by
  have h1 : Lg.dist1 (a⁻¹ * b) < 1 / 4 := by rw [rel_dist]; exact h
  have h2 : Lg.dist1 (a⁻¹ * b)⁻¹ < 1 / 4 := by rw [Lg.dist1_inv]; exact h1
  have e : a * b⁻¹ = a * (a⁻¹ * b)⁻¹ * a⁻¹ := by group
  rw [e, Lg.Log_conj _ _ h2, Lg.Log_inv _ h1, map_neg]

/-- **(SF) on good fields**: every slab satisfies it at every plaquette, with `M = q g` -/
theorem sf_of_good (c τ : ℝ) (j m : ℕ) {q g : ℝ} {U : Conf (n3 L Nt) G}
    (hU : U ∈ Dgood Lg (n3 L Nt) q g) (t : ZMod Nt) (R : ℕ) (p : Sites L) :
    (stp c τ j m U t).SF Lg R (q * g) p := by
  intro e _ l _
  obtain ⟨⟨x, y⟩, μ⟩ := l
  have hT := hU (mk3 L Nt x y t) μ.succ
  unfold Fch at hT
  unfold Fhol at hT
  rw [ite_eq_left hT.1, hol_temporal U t (x, y) μ] at hT
  refine ⟨?_, ?_, fun q' _ => ?_⟩
  · show Lg.dist1 (_⁻¹ * _) < 1 / 4
    rw [rel_dist]; exact hT.1
  · show ‖Lg.Log (_⁻¹ * _)‖ ≤ q * g
    have h := hT.2
    rw [rel_log Lg _ _ hT.1, norm_neg, LinearIsometryEquiv.norm_map] at h
    exact h
  · obtain ⟨x', y'⟩ := q'
    have hS := hU (mk3 L Nt x' y' t) 0
    unfold Fch Fhol at hS
    rw [ite_eq_left hS.1, hol_spatial U t (x', y')] at hS
    exact hS

/-- the fields of 8c are the curvatures of the three planes -/
theorem fI_eq (c τ : ℝ) (j m : ℕ) {q g : ℝ} {U : Conf (n3 L Nt) G}
    (hU : U ∈ Dgood Lg (n3 L Nt) q g) (t : ZMod Nt) (x : Sites L) (I : Fin 3) :
    fI Lg (stp c τ j m U t).U ((stp c τ j m U t).θ Lg) ((stp c τ j m U t).F Lg) x I
      = Fch Lg U (mk3 L Nt x.1 x.2 t) I := by
  have h := hU (mk3 L Nt x.1 x.2 t) I
  unfold Fch Fhol
  rw [ite_eq_left h.1]
  have T : ∀ μ : Fin 2, Lg.Log (hol U (mk3 L Nt x.1 x.2 t) μ.succ)
      = -Lg.Ad ((stp c τ j m U t).U (x, μ)) ((stp c τ j m U t).θ Lg (x, μ)) := by
    intro μ
    have h' := (hU (mk3 L Nt x.1 x.2 t) μ.succ).1
    rw [hol_temporal U t x μ] at h' ⊢
    exact rel_log Lg _ _ h'
  fin_cases I
  · show (stp c τ j m U t).F Lg x = Lg.Log (hol U (mk3 L Nt x.1 x.2 t) 0)
    rw [hol_spatial]; rfl
  · exact (T 0).symm
  · exact (T 1).symm

/-- the sites of the 3D torus are (spatial site, time) -/
def siteE : Sites L × ZMod Nt ≃ Site (n3 L Nt) where
  toFun a := mk3 L Nt a.1.1 a.1.2 a.2
  invFun z := ((z 0, z 1), z 2)
  left_inv _ := rfl
  right_inv z := (site_eq L Nt z).symm

/-- **the kinetic term**: the kernel forms of the slabs add up to the quadratic part of `Φ` -/
theorem kin_sum (c τ : ℝ) (j m : ℕ) {q g : ℝ} (S : ℕ) (n : ℕ) (κ : ℝ) {U : Conf (n3 L Nt) G}
    (hU : U ∈ Dgood Lg (n3 L Nt) q g) :
    ∑ t : ZMod Nt, KF Lg (stp c τ j m U t).U S n κ ((stp c τ j m U t).θ Lg) ((stp c τ j m U t).F Lg)
      = (1 / 2) * ∑ z : Site (n3 L Nt), ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d : Fin 3 → ℤ,
          mK S n κ I J d * ⟪Fch Lg U z I, Lg.Ad (Tst U z d) (Fch Lg U (z + dsp (n3 L Nt) d) J)⟫ := by
  rw [← Equiv.sum_comp (siteE (L := L) (Nt := Nt)), Fintype.sum_prod_type_right, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [KF_mK]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun I _ => sum_congr rfl fun J _ =>
    finsum_congr fun d => ?_
  by_cases h : d 2 = 0
  · have ed : d = d3 (d 0, d 1) := by
      funext i; fin_cases i <;> simp [d3, h]
    congr 1
    have es : (siteE (x, t) : Site (n3 L Nt)) + dsp (n3 L Nt) d
        = mk3 L Nt (x + pt L (d 0, d 1)).1 (x + pt L (d 0, d 1)).2 t := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · show t + ((d 2 : ℤ) : ZMod Nt) = t
        rw [h, Int.cast_zero, add_zero]
    have eT : Tst U (siteE (x, t)) d = T2 (spat U t) x (d 0, d 1) := by
      conv_lhs => rw [ed]
      exact Tst_spat U t x (d 0, d 1)
    unfold br
    have e00 : (siteE (x, t) : Site (n3 L Nt)) = mk3 L Nt x.1 x.2 t := rfl
    rw [es, eT, e00, ← fI_eq Lg c τ j m hU t x I, ← fI_eq Lg c τ j m hU t (x + pt L (d 0, d 1)) J]
    rfl
  · have : mK S n κ I J d = 0 := by unfold mK; rw [ite_eq_right h]
    rw [this, zero_mul, zero_mul]

end
end UVLean.Eb
