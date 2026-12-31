/- Job Eb9, part 9: smallness of the small step on good cubes, gauge invariance and conjugation
invariance of `ω`. No `sorry`. -/
import LongTable.Eb9h

open Finset Filter Topology UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3 MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt UVLean.Stmt2 UVLean.Cluster UVLean.Signed UVLean.Chain

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G) {N : ℕ} [NeZero N] {w R : ℕ} (c : CubeLink R → G)

theorem dist_le_log (hρ : 1 ≤ Lg.ρ) (g : G) (h : Lg.dist1 g < 1 / 4) :
    Lg.dist1 g ≤ ‖Lg.Log g‖ := by
  rw [Lg.norm_Log g h]
  have x0 : 0 ≤ ‖Lg.Log g‖ / (2 * Lg.ρ) := div_nonneg (norm_nonneg _) (by linarith)
  have s := Real.sin_le x0
  have d : ‖Lg.Log g‖ / (2 * Lg.ρ) ≤ ‖Lg.Log g‖ / 2 :=
    div_le_div_of_nonneg_left (norm_nonneg _) two_pos (by linarith)
  linarith

theorem pμ_eμ (μ : Fin 2) : (eμ μ : Sites N) = pt N (pμ μ) := eμ_pt μ

theorem pμ_abs (μ : Fin 2) : (0 ≤ (pμ μ).1 ∧ (pμ μ).1 ≤ 1) ∧ (0 ≤ (pμ μ).2 ∧ (pμ μ).2 ≤ 1) := by
  fin_cases μ <;> simp [pμ]

/-- `θ` of the small step -/
noncomputable def cθ (w : ℕ) : EE N N Lg.𝔤 := thU Lg (aU c w) (aV c w)

noncomputable def cF (w : ℕ) : FF N N Lg.𝔤 := FU Lg (aU c w)

open Classical in
/-- `F` cut to the interior of the window -/
noncomputable def cF' (w : ℕ) : FF N N Lg.𝔤 :=
  WithLp.toLp 2 fun q => if ∃ z : Z2, (|z.1| ≤ (w : ℤ) - 1 ∧ |z.2| ≤ (w : ℤ) - 1) ∧ q = pt N z
    then cF Lg c w q else 0

theorem cterm_eq (P : Par) (k : ℕ) :
    cterm D Lg c P w k N = pterm D Lg P (aU (N := N) c w) (cθ Lg c w) (cF Lg c w) k 0 := by
  have e1 : (cStep (N := N) c P w).θ Lg = cθ Lg c w := rfl
  have e2 : (cStep (N := N) c P w).F Lg = cF Lg c w := rfl
  have e3 : (cStep (N := N) c P w).U = aU c w := rfl
  unfold cterm
  rw [slabT_eq, e1, e2, e3]
  rfl

variable (hR : R = 2 * w + 1) {q g : ℝ} (hc : cGood Lg c q g) (hN : 2 * w < N)
include hR hc

/-- temporal plaquettes give `θ` everywhere -/
theorem cθ_small (hq : 0 ≤ q * g) (l : Link N) :
    Lg.dist1 ((aU c w l)⁻¹ * aV c w l) < 1 / 4 ∧ ‖cθ Lg c w l‖ ≤ q * g := by
  have key : Lg.dist1 ((aU c w l)⁻¹ * aV c w l) < 1 / 4
      ∧ ‖Lg.Log ((aU c w l)⁻¹ * aV c w l)‖ ≤ q * g := by
    by_cases h : ∃ z ∈ Win w, l.1 = pt N z
    · have s := h.choose_spec
      have eU : aU c w l = cS c w 0 h.choose l.2 := by unfold aU wfield; rw [dif_pos h]
      have eV : aV c w l = cV c w h.choose l.2 := by unfold aV wfield; rw [dif_pos h]
      have b := mem_Win.1 s.1
      have b1 := abs_le.1 b.1
      have b2 := abs_le.1 b.2
      obtain ⟨pc, hh⟩ := hol_cube_t c hR h.choose l.2 b1.1 b2.1 b1.2 b2.2
      have gd := hc _ _ pc
      rw [hh] at gd
      obtain ⟨d, f⟩ := gd
      unfold Fhol at f
      rw [ite_eq_left d] at f
      rw [eU, eV]
      refine ⟨by rw [rel_dist]; exact d, ?_⟩
      rw [rel_log Lg _ _ d, norm_neg, LinearIsometryEquiv.norm_map] at f
      exact f
    · have eU : aU c w l = 1 := by unfold aU wfield; rw [dif_neg h]
      have eV : aV c w l = 1 := by unfold aV wfield; rw [dif_neg h]
      rw [eU, eV, inv_one, one_mul, Lg.dist1_one, Lg.Log_one, norm_zero]
      exact ⟨by norm_num, hq⟩
  exact key

include hN

/-- spatial plaquettes give `F` in the interior of the window -/
theorem cF_small (z : Z2) (h1 : |z.1| ≤ (w : ℤ) - 1) (h2 : |z.2| ≤ (w : ℤ) - 1) :
    Lg.dist1 (holS (aU (N := N) c w) (pt N z)) < 1 / 4 ∧ ‖cF Lg c w (pt N z)‖ ≤ q * g := by
  have b1 := abs_le.1 h1
  have b2 := abs_le.1 h2
  have at' : ∀ (y : Z2) (μ : Fin 2), |y.1| ≤ (w : ℤ) → |y.2| ≤ (w : ℤ) →
      aU (N := N) c w (pt N y, μ) = cS c w 0 y μ := fun y μ a b =>
    wfield_at hN _ y (mem_Win.2 ⟨a, b⟩) μ
  have e0' : pt N z + e0 = pt N (z + pμ 0) := by
    rw [pt_add]; exact congrArg (pt N z + ·) (pμ_eμ (N := N) 0)
  have e1' : pt N z + e1 = pt N (z + pμ 1) := by
    rw [pt_add]; exact congrArg (pt N z + ·) (pμ_eμ (N := N) 1)
  have hh : holS (aU (N := N) c w) (pt N z)
      = cS c w 0 z 0 * cS c w 0 (z + pμ 0) 1 * (cS c w 0 (z + pμ 1) 0)⁻¹ * (cS c w 0 z 1)⁻¹ := by
    have q0 := pμ_abs 0
    have q1 := pμ_abs 1
    unfold holS
    rw [e0', e1', at' z 0 (by omega) (by omega), at' z 1 (by omega) (by omega),
      at' (z + pμ 0) 1 (abs_le.2 ⟨by show _ ≤ z.1 + _; omega, by show z.1 + _ ≤ _; omega⟩)
        (abs_le.2 ⟨by show _ ≤ z.2 + _; omega, by show z.2 + _ ≤ _; omega⟩),
      at' (z + pμ 1) 0 (abs_le.2 ⟨by show _ ≤ z.1 + _; omega, by show z.1 + _ ≤ _; omega⟩)
        (abs_le.2 ⟨by show _ ≤ z.2 + _; omega, by show z.2 + _ ≤ _; omega⟩)]
  obtain ⟨pc, hq⟩ := hol_cube_s c hR 0 (by omega) z (by omega) (by omega) (by omega) (by omega)
  have gd := hc _ _ pc
  rw [hq] at gd
  obtain ⟨d, f⟩ := gd
  unfold Fhol at f
  rw [ite_eq_left d] at f
  have e : cF Lg c w (pt N z) = Lg.Log (holS (aU (N := N) c w) (pt N z)) := rfl
  rw [e, hh]
  exact ⟨d, f⟩

theorem cF'_small (hq : 0 ≤ q * g) (p : Sites N) : ‖cF' Lg c w p‖ ≤ q * g := by
  classical
  show ‖ite _ (cF Lg c w p) 0‖ ≤ q * g
  split
  · rename_i h
    obtain ⟨z, ⟨h1, h2⟩, rfl⟩ := h
    exact (cF_small Lg c hR hc hN z h1 h2).2
  · rw [norm_zero]; exact hq

/-- **the small step satisfies (SF)** around the origin -/
theorem cStep_SF (P : Par) (k : ℕ) (hw : k + P.m + 6 ≤ w) (hq : 0 ≤ q * g) (p : Sites N)
    (hp : p ∈ boxP (0 : Sites N) k) :
    (cStep (N := N) c P w).SF Lg (P.m + 2) (q * g) p := by
  intro e he l hl
  have th := cθ_small (N := N) Lg c hR hc hq l
  refine ⟨th.1, th.2, fun q' hq' => ?_⟩
  obtain ⟨a, b, ha, hb, ep⟩ := (mem_boxP (0 : Sites N) p k).1 hp
  have ep' : p = pt N (((a : ℤ) - k), ((b : ℤ) - k)) := by
    rw [ep]; unfold pt
    refine Prod.ext ?_ ?_
    · show (0 : ZMod N) + (a : ZMod N) - (k : ZMod N) = (((a : ℤ) - k : ℤ) : ZMod N)
      push_cast; ring
    · show (0 : ZMod N) + (b : ZMod N) - (k : ZMod N) = (((b : ℤ) - k : ℤ) : ZMod N)
      push_cast; ring
  obtain ⟨y, ey, y1, y2⟩ := ball_win p e he (P.m + 2) l hl
  have ak : |(a : ℤ) - k| ≤ k := by rw [abs_le]; omega
  have bk : |(b : ℤ) - k| ≤ k := by rw [abs_le]; omega
  set z : Z2 := (((a : ℤ) - k), ((b : ℤ) - k)) + y with hz
  have el : l.1 = pt N z := by rw [ey, ep', ← pt_add]
  have z1 : |z.1| ≤ (w : ℤ) - 2 := by
    have := abs_add_le ((a : ℤ) - k) y.1
    show |(a : ℤ) - k + y.1| ≤ _
    push_cast at y1; omega
  have z2 : |z.2| ≤ (w : ℤ) - 2 := by
    have := abs_add_le ((b : ℤ) - k) y.2
    show |(b : ℤ) - k + y.2| ≤ _
    push_cast at y2; omega
  have near : ∀ v : Z2, |v.1| ≤ 1 → |v.2| ≤ 1 →
      Lg.dist1 (holS (aU (N := N) c w) (pt N (z + v))) < 1 / 4
        ∧ ‖cF Lg c w (pt N (z + v))‖ ≤ q * g := by
    intro v v1 v2
    refine cF_small Lg c hR hc hN _ ?_ ?_
    · have := abs_add_le z.1 v.1
      show |z.1 + v.1| ≤ _
      omega
    · have := abs_add_le z.2 v.2
      show |z.2 + v.2| ≤ _
      omega
  have : ∃ v : Z2, |v.1| ≤ 1 ∧ |v.2| ≤ 1 ∧ q' = pt N (z + v) := by
    have m1 := (eμ_sub (L := N) l.1).1
    have m0 := (eμ_sub (L := N) l.1).2
    have z0 : l.1 = pt N (z + 0) := by rw [add_zero]; exact el
    unfold plaqOf at hq'
    split at hq' <;> simp only [mem_insert, mem_singleton] at hq' <;> rcases hq' with rfl | rfl
    · exact ⟨0, by simp, by simp, z0⟩
    · exact ⟨(0, -1), by simp, by simp, by rw [m1, el, ← pt_add]⟩
    · exact ⟨(-1, 0), by simp, by simp, by rw [m0, el, ← pt_add]⟩
    · exact ⟨0, by simp, by simp, z0⟩
  obtain ⟨v, v1, v2, rfl⟩ := this
  exact near v v1 v2

end

/-! ## gauge invariance -/

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G) {N : ℕ} [NeZero N] {w R : ℕ} (c : CubeLink R → G)

theorem extC_gact (h : (Fin 3 → ℕ) → G) (v : Fin 3 → ℕ) (μ : Fin 3) (h1 : ∀ i, v i ≤ R)
    (h2 : v μ < R) :
    extC (gactC h c) (v, μ) = h v * extC c (v, μ) * (h (v + Pi.single μ 1))⁻¹ := by
  rw [extC_of _ v μ h1 h2, extC_of _ v μ h1 h2]; rfl

theorem holC_gact (h : (Fin 3 → ℕ) → G) (v : Fin 3 → ℕ) (I : Fin 3) (pc : plaqInCube R v I) :
    holC (gactC h c) v I = h v * holC c v I * (h v)⁻¹ := by
  obtain ⟨h1, a, b⟩ := pc
  have ne : (planeDirs I).1 ≠ (planeDirs I).2 := by fin_cases I <;> decide
  have key : ∀ μ ν : Fin 3, μ ≠ ν → v μ < R → v ν < R →
      extC (gactC h c) (v, μ) * extC (gactC h c) (v + Pi.single μ 1, ν)
          * (extC (gactC h c) (v + Pi.single ν 1, μ))⁻¹ * (extC (gactC h c) (v, ν))⁻¹
        = h v * (extC c (v, μ) * extC c (v + Pi.single μ 1, ν)
          * (extC c (v + Pi.single ν 1, μ))⁻¹ * (extC c (v, ν))⁻¹) * (h v)⁻¹ := by
    intro μ ν ne a b
    have shift_le : ∀ κ : Fin 3, v κ < R → ∀ i, (v + Pi.single κ 1 : Fin 3 → ℕ) i ≤ R := by
      intro κ hκ i
      by_cases e : i = κ
      · subst e; simp; omega
      · simp [e]; exact h1 i
    have v1 : (v + Pi.single μ 1 : Fin 3 → ℕ) ν < R := by
      have : (v + Pi.single μ 1 : Fin 3 → ℕ) ν = v ν := by
        simp [Ne.symm ne]
      rw [this]; exact b
    have v2 : (v + Pi.single ν 1 : Fin 3 → ℕ) μ < R := by
      have : (v + Pi.single ν 1 : Fin 3 → ℕ) μ = v μ := by
        simp [ne]
      rw [this]; exact a
    rw [extC_gact c h v μ h1 a, extC_gact c h _ ν (shift_le μ a) v1,
      extC_gact c h _ μ (shift_le ν b) v2, extC_gact c h v ν h1 b]
    have comm : (v + Pi.single ν 1 : Fin 3 → ℕ) + Pi.single μ 1
        = v + Pi.single μ 1 + Pi.single ν 1 := add_right_comm _ _ _
    rw [comm]
    group
  exact key _ _ ne a b

theorem Fhol_conj (hG : GrpOK Lg) (h g : G) : ‖Fhol Lg (h * g * h⁻¹)‖ = ‖Fhol Lg g‖ := by
  unfold Fhol
  rw [Lg.dist1_conj]
  split
  · rw [hG.logc, LinearIsometryEquiv.norm_map]
  · rfl

theorem cGood_gact (hG : GrpOK Lg) (h : (Fin 3 → ℕ) → G) {q g : ℝ} :
    cGood Lg (gactC h c) q g ↔ cGood Lg c q g := by
  have e : ∀ v I, plaqInCube R v I →
      ((Lg.dist1 (holC (gactC h c) v I) < 1 / 4 ∧ ‖Fhol Lg (holC (gactC h c) v I)‖ ≤ q * g)
      ↔ (Lg.dist1 (holC c v I) < 1 / 4 ∧ ‖Fhol Lg (holC c v I)‖ ≤ q * g)) := by
    intro v I pc
    rw [holC_gact c h v I pc, Lg.dist1_conj, Fhol_conj Lg hG]
  exact forall_congr' fun v => forall_congr' fun I => forall_congr' fun pc => e v I pc

/-- **the raw cube term is gauge invariant** -/
theorem cterm_gauge (hp : ∀ t (g h : G), D.p t (h * g * h⁻¹) = D.p t g)
    (hfc : ∀ g h : G, D.f (h * g * h⁻¹) = D.f g) (hG : GrpOK Lg) (hA : AdMeas Lg)
    (hK : KernelFacts D) (hf : Continuous D.f) (P : Par) (hτ : 0 < P.τ) (hR : R = 2 * w + 1)
    (hN : 2 * (w + 1) < N) (k : ℕ) (hw : k + P.m + 6 ≤ w) (h : (Fin 3 → ℕ) → G) :
    cterm D Lg (gactC h c) P w k N = cterm D Lg c P w k N := by
  classical
  have hN' : 2 * w < N := by omega
  -- the gauge function on the small torus
  let h0 : Sites N → G := fun x =>
    if hx : ∃ z ∈ Win (w + 1), x = pt N z then h (cpos w hx.choose 0) else 1
  have h0_at : ∀ z : Z2, |z.1| ≤ ((w + 1 : ℕ) : ℤ) → |z.2| ≤ ((w + 1 : ℕ) : ℤ) →
      h0 (pt N z) = h (cpos w z 0) := by
    intro z z1 z2
    have hx : ∃ z' ∈ Win (w + 1), pt N z = pt N z' := ⟨z, mem_Win.2 ⟨z1, z2⟩, rfl⟩
    simp only [h0, dif_pos hx]
    have s := hx.choose_spec
    have a := mem_Win.1 s.1
    have := pt_inj (K := w + 1) hN z hx.choose z1 z2 a.1 a.2 s.2
    rw [← this]
  have link : ∀ z : Z2, |z.1| ≤ (w : ℤ) → |z.2| ≤ (w : ℤ) → ∀ μ : Fin 2,
      (aU (N := N) (gactC h c) w (pt N z, μ) = gactS h0 (aU c w) (pt N z, μ)) ∧
      (aV (N := N) (gactC h c) w (pt N z, μ) = gactS h0 (aV c w) (pt N z, μ)) := by
    intro z z1 z2 μ
    have b1 := abs_le.1 z1
    have b2 := abs_le.1 z2
    have q := pμ_abs μ
    have zμ1 : |(z + pμ μ).1| ≤ ((w + 1 : ℕ) : ℤ) := by
      rw [abs_le]; show _ ≤ z.1 + _ ∧ z.1 + _ ≤ _; push_cast; omega
    have zμ2 : |(z + pμ μ).2| ≤ ((w + 1 : ℕ) : ℤ) := by
      rw [abs_le]; show _ ≤ z.2 + _ ∧ z.2 + _ ≤ _; push_cast; omega
    have e : pt N z + eμ μ = pt N (z + pμ μ) := by
      rw [pt_add]; exact congrArg (pt N z + ·) (pμ_eμ (N := N) μ)
    have zw : z ∈ Win w := mem_Win.2 ⟨z1, z2⟩
    have Z1 : |z.1| ≤ ((w + 1 : ℕ) : ℤ) := by push_cast; omega
    have Z2' : |z.2| ≤ ((w + 1 : ℕ) : ℤ) := by push_cast; omega
    -- the cube links
    have slice : ∀ t : ℕ, t ≤ 1 → cS (gactC h c) w t z μ
        = h (cpos w z t) * cS c w t z μ * (h (cpos w (z + pμ μ) t))⁻¹ := by
      intro t ht
      unfold cS
      rw [extC_gact c h _ _ (cpos_le z t hR (by omega) (by omega) ht) (by
        fin_cases μ
        · show (z.1 + w).toNat < R; omega
        · show (z.2 + w).toNat < R; omega), cpos_single z t μ b1.1 b2.1]
    have temp : ∀ y : Z2, -(w : ℤ) ≤ y.1 → y.1 ≤ w + 1 → -(w : ℤ) ≤ y.2 → y.2 ≤ w + 1 →
        cT (gactC h c) w y = h (cpos w y 0) * cT c w y * (h (cpos w y 1))⁻¹ := by
      intro y a1 a2 a3 a4
      unfold cT
      rw [extC_gact c h _ _ (cpos_le y 0 hR a2 a4 (by omega)) (by show (0 : ℕ) < R; omega),
        cpos_time]
    constructor
    · show wfield w (cS (gactC h c) w 0) (pt N z, μ)
        = h0 (pt N z) * wfield w (cS c w 0) (pt N z, μ) * (h0 (pt N z + eμ μ))⁻¹
      rw [wfield_at hN' _ z zw, wfield_at hN' _ z zw, e, h0_at z Z1 Z2', h0_at _ zμ1 zμ2]
      exact slice 0 (by omega)
    · show wfield w (cV (gactC h c) w) (pt N z, μ)
        = h0 (pt N z) * wfield w (cV c w) (pt N z, μ) * (h0 (pt N z + eμ μ))⁻¹
      rw [wfield_at hN' _ z zw, wfield_at hN' _ z zw, e, h0_at z Z1 Z2', h0_at _ zμ1 zμ2]
      have t1 := temp z b1.1 (by omega) b2.1 (by omega)
      have t2 := temp (z + pμ μ) (by show _ ≤ z.1 + _; omega) (by show z.1 + _ ≤ _; omega)
        (by show _ ≤ z.2 + _; omega) (by show z.2 + _ ≤ _; omega)
      unfold cV
      rw [t1, t2, slice 1 le_rfl]
      group
  have agree : AgreeW Lg (aU (N := N) (gactC h c) w) (cθ Lg (gactC h c) w) (cF Lg (gactC h c) w)
      0 (w - 1) (gactS h0 (aU c w)) (gaugeY Lg h0 (cθ Lg c w)) (gaugeF Lg h0 (cF Lg c w)) := by
    intro z z1 z2 μ
    rw [zero_add]
    have z1' : |z.1| ≤ (w : ℤ) := by omega
    have z2' : |z.2| ≤ (w : ℤ) := by omega
    obtain ⟨lU, lV⟩ := link z z1' z2' μ
    refine ⟨lU, ?_, ?_⟩
    · show Lg.Log _ = Lg.Ad (h0 (pt N z + eμ μ)) (Lg.Log _)
      rw [lU, lV, ← hG.logc]
      refine congrArg Lg.Log ?_
      unfold gactS
      group
    · show Lg.Log (holS (aU (gactC h c) w) (pt N z)) = Lg.Ad (h0 (pt N z)) (Lg.Log _)
      rw [← hG.logc]
      refine congrArg Lg.Log ?_
      have w1 : 1 ≤ w := by omega
      have s1 := abs_le.1 z1
      have s2 := abs_le.1 z2
      have e0' : pt N z + e0 = pt N (z + pμ 0) := by
        rw [pt_add]; exact congrArg (pt N z + ·) (pμ_eμ (N := N) 0)
      have e1' : pt N z + e1 = pt N (z + pμ 1) := by
        rw [pt_add]; exact congrArg (pt N z + ·) (pμ_eμ (N := N) 1)
      have inw : ∀ ν : Fin 2, |(z + pμ ν).1| ≤ (w : ℤ) ∧ |(z + pμ ν).2| ≤ (w : ℤ) := by
        intro ν
        have q := pμ_abs ν
        constructor
        · rw [abs_le]; show _ ≤ z.1 + _ ∧ z.1 + _ ≤ _; omega
        · rw [abs_le]; show _ ≤ z.2 + _ ∧ z.2 + _ ≤ _; omega
      have hol : holS (aU (N := N) (gactC h c) w) (pt N z)
          = holS (gactS h0 (aU c w)) (pt N z) := by
        unfold holS
        rw [e0', e1', (link z z1' z2' 0).1, (link z z1' z2' 1).1,
          (link _ (inw 0).1 (inw 0).2 1).1, (link _ (inw 1).1 (inw 1).2 0).1]
      rw [hol]
      have a : pt N z + e1 + e0 = pt N z + e0 + e1 := by abel
      simp only [holS, gactS, eμ, Fin.isValue, ↓reduceIte, one_ne_zero, a]
      group
  rw [cterm_eq, cterm_eq]
  rw [pterm_agree D Lg P (K := w - 1) (k := k) (by omega) agree]
  exact pterm_gauge hp hfc hG hA hK hf P hτ h0 _ _ _ k 0

end

/-! ## conjugation on U(1) -/

section
variable {D : Gauge Circle} {N : ℕ} [NeZero N] {w R : ℕ} (c : CubeLink R → Circle)

theorem holC_inv (v : Fin 3 → ℕ) (I : Fin 3) :
    holC (fun l => (c l)⁻¹) v I = (holC c v I)⁻¹ := by
  have e : ∀ p, extC (fun l => (c l)⁻¹) p = (extC c p)⁻¹ := by
    intro p
    unfold extC
    split
    · rfl
    · exact inv_one.symm
  unfold holC
  simp only [e, mul_inv]

theorem Fhol_inv (g : Circle) : ‖Fhol lieU1 g⁻¹‖ = ‖Fhol lieU1 g‖ := by
  unfold Fhol
  rw [lieU1.dist1_inv]
  split
  · exact u1_Log_inv_norm g
  · rfl

theorem cGood_inv {q g : ℝ} :
    cGood lieU1 (fun l => (c l)⁻¹) q g ↔ cGood lieU1 c q g := by
  refine forall_congr' fun v => forall_congr' fun I => forall_congr' fun _ => ?_
  rw [holC_inv, lieU1.dist1_inv, Fhol_inv]

/-- **the raw cube term on U(1) is invariant under conjugation, on good cubes** -/
theorem cterm_inv (hK : KernelFacts D) (hf : Continuous D.f) (hfi : ∀ g : Circle, D.f g⁻¹ = D.f g)
    (hfc : ∀ g h : Circle, D.f (h * g * h⁻¹) = D.f g) (hA : AdMeas lieU1) (P : Par) (hτ : 0 < P.τ)
    (hκ0 : 0 ≤ P.κ lieU1) (hκ1 : P.κ lieU1 ≤ 1 / 16) (hR : R = 2 * w + 1) (hN : 2 * w < N) (k : ℕ)
    (hw : k + P.m + 6 ≤ w) {q g : ℝ} (hq : 0 ≤ q * g) (hq1 : q * g ≤ 1 / 300)
    (hc : cGood lieU1 c q g) :
    cterm D lieU1 (fun l => (c l)⁻¹) P w k N = cterm D lieU1 c P w k N := by
  classical
  have einv : ∀ p, extC (fun l => (c l)⁻¹) p = (extC c p)⁻¹ := by
    intro p
    unfold extC
    split
    · rfl
    · exact inv_one.symm
  have fS : ∀ t, cS (fun l => (c l)⁻¹) w t = fun z μ => (cS c w t z μ)⁻¹ := fun t => by
    funext z μ; exact einv _
  have fV : cV (fun l => (c l)⁻¹) w = fun z μ => (cV c w z μ)⁻¹ := by
    funext z μ
    unfold cV cT
    rw [fS]
    simp only [einv, mul_inv]
  have wi : ∀ f : Z2 → Fin 2 → Circle,
      wfield (N := N) w (fun z μ => (f z μ)⁻¹) = fun l => (wfield w f l)⁻¹ := by
    intro f
    funext l
    unfold wfield
    split
    · rfl
    · exact inv_one.symm
  have eU : aU (N := N) (fun l => (c l)⁻¹) w = fun l => (aU c w l)⁻¹ := by
    unfold aU; rw [fS]; exact wi _
  have eV : aV (N := N) (fun l => (c l)⁻¹) w = fun l => (aV c w l)⁻¹ := by
    unfold aV; rw [fV]; exact wi _
  have small := cθ_small (N := N) lieU1 c hR hc hq
  have ne_of : ∀ a : Circle, lieU1.dist1 a < 1 / 4 → a ≠ -1 := by
    intro a ha h
    have two : lieU1.dist1 (-1) = 2 := by
      show ‖((-1 : Circle) : ℂ) - 1‖ = 2
      have e : ((-1 : Circle) : ℂ) = -1 := by simp
      rw [e, show (-1 : ℂ) - 1 = -2 by ring]
      simp
    rw [h, two] at ha
    norm_num at ha
  have eθ : cθ (N := N) lieU1 (fun l => (c l)⁻¹) w = -(cθ lieU1 c w) := by
    ext l
    show lieU1.Log ((aU (N := N) (fun l => (c l)⁻¹) w l)⁻¹ * aV (fun l => (c l)⁻¹) w l)
      = -(lieU1.Log ((aU c w l)⁻¹ * aV c w l))
    rw [eU, eV]
    have e : ((aU (N := N) c w l)⁻¹)⁻¹ * (aV c w l)⁻¹ = ((aU c w l)⁻¹ * aV c w l)⁻¹ := by
      rw [mul_inv]
    rw [e]
    exact u1_log_inv _ (ne_of _ (small l).1)
  have ag : AgreeW lieU1 (aU (N := N) c w) (cθ lieU1 c w) (cF lieU1 c w) 0 (w - 1)
      (aU c w) (cθ lieU1 c w) (cF' lieU1 c w) := by
    intro z z1 z2 μ
    rw [zero_add]
    have w1 : 1 ≤ w := by omega
    refine ⟨rfl, rfl, ?_⟩
    have h : ∃ y : Z2, (|y.1| ≤ (w : ℤ) - 1 ∧ |y.2| ≤ (w : ℤ) - 1) ∧ pt N z = pt N y :=
      ⟨z, ⟨by omega, by omega⟩, rfl⟩
    exact (ite_eq_left h).symm
  have ag' : AgreeW lieU1 (aU (N := N) (fun l => (c l)⁻¹) w) (cθ lieU1 (fun l => (c l)⁻¹) w)
      (cF lieU1 (fun l => (c l)⁻¹) w) 0 (w - 1)
      (fun l => (aU c w l)⁻¹) (-(cθ lieU1 c w)) (-(cF' lieU1 c w)) := by
    intro z z1 z2 μ
    rw [zero_add]
    have w1 : 1 ≤ w := by omega
    have h : ∃ y : Z2, (|y.1| ≤ (w : ℤ) - 1 ∧ |y.2| ≤ (w : ℤ) - 1) ∧ pt N z = pt N y :=
      ⟨z, ⟨by omega, by omega⟩, rfl⟩
    refine ⟨by rw [eU], by rw [eθ], ?_⟩
    have fz := cF_small (N := N) lieU1 c hR hc hN z (by omega) (by omega)
    have r : cF' (N := N) lieU1 c w (pt N z) = cF lieU1 c w (pt N z) := ite_eq_left h
    show cF lieU1 (fun l => (c l)⁻¹) w (pt N z) = -(cF' lieU1 c w (pt N z))
    rw [r]
    show lieU1.Log (holS (aU (fun l => (c l)⁻¹) w) (pt N z))
      = -(lieU1.Log (holS (aU c w) (pt N z)))
    have e : holS (aU (N := N) (fun l => (c l)⁻¹) w) (pt N z) = (holS (aU c w) (pt N z))⁻¹ := by
      rw [eU]; simp only [holS, mul_inv]
    rw [e]
    exact u1_log_inv _ (ne_of _ fz.1)
  rw [cterm_eq, cterm_eq]
  rw [pterm_agree D lieU1 P (K := w - 1) (k := k) (by omega) ag,
    pterm_agree D lieU1 P (K := w - 1) (k := k) (by omega) ag']
  exact pterm_inv hK hf hfi hfc hA P hτ hκ0 hκ1 hq hq1 _ _ _ (fun l => (small l).2)
    (cF'_small lieU1 c hR hc hN hq) k 0

end
end UVLean.Eb
