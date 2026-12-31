/- Job Eb9, part 8: the cube functional `ω`: definition, gauge invariance, conjugation on U(1),
and the value on a cube read from the torus.  No `sorry`. -/
import LongTable.Eb9g

open Finset Filter Topology UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3 MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt UVLean.Stmt2 UVLean.Cluster UVLean.Signed UVLean.Chain

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G) {N : ℕ} [NeZero N] (w : ℕ)

/-- the cube point over the window offset `z` at time `t` -/
def cpos (z : Z2) (t : ℕ) : Fin 3 → ℕ := ![(z.1 + w).toNat, (z.2 + w).toNat, t]

/-- the direction of a spatial link: `0 ↦ e_μ` -/
def pμ (μ : Fin 2) : Z2 := if μ = 0 then (1, 0) else (0, 1)

variable {w} {R : ℕ} (c : CubeLink R → G)

/-- the spatial link of the cube over the offset `z` at time `t` -/
noncomputable def cS (w : ℕ) (t : ℕ) (z : Z2) (μ : Fin 2) : G := extC c (cpos w z t, μ.castSucc)

/-- the temporal link -/
noncomputable def cT (w : ℕ) (z : Z2) : G := extC c (cpos w z 0, 2)

/-- the next slice, transported back -/
noncomputable def cV (w : ℕ) (z : Z2) (μ : Fin 2) : G :=
  cT c w z * cS c w 1 z μ * (cT c w (z + pμ μ))⁻¹

open Classical in
/-- a field on the small torus: `f` on the window of radius `w` around `0`, `1` outside -/
noncomputable def wfield (w : ℕ) (f : Z2 → Fin 2 → G) : Link N → G := fun l =>
  if h : ∃ z ∈ Win w, l.1 = pt N z then f h.choose l.2 else 1

theorem wfield_at {w : ℕ} (hN : 2 * w < N) (f : Z2 → Fin 2 → G) (z : Z2) (hz : z ∈ Win w)
    (μ : Fin 2) : wfield (N := N) w f (pt N z, μ) = f z μ := by
  have h : ∃ z' ∈ Win w, (pt N z, μ).1 = pt N z' := ⟨z, hz, rfl⟩
  unfold wfield
  rw [dif_pos h]
  have s := h.choose_spec
  have a := mem_Win.1 s.1
  have b := mem_Win.1 hz
  have := pt_inj (K := w) hN z h.choose b.1 b.2 a.1 a.2 s.2
  rw [← this]

theorem wfield_cases (w : ℕ) (f : Z2 → Fin 2 → G) (l : Link N) :
    (∃ z ∈ Win w, l.1 = pt N z ∧ wfield w f l = f z l.2) ∨
      ((¬ ∃ z ∈ Win w, l.1 = pt N z) ∧ wfield w f l = 1) := by
  by_cases h : ∃ z ∈ Win w, l.1 = pt N z
  · refine Or.inl ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
    unfold wfield; rw [dif_pos h]
  · refine Or.inr ⟨h, ?_⟩
    unfold wfield; rw [dif_neg h]

/-- the two time slices on the small torus -/
noncomputable def aU (w : ℕ) : Link N → G := wfield w (cS c w 0)

noncomputable def aV (w : ℕ) : Link N → G := wfield w (cV c w)

/-- the small step read from the cube -/
noncomputable def cStep (P : Par) (w : ℕ) : Step G N := ⟨aU c w, aV c w, P.c, P.τ, P.j, P.m⟩

/-- the raw cube term: the local term of the small step at the origin -/
noncomputable def cterm (P : Par) (w k : ℕ) (N : ℕ) [NeZero N] : ℝ :=
  slabT D Lg (cStep (N := N) c P w) k 0

/-- all plaquettes of the cube are small -/
def cGood (q g : ℝ) : Prop :=
  ∀ v I, plaqInCube R v I → Lg.dist1 (holC c v I) < 1 / 4 ∧ ‖Fhol Lg (holC c v I)‖ ≤ q * g

open Classical in
/-- **the cube functional** -/
noncomputable def cOm (P : Par) (w k : ℕ) (N : ℕ) [NeZero N] (q g : ℝ) : ℝ :=
  if cGood Lg c q g then cterm D Lg c P w k N else cterm D Lg (fun _ => 1 : CubeLink R → G) P w k N

/-! ## the plaquettes of the window -/

theorem extC_of (v : Fin 3 → ℕ) (μ : Fin 3) (h1 : ∀ i, v i ≤ R) (h2 : v μ < R) :
    extC c (v, μ) = c ⟨(v, μ), h1, h2⟩ := by
  unfold extC; rw [dif_pos ⟨h1, h2⟩]

theorem cpos_single (z : Z2) (t : ℕ) (μ : Fin 2) (h1 : -(w : ℤ) ≤ z.1) (h2 : -(w : ℤ) ≤ z.2) :
    cpos w z t + Pi.single μ.castSucc 1 = cpos w (z + pμ μ) t := by
  funext i
  fin_cases μ <;> fin_cases i <;> simp [cpos, pμ] <;> omega

theorem cpos_time (z : Z2) : cpos w z 0 + Pi.single 2 1 = cpos w z 1 := by
  funext i
  fin_cases i <;> simp [cpos]

theorem cpos_le (z : Z2) (t : ℕ) (hR : R = 2 * w + 1) (h1 : z.1 ≤ w + 1) (h2 : z.2 ≤ w + 1)
    (ht : t ≤ 1) : ∀ i, cpos w z t i ≤ R := by
  intro i
  fin_cases i <;> simp [cpos] <;> omega

/-- the spatial plaquette of the cube at offset `z` -/
theorem hol_cube_s (hR : R = 2 * w + 1) (t : ℕ) (ht : t ≤ 1) (z : Z2)
    (h1 : -(w : ℤ) ≤ z.1) (h2 : -(w : ℤ) ≤ z.2) (h3 : z.1 < w) (h4 : z.2 < w) :
    plaqInCube R (cpos w z t) 0 ∧ holC c (cpos w z t) 0
      = cS c w t z 0 * cS c w t (z + pμ 0) 1 * (cS c w t (z + pμ 1) 0)⁻¹ * (cS c w t z 1)⁻¹ := by
  refine ⟨⟨cpos_le z t hR (by omega) (by omega) ht, ?_, ?_⟩, ?_⟩
  · show (z.1 + w).toNat < R
    omega
  · show (z.2 + w).toNat < R
    omega
  · have a := cpos_single (w := w) z t 0 h1 h2
    have b := cpos_single (w := w) z t 1 h1 h2
    have e0 : (planeDirs 0).1 = (0 : Fin 2).castSucc := rfl
    have e1 : (planeDirs 0).2 = (1 : Fin 2).castSucc := rfl
    unfold holC cS
    rw [e0, e1, a, b]

/-- the temporal plaquette in direction `μ` -/
theorem hol_cube_t (hR : R = 2 * w + 1) (z : Z2) (μ : Fin 2)
    (h1 : -(w : ℤ) ≤ z.1) (h2 : -(w : ℤ) ≤ z.2) (h3 : z.1 ≤ w) (h4 : z.2 ≤ w) :
    plaqInCube R (cpos w z 0) μ.succ ∧
      holC c (cpos w z 0) μ.succ = cS c w 0 z μ * (cV c w z μ)⁻¹ := by
  refine ⟨⟨cpos_le z 0 hR (by omega) (by omega) (by omega), ?_, ?_⟩, ?_⟩
  · fin_cases μ
    · show (z.1 + w).toNat < R
      omega
    · show (z.2 + w).toNat < R
      omega
  · fin_cases μ
    · show (0 : ℕ) < R
      omega
    · show (0 : ℕ) < R
      omega
  · have a := cpos_single (w := w) z 0 μ h1 h2
    have e0 : (planeDirs μ.succ).1 = μ.castSucc := by fin_cases μ <;> rfl
    have e1 : (planeDirs μ.succ).2 = 2 := by fin_cases μ <;> rfl
    unfold holC cV cT cS
    rw [e0, e1, a, cpos_time]
    group

end
end UVLean.Eb
