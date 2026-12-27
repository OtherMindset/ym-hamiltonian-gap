/- Section 7, job D (part 8): D2, the frames of the comb gauge on the cubes `Q_x`.  No `sorry`. -/
import LongTable.S7d7
import LongTable.S7c7
import LongTable.S7c6
import LongTable.S7c9

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cov

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]

open Classical in
/-- the position of `y` in the cube `Q_x` (any value if `y ∉ Q_x`) -/
noncomputable def pos (n : Tor) (W : ℕ) (x y : Site n) : ZP :=
  if h : ∃ p ∈ Bw W, y = x + dsp n p then h.choose else 0

theorem pos_spec (n : Tor) (W : ℕ) (x y : Site n) (h : inQ n W x y) :
    pos n W x y ∈ Bw W ∧ y = x + dsp n (pos n W x y) := by
  classical
  have h' : ∃ p ∈ Bw W, y = x + dsp n p := h
  unfold pos
  rw [dif_pos h']
  exact ⟨h'.choose_spec.1, h'.choose_spec.2⟩

theorem pos_add (n : Tor) [∀ i, NeZero (n i)] (W R : ℕ) (hn : ∀ i, W + R + 1 ≤ n i) (x z : Site n)
    (d : ZP) (hd : d ∈ Bx R) (h0 : inQ n W x z) (h1 : inQ n W x (z + dsp n d)) :
    pos n W x (z + dsp n d) = pos n W x z + d := by
  obtain ⟨hp, hz⟩ := pos_spec n W x z h0
  obtain ⟨hp', hz'⟩ := pos_spec n W x _ h1
  set p := pos n W x z
  set p' := pos n W x (z + dsp n d)
  have e : dsp n (p + d) = dsp n p' := by
    rw [dsp_add']
    have : x + (dsp n p + dsp n d) = x + dsp n p' := by
      rw [← add_assoc, ← hz]; exact hz'
    exact add_left_cancel this
  have hpk := (mem_Bw W p).1 hp
  have hpk' := (mem_Bw W p').1 hp'
  have hdk := (mem_Bx R d).1 hd
  refine (dsp_inj_of_lt n _ _ e (fun k => ?_)).symm
  have := hpk k; have := hpk' k; have := hdk k; have := hn k
  simp only [Pi.add_apply]
  rw [abs_lt]; constructor <;> omega

theorem n1_le_of_bx (R : ℕ) (d : ZP) (hd : d ∈ Bx R) : n1 d ≤ 3 * R := by
  have := (mem_Bx R d).1 hd
  unfold n1
  have h0 := this 0; have h1 := this 1; have h2 := this 2
  omega

theorem Ad_symm_apply (Lg : LieData G) (g : G) (v : Lg.𝔤) : (Lg.Ad g).symm v = Lg.Ad g⁻¹ v := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  rw [← Ad_mul_apply, mul_inv_cancel, Ad_one_apply]

/-- D2: the comb-gauge frames on the cubes `Q_x` bring `Ad (Tst)` close to the identity. -/
theorem frames (Lg : LieData G) (E : LieEst Lg) (n : Tor) [∀ i, NeZero (n i)] (R W : ℕ)
    (hW1 : 1 ≤ W) (hn : ∀ i, W + R + 1 ≤ n i) (s ε : ℝ) (hs0 : 0 ≤ s)
    (hε : 6 * R * W * E.C * s ≤ ε) (U : Conf n G)
    (hpl : ∀ z I, Lg.dist1 (hol U z I) ≤ s) :
    ∃ h : Site n → Site n → Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤, ∀ x z d, d ∈ Bx R → inQ n W x z →
      inQ n W x (z + dsp n d) → ∀ v,
        ‖h x z (Lg.Ad (Tst U z d) ((h x (z + dsp n d)).symm v)) - v‖ ≤ ε * ‖v‖ := by
  classical
  refine ⟨fun x y => Lg.Ad (Hc (pull n x U) (pos n W x y)), ?_⟩
  intro x z d hd h0 h1 v
  obtain ⟨hp, hz⟩ := pos_spec n W x z h0
  have hpd := pos_add n W R hn x z d hd h0 h1
  set L := pull n x U with hL
  set p := pos n W x z with hpdef
  have hTst : Tst U z d = TstZ L p d := by
    rw [← pull_Tst]; rw [← hz]
  -- the comb gauge on the cube
  have hW' : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
  have hpl' : ∀ z I, PlaqIn ((W - 1 : ℕ) : ℤ) z I → Lg.dist1 (holZ L z I) ≤ s := by
    intro z' I _
    rw [← pull_hol]; exact hpl _ I
  have hcomb := comb_gauge Lg E (W - 1) s hs0 L hpl'
  have hpk := (mem_Bw W p).1 hp
  have hp1 : (p + d) ∈ Bw W := by
    have := (pos_spec n W x _ h1).1
    rwa [hpd] at this
  have hpk1 := (mem_Bw W (p + d)).1 hp1
  have hdist : Lg.dist1 (TstZ (gactZ (Hc L) L) p d) ≤ (n1 d : ℝ) * (2 * ((W - 1 : ℕ) : ℝ) * s) := by
    refine TstZ_dist Lg E ((W - 1 : ℕ) : ℤ) _ _ hcomb p d (fun i => ?_) (fun i => ?_)
    · have := hpk i; rw [hW']; omega
    · have := hpk1 i; simp only [Pi.add_apply] at this; rw [hW']; simpa using ⟨this.1, by omega⟩
  have hn1 : (n1 d : ℝ) ≤ 3 * R := by exact_mod_cast n1_le_of_bx R d hd
  have hWc : ((W - 1 : ℕ) : ℝ) ≤ W := by exact_mod_cast Nat.sub_le W 1
  have hbd : Lg.dist1 (TstZ (gactZ (Hc L) L) p d) ≤ 6 * R * W * s := by
    refine hdist.trans ?_
    have h2 : (0 : ℝ) ≤ ((W - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hs := hs0
    calc (n1 d : ℝ) * (2 * ((W - 1 : ℕ) : ℝ) * s) ≤ (3 * R) * (2 * (W : ℝ) * s) := by
          apply mul_le_mul hn1 _ (by positivity) (by positivity)
          nlinarith
      _ = _ := by ring
  have key : Lg.Ad (Hc L p) (Lg.Ad (Tst U z d) ((Lg.Ad (Hc L (pos n W x (z + dsp n d)))).symm v)) =
      Lg.Ad (TstZ (gactZ (Hc L) L) p d) v := by
    rw [hpd, Ad_symm_apply, hTst, TstZ_gact, ← Ad_mul_apply, ← Ad_mul_apply]
  show ‖Lg.Ad (Hc L p) (Lg.Ad (Tst U z d) ((Lg.Ad (Hc L (pos n W x (z + dsp n d)))).symm v)) - v‖ ≤ _
  rw [key]
  calc ‖Lg.Ad (TstZ (gactZ (Hc L) L) p d) v - v‖ ≤ E.C * Lg.dist1 (TstZ (gactZ (Hc L) L) p d) * ‖v‖ :=
        E.ad_sub _ _
    _ ≤ ε * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hC : 0 ≤ E.C := by linarith [E.C_ge]
        calc E.C * Lg.dist1 (TstZ (gactZ (Hc L) L) p d) ≤ E.C * (6 * R * W * s) :=
              mul_le_mul_of_nonneg_left hbd hC
          _ = 6 * R * W * E.C * s := by ring
          _ ≤ ε := hε

end Cov
end Lat3
end UVLean
