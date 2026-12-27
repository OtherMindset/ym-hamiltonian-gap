/- Section 7, job C (part 18): reading a torus configuration on a cube, and the shift of `E`.
   No `sorry`. -/
import LongTable.S7c17

open Finset MeasureTheory

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- the cube of side `W` read at the site `x` of the torus (as in `omegaAt`) -/
def cubeRead {n : Tor} (W : ℕ) (U : Conf n G) (x : Site n) : CubeLink W → G :=
  fun l => U (x + (fun i => ((l.1.1 i : ℕ) : ZMod (n i))), l.1.2)

theorem omegaAt_eq {n : Tor} {R : ℕ} (ω : (CubeLink R → G) → ℝ) (U : Conf n G) (x : Site n) :
    omegaAt ω U x = ω (cubeRead R U x) := rfl

theorem subC_cubeRead {n : Tor} {R W : ℕ} (hRW : R ≤ W) (U : Conf n G) (x : Site n) :
    subC hRW (cubeRead W U x) = cubeRead R U x := rfl

/-- a cube displacement in the torus -/
def castW (n : Tor) (w : Fin 3 → ℕ) : Site n := fun i => ((w i : ℕ) : ZMod (n i))

theorem castW_add_single (n : Tor) (w : Fin 3 → ℕ) (μ : Fin 3) :
    castW n (w + Pi.single μ (1 : ℕ) : Fin 3 → ℕ) = castW n w + ee n μ := by
  funext i
  unfold castW ee
  by_cases hi : i = μ
  · subst hi; simp
  · simp [hi, Pi.single_apply]

theorem extC_cubeRead {n : Tor} {W : ℕ} (U : Conf n G) (x : Site n) (p : (Fin 3 → ℕ) × Fin 3)
    (hp : (∀ i, p.1 i ≤ W) ∧ p.1 p.2 < W) :
    extC (cubeRead W U x) p = U (x + castW n p.1, p.2) := by
  unfold extC
  rw [dif_pos hp]
  rfl

theorem holC_cubeRead {n : Tor} {W : ℕ} (U : Conf n G) (x : Site n) (w : Fin 3 → ℕ) (I : Fin 3)
    (h : plaqInCube W w I) : holC (cubeRead W U x) w I = hol U (x + castW n w) I := by
  obtain ⟨a1, a2, a3, a4⟩ := plaq_links W w I h
  unfold holC hol
  rw [extC_cubeRead U x _ a1, extC_cubeRead U x _ a2, extC_cubeRead U x _ a3, extC_cubeRead U x _ a4]
  simp only [shift, castW_add_single, add_assoc]

theorem GoodC_cubeRead {n : Tor} {W : ℕ} (Lg : LieData G) (p g : ℝ) (U : Conf n G)
    (hU : U ∈ Dgood Lg n p g) (x : Site n) : GoodC Lg W p g (cubeRead W U x) := by
  intro w I h
  rw [holC_cubeRead U x w I h]
  exact hU _ I

theorem extZ_cubeRead {n : Tor} {W : ℕ} (U : Conf n G) (x : Site n) (p : ZP) (μ : Fin 3)
    (hin : InCube (W : ℤ) p μ) : extZ (cubeRead W U x) p μ = pull n x U p μ := by
  have hp : ∀ i, 0 ≤ p i := fun i => (hin.1 i).1
  have e1 : ∀ i, p i = (((fun i => (p i).toNat) i : ℕ) : ℤ) := fun i => by
    have := hp i; simp; omega
  have hc : (∀ i, (fun i => (p i).toNat) i ≤ W) ∧ (fun i => (p i).toNat) μ < W := by
    refine ⟨fun i => ?_, ?_⟩
    · have := hin.1 i; simp; omega
    · have := hin.2; have := hp μ; simp; omega
  rw [extZ_of_nat _ _ p e1, extC_cubeRead U x _ hc]
  have hd : castW n (fun i => (p i).toNat) = dsp n p := by
    funext i
    unfold castW dsp
    have := hp i
    have h3 : (((p i).toNat : ℤ) : ZMod (n i)) = (p i : ZMod (n i)) := by rw [Int.toNat_of_nonneg this]
    rw [Int.cast_natCast] at h3
    exact h3
  unfold pull
  rw [hd]

theorem Ec_cubeRead {n : Tor} (Lg : LieData G) (R W : ℕ) (τ σ : Fin 3 → ZP → ℝ)
    (hτ : ∀ i d, τ i d ≠ 0 → d ∈ Bx R) (hσ : ∀ j d, σ j d ≠ 0 → d ∈ Bx R) (q : ZP)
    (hq : Marg R (W : ℤ) q) (U : Conf n G) (x : Site n) :
    Ec Lg τ σ W q (cubeRead W U x) = EZ Lg τ σ (pull n x U) q := by
  unfold Ec
  exact EZ_congr Lg R (W : ℤ) τ σ hτ hσ _ _ (fun p μ hin => extZ_cubeRead U x p μ hin) q hq

theorem PZ_shift {n : Tor} (Lg : LieData G) (U : Conf n G) (x : Site n) (q a : ZP) (i j : Fin 3) (d : ZP) :
    PZ Lg (pull n x U) (q + a) i j d = PZ Lg (pull n (x + dsp n q) U) a i j d := by
  rw [← Pt_pull, ← Pt_pull, dsp_add', add_assoc]

theorem EZ_pull_shift {n : Tor} (Lg : LieData G) (τ σ : Fin 3 → ZP → ℝ) (U : Conf n G) (x : Site n) (q : ZP) :
    EZ Lg τ σ (pull n x U) q = EZ Lg τ σ (pull n (x + dsp n q) U) 0 := by
  have p1 : ∀ d i j d', PZ Lg (pull n x U) (q - d) i j d' = PZ Lg (pull n (x + dsp n q) U) (0 - d) i j d' := by
    intro d i j d'
    rw [show q - d = q + (0 - d) by abel]
    exact PZ_shift Lg U x q _ i j d'
  have p2 : ∀ k i j d', PZ Lg (pull n x U) (q + eZ k) i j d' = PZ Lg (pull n (x + dsp n q) U) (0 + eZ k) i j d' := by
    intro k i j d'
    rw [← PZ_shift Lg U x q (0 + eZ k) i j d', zero_add]
  have p3 : ∀ i j d', PZ Lg (pull n x U) q i j d' = PZ Lg (pull n (x + dsp n q) U) 0 i j d' := by
    intro i j d'
    rw [← PZ_shift Lg U x q 0 i j d', add_zero]
  unfold EZ EP
  simp only [p1, p2, p3]

end Cube7
end Lat3
end UVLean
