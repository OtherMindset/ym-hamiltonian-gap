/- Section 7, job C (part 5): the null kernel, the local term `E`, and the exact identity on a torus.
   No `sorry`. -/
import LongTable.S7c4
import LongTable.ActionClass

open Finset

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (Lg : LieData G)

/-- sign of the plaquette component in the vector `φ = (φ₂₃, -φ₁₃, φ₁₂)` -/
def sg (I : Fin 3) : ℝ := if I = 1 then -1 else 1

theorem sg_rev (i : Fin 3) : sg (Fin.rev i) = sg i := by
  fin_cases i <;> simp [sg, Fin.rev]

theorem sg_sq (I : Fin 3) : sg I * sg I = 1 := by
  fin_cases I <;> simp [sg]

/-- the null kernel in vector indices -/
def Kn (τ σ : Fin 3 → ZP → ℝ) (i j : Fin 3) (d : ZP) : ℝ :=
  τ i (d - eZ j) - τ i d - σ j (d + eZ i) + σ j d

/-- the null kernel in plaquette indices (`I = 3 - i`, with the sign of the `13` component) -/
def nulK (τ σ : Fin 3 → ZP → ℝ) (I J : Fin 3) (d : ZP) : ℝ :=
  sg I * sg J * Kn τ σ (Fin.rev I) (Fin.rev J) d

/-- vector component `φ_i(z)` of the plaquette field of `L` -/
noncomputable def phiZ (L : ZC G) (z : ZP) (i : Fin 3) : Lg.𝔤 :=
  sg i • Fhol Lg (holZ L z (Fin.rev i))

/-- the pairing `⟨φ_i(z), Ad(T_st(z,d)) φ_j(z+d)⟩` -/
noncomputable def PZ (L : ZC G) (z : ZP) (i j : Fin 3) (d : ZP) : ℝ :=
  inner ℝ (phiZ Lg L z i) (Lg.Ad (TstZ L z d) (phiZ Lg L (z + d) j))

/-- the local term `E_q` (all the sums are finite since `τ, σ` have finite support) -/
noncomputable def EP (τ σ : Fin 3 → ZP → ℝ) (P : ZP → Fin 3 → Fin 3 → ZP → ℝ) (q : ZP) : ℝ :=
  (∑ i, ∑ j, ∑ᶠ d, τ i d * (P (q - d) i j (d + eZ j) - P (q - d) i j d))
    - ∑ j, ∑ i, ∑ᶠ d, σ j d * (P (q + eZ i) i j (d - eZ i) - P q i j d)

noncomputable def EZ (τ σ : Fin 3 → ZP → ℝ) (L : ZC G) (q : ZP) : ℝ :=
  EP τ σ (fun z i j d => PZ Lg L z i j d) q

/-- `dsp` as an additive homomorphism -/
def dspHom (n : Tor) : ZP →+ Site n where
  toFun := dsp n
  map_zero' := by funext i; simp [dsp]
  map_add' := dsp_add' n

/-- the pairing on the torus, in vector indices -/
noncomputable def Pt {n : Tor} (U : Conf n G) (z : Site n) (i j : Fin 3) (d : ZP) : ℝ :=
  inner ℝ (sg i • Fhol Lg (hol U z (Fin.rev i)))
    (Lg.Ad (Tst U z d) (sg j • Fhol Lg (hol U (z + dsp n d) (Fin.rev j))))

theorem Pt_pull {n : Tor} (U : Conf n G) (q : Site n) (p : ZP) (i j : Fin 3) (d : ZP) :
    Pt Lg U (q + dsp n p) i j d = PZ Lg (pull n q U) p i j d := by
  unfold Pt PZ phiZ
  rw [pull_hol, pull_Tst, add_assoc, ← dsp_add', pull_hol]

theorem Kn_term {n : Tor} (τ σ : Fin 3 → ZP → ℝ) (U : Conf n G) (z : Site n) (d : ZP) :
    ∑ I, ∑ J, nulK τ σ I J d * inner ℝ (Fch Lg U z I) (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J))
      = ∑ i, ∑ j, Kn τ σ i j d * Pt Lg U z i j d := by
  have e1 : ∀ (f : Fin 3 → ℝ), ∑ I, f I = ∑ i, f (Fin.rev i) := fun f =>
    (Fintype.sum_equiv Fin.revPerm _ _ (fun i => rfl)).symm
  rw [e1]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [e1]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold nulK Pt Fch
  rw [inner_smul_left, map_smul, inner_smul_right]
  simp only [Fin.rev_rev, sg_rev, conj_trivial]
  ring

/-- **The exact identity**: on every torus, the null kernel's contribution to the action is the sum of
the local terms `E_q`. -/
theorem torus_identity {n : Tor} [∀ i, NeZero (n i)] (τ σ : Fin 3 → ZP → ℝ)
    (hτ : ∀ i, (Function.support (τ i)).Finite) (hσ : ∀ i, (Function.support (σ i)).Finite)
    (U : Conf n G) :
    ∑ z : Site n, ∑ I, ∑ J, ∑ᶠ d, nulK τ σ I J d *
        inner ℝ (Fch Lg U z I) (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J))
      = ∑ q : Site n, EZ Lg τ σ (pull n q U) 0 := by
  have h1 : ∀ z : Site n, ∑ I, ∑ J, ∑ᶠ d, nulK τ σ I J d *
        inner ℝ (Fch Lg U z I) (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J))
      = ∑ i, ∑ j, ∑ᶠ d, Kn τ σ i j d * Pt Lg U z i j d := by
    intro z
    have e1 : ∀ (f : Fin 3 → ℝ), ∑ I, f I = ∑ i, f (Fin.rev i) := fun f =>
      (Fintype.sum_equiv Fin.revPerm _ _ (fun i => rfl)).symm
    rw [e1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [e1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine finsum_congr (fun d => ?_)
    unfold nulK Pt Fch
    rw [inner_smul_left, map_smul, inner_smul_right]
    simp only [Fin.rev_rev, sg_rev, conj_trivial]
    ring
  rw [Finset.sum_congr rfl (fun z _ => h1 z)]
  have h2 := shift_identity (dspHom n) τ σ hτ hσ (fun z i j d => Pt Lg U z i j d)
  refine Eq.trans h2 (Finset.sum_congr rfl (fun q _ => ?_))
  have p1 : ∀ d i j d', Pt Lg U (q - dspHom n d) i j d' = PZ Lg (pull n q U) (0 - d) i j d' := by
    intro d i j d'
    rw [← Pt_pull]
    congr 1
    show q - dsp n d = q + dsp n (0 - d)
    rw [dsp_sub', dsp_zero]; abel
  have p2 : ∀ k i j d', Pt Lg U (q + dspHom n (eZ k)) i j d' = PZ Lg (pull n q U) (0 + eZ k) i j d' := by
    intro k i j d'
    rw [← Pt_pull]
    congr 1
    show q + dsp n (eZ k) = q + dsp n (0 + eZ k)
    rw [zero_add]
  have p3 : ∀ i j d', Pt Lg U q i j d' = PZ Lg (pull n q U) 0 i j d' := by
    intro i j d'
    rw [← Pt_pull]
    congr 1
    show q = q + dsp n 0
    rw [dsp_zero, add_zero]
  unfold EZ EP
  simp only [p1, p2, p3]

end Cube7
end Lat3
end UVLean
