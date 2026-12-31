/- Session C, job C3: the result for U(1) and SU(2), and non-vacuity on an explicit torus. No `sorry`. -/
import LongTable.Rp10
import LongTable.Rp4

open MeasureTheory

namespace UVLean.Rp
open UVLean.Chain

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L Nt : ℕ} [NeZero L] [NeZero Nt] (m : Fin 3 → ℕ) [∀ i, NeZero (m i)]
  (hm : ∀ i, 2 * m i = n3 L Nt i)

/-- `P(some plaquette is bad) ≤ # · P(every cube is bad)^{1/#}`. -/
theorem bad_bound (Lg : Lat3.LieData G) (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D)
    (hC : PlaqConj D) (hfi : ∀ g, D.f g⁻¹ = D.f g) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ) (j : ℕ) (q g : ℝ) :
    (P0 (L := L) (Nt := Nt) D hK hP lam hτ j).real (Lat3.Dgood Lg (n3 L Nt) q g)ᶜ
      ≤ (Fintype.card (Cell m) : ℝ) *
        (P0 (L := L) (Nt := Nt) D hK hP lam hτ j).real (⋂ c, Ev m hm (goodSet Lg (q * g)) c)
          ^ (1 / (Fintype.card (Cell m) : ℝ)) := by
  haveI := P0_prob (L := L) (Nt := Nt) (G := G) D hK hP hC lam hτ j
  rw [compl_Dgood, bad_eq_iUnion m hm]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun c _ => chessboard_bound m hm D hK hP hC hfi lam hτ j
    (goodSet Lg (q * g)) (goodSet_meas Lg _) (goodSet_conj Lg _) (goodSet_inv Lg _) c).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ]

theorem bad_bound_U1 (lam : ℝ) {τ : ℝ} (hτ : 0 < τ) (j : ℕ) (q g : ℝ) :
    (P0 (L := L) (Nt := Nt) U1 kernelFacts_U1 U1_plaq lam hτ j).real (Lat3.Dgood lieU1 (n3 L Nt) q g)ᶜ
      ≤ (Fintype.card (Cell m) : ℝ) *
        (P0 (L := L) (Nt := Nt) U1 kernelFacts_U1 U1_plaq lam hτ j).real
          (⋂ c, Ev m hm (goodSet lieU1 (q * g)) c) ^ (1 / (Fintype.card (Cell m) : ℝ)) :=
  bad_bound m hm lieU1 U1 _ _ U1_plaqConj U1_f_inv lam hτ j q g

theorem bad_bound_SU2 (lam : ℝ) {τ : ℝ} (hτ : 0 < τ) (j : ℕ) (q g : ℝ) :
    (P0 (L := L) (Nt := Nt) SU2 kernelFacts_SU2 SU2_plaq lam hτ j).real
        (Lat3.Dgood lieSU2 (n3 L Nt) q g)ᶜ
      ≤ (Fintype.card (Cell m) : ℝ) *
        (P0 (L := L) (Nt := Nt) SU2 kernelFacts_SU2 SU2_plaq lam hτ j).real
          (⋂ c, Ev m hm (goodSet lieSU2 (q * g)) c) ^ (1 / (Fintype.card (Cell m) : ℝ)) :=
  bad_bound m hm lieSU2 SU2 _ _ SU2_plaqConj SU2_f_inv lam hτ j q g

/-- The hypotheses `hm` can hold: the torus `2 × 2 × 2`. -/
example : ∀ i, 2 * (fun _ : Fin 3 => 1) i = n3 2 2 i := by
  intro i; fin_cases i <;> rfl

end UVLean.Rp
