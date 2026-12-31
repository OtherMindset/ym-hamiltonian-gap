/- Reply 30, property (2) of `Ψ`: gauge invariance `Ψ(gt h L) = Ψ(L)`. No `sorry`. -/
import LongTable.S12n2

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)

theorem Small_conj {n' : Tor} [∀ i, NeZero (n' i)] (s0 : ℝ) (U : Conf n' G) (c : G) :
    Small Lg s0 (gact (fun _ => c) U) ↔ Small Lg s0 U := by
  have e : ∀ l, gact (fun _ => c) U l = c * U l * c⁻¹ := fun l => rfl
  unfold Small
  simp only [e, Lg.dist1_conj]

variable (N : ℕ) [NeZero N] (ϱ R r k0 : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
  (ω : (CubeLink R → G) → ℝ) (g s0 : ℝ) (hf : SmallFam Lg R m g N r (tor0 N ϱ) s0)

theorem PsiSmall_gauge (hjf : ∀ h X, jf (Lg.Ad h X) = jf X)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (U : Conf (tor0 N ϱ) G) (hU : Small Lg s0 U) (c : G)
    (hU' : Small Lg s0 (gact (fun _ => c) U)) :
    PsiSmall Lg N ϱ R r k0 m jf ω g s0 hf (gact (fun _ => c) U) hU' =
      PsiSmall Lg N ϱ R r k0 m jf ω g s0 hf U hU := by
  unfold PsiSmall
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl (fun σ _ => ?_))
  have P := hf U hU
  have P' := hf _ hU'
  obtain ⟨Cz, hCz, hP, hCo⟩ := P.cz
  obtain ⟨Cz', hCz', hP', hCo'⟩ := P'.cz
  rw [xfl_gauge Lg R m g N r U (fun _ => c) P]
  exact Acell_gauge Lg R m U N (labσ N σ) r (P.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) (tor0_dvd N ϱ)
    (labσ_inj N σ) jf hjf ω hω g (xfl Lg R m g U N r) (fun _ => c) (P'.coer _ (labσ_inj N σ)) hCz hCz' hP hP'
    hCo hCo' σ k0 (cen N ϱ)

theorem Psi_gauge (hjf : ∀ h X, jf (Lg.Ad h X) = jf X)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (hs0 : 0 ≤ s0) (h : ℕ → ℕ → ℕ → G) (L : LF G) :
    Psi Lg N ϱ R r k0 m jf ω g s0 hf hs0 (Cube7.gt h L) = Psi Lg N ϱ R r k0 m jf ω g s0 hf hs0 L := by
  unfold Psi
  rw [Cube7.Vhat_gt]
  by_cases hsm : Small Lg s0 (Vhat L (boxW N ϱ) (0 : Site (tor0 N ϱ)))
  · have hsm' : Small Lg s0 (gact (fun _ => h 0 0 0) (Vhat L (boxW N ϱ) (0 : Site (tor0 N ϱ)))) :=
      (Small_conj Lg s0 _ _).2 hsm
    rw [dif_pos hsm', dif_pos hsm]
    exact PsiSmall_gauge Lg N ϱ R r k0 m jf ω g s0 hf hjf hω _ hsm _ hsm'
  · have hsm' : ¬ Small Lg s0 (gact (fun _ => h 0 0 0) (Vhat L (boxW N ϱ) (0 : Site (tor0 N ϱ)))) :=
      fun H => hsm ((Small_conj Lg s0 _ _).1 H)
    rw [dif_neg hsm', dif_neg hsm]

end Blk
end Lat3
end UVLean
