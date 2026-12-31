/- Reply 33: outer-chart matching of `Ucfg N 1 (V_c^k)` and `Ucfg N 1 V̂_c` on the fine chart `[0, N(2ϱ+1)]³`.
No `sorry`. -/
import LongTable.S12p1
import LongTable.S12p2
import LongTable.S12p3
import LongTable.S12m7
import LongTable.S12n3
import LongTable.S12p4
import LongTable.S12m5
import LongTable.S12m6
import LongTable.S10a6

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
variable (N : ℕ) [NeZero N] (ϱ R r k0 : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
  (ω : (CubeLink R → G) → ℝ) (g s0 : ℝ) (hf : SmallFamK Lg R m g N r (tor0 N ϱ) s0)

theorem Ucfg_const (c : G) (V : Conf (cn (tor0 N ϱ) N) G) :
    Ucfg N (1 : Link (tor0 N ϱ) → G) (gact (fun _ => c) V) = gact (fun _ => c) (Ucfg N (1 : Link (tor0 N ϱ) → G) V) :=
  Ext.Ucfg_one_gauge N (Nat.pos_of_ne_zero (NeZero.ne N)) (fun i => by show tor0 N ϱ i = N * (tor0 N ϱ i / N); rw [tor0_div]; rfl)
    (fun i => Nat.pos_of_ne_zero (NeZero.ne _)) (fun _ => c) V

theorem Acell_pair (hjf : ∀ h X, jf (Lg.Ad h X) = jf X)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (U U' : Conf (tor0 N ϱ) G) (c : G)
    (hu : U' = gact (fun _ => c) U) (P : Pkg Lg R m g N r U) (P' : Pkg Lg R m g N r U') (σ) :
    Acell Lg N R m U' (labσ N σ) r (P'.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) (tor0_dvd N ϱ)
        (labσ_inj N σ) jf ω g (xfl Lg R m g U' N r) σ k0 (cen N ϱ) =
      Acell Lg N R m U (labσ N σ) r (P.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) (tor0_dvd N ϱ)
        (labσ_inj N σ) jf ω g (xfl Lg R m g U N r) σ k0 (cen N ϱ) := by
  subst hu
  obtain ⟨Cz, hCz, hP, hCo⟩ := P.cz
  obtain ⟨Cz', hCz', hP', hCo'⟩ := P'.cz
  rw [xfl_gauge Lg R m g N r U (fun _ => c) P]
  exact Acell_gauge Lg R m U N (labσ N σ) r (P.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) (tor0_dvd N ϱ)
    (labσ_inj N σ) jf hjf ω hω g (xfl Lg R m g U N r) (fun _ => c) (P'.coer _ (labσ_inj N σ)) hCz hCz' hP hP'
    hCo hCo' σ k0 (cen N ϱ)

theorem PsiSmallK_gauge (hjf : ∀ h X, jf (Lg.Ad h X) = jf X)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (V : Conf (cn (tor0 N ϱ) N) G) (hV : Small Lg s0 V) (c : G)
    (hV' : Small Lg s0 (gact (fun _ => c) V)) :
    PsiSmallK Lg N ϱ R r k0 m jf ω g s0 hf (gact (fun _ => c) V) hV' =
      PsiSmallK Lg N ϱ R r k0 m jf ω g s0 hf V hV := by
  unfold PsiSmallK
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl (fun σ _ => ?_))
  exact Acell_pair Lg N ϱ R r k0 m jf ω g hjf hω _ _ c (Ucfg_const N ϱ c V) (hf V hV) (hf _ hV') σ

theorem PsiK_gauge (hjf : ∀ h X, jf (Lg.Ad h X) = jf X)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (hs0 : 0 ≤ s0) (h : ℕ → ℕ → ℕ → G) (L : LF G) :
    PsiK Lg N ϱ R r k0 m jf ω g s0 hf hs0 (Cube7.gt h L) = PsiK Lg N ϱ R r k0 m jf ω g s0 hf hs0 L := by
  unfold PsiK
  rw [Cube7.Vhat_gt]
  by_cases hsm : Small Lg s0 (Vhat L (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N)))
  · have hsm' : Small Lg s0 (gact (fun _ => h 0 0 0) (Vhat L (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N)))) :=
      (Small_conj Lg s0 _ _).2 hsm
    rw [dif_pos hsm', dif_pos hsm]
    exact PsiSmallK_gauge Lg N ϱ R r k0 m jf ω g s0 hf hjf hω _ hsm _ hsm'
  · have hsm' : ¬ Small Lg s0 (gact (fun _ => h 0 0 0) (Vhat L (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N)))) :=
      fun H => hsm ((Small_conj Lg s0 _ _).1 H)
    rw [dif_neg hsm', dif_neg hsm]

end Blk
end Lat3
end UVLean
