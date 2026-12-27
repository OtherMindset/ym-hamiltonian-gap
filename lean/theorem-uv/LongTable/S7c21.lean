/- Section 7, job C (part 21): the equality of the actions and the statement of `Lemma C`.
   No `sorry`. -/
import LongTable.S7c20

open Finset MeasureTheory

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

theorem nulK_support (R : ℕ) (τ σ : Fin 3 → ZP → ℝ)
    (hτ : ∀ i d, τ i d ≠ 0 → d ∈ Bx R) (hσ : ∀ j d, σ j d ≠ 0 → d ∈ Bx R) (I J : Fin 3) (d : ZP)
    (h : nulK τ σ I J d ≠ 0) : d ∈ Bx (R + 1) := by
  by_contra hd
  apply h
  have z1 : τ (Fin.rev I) (d - eZ (Fin.rev J)) = 0 := by
    by_contra h'
    have := (mem_Bx R _).1 (hτ _ _ h')
    apply hd; rw [mem_Bx]; intro k; have := this k
    simp only [Pi.sub_apply, eZ_apply] at this; push_cast; split_ifs at this <;> omega
  have z2 : τ (Fin.rev I) d = 0 := by
    by_contra h'
    have := (mem_Bx R _).1 (hτ _ _ h')
    apply hd; rw [mem_Bx]; intro k; have := this k; push_cast; omega
  have z3 : σ (Fin.rev J) (d + eZ (Fin.rev I)) = 0 := by
    by_contra h'
    have := (mem_Bx R _).1 (hσ _ _ h')
    apply hd; rw [mem_Bx]; intro k; have := this k
    simp only [Pi.add_apply, eZ_apply] at this; push_cast; split_ifs at this <;> omega
  have z4 : σ (Fin.rev J) d = 0 := by
    by_contra h'
    have := (mem_Bx R _).1 (hσ _ _ h')
    apply hd; rw [mem_Bx]; intro k; have := this k; push_cast; omega
  unfold nulK Kn
  rw [z1, z2, z3, z4]; ring

theorem Phi_eq {n : Tor} [∀ i, NeZero (n i)] (Lg : LieData G) (E : LieEst Lg) (E2 : LieEst2 Lg)
    (κ : ℝ) (R : ℕ) (η p g ν : ℝ) (hp0 : 0 ≤ p) (hg0 : 0 < g)
    (x : ClassData Lg κ R η p g)
    (τ σ : Fin 3 → ZP → ℝ) (hτ : ∀ i d, τ i d ≠ 0 → d ∈ Bx R) (hσ : ∀ j d, σ j d ≠ 0 → d ∈ Bx R)
    (U : Conf n G) (hU : U ∈ Dgood Lg n p g) :
    Phi Lg g (fun I J d => x.m I J d - nulK τ σ I J d)
        (omega1 Lg (show R ≤ 2 * R + 8 by omega) p g x.ω τ σ (fun _ => ((R : ℤ) + 3))) U =
      Phi Lg g x.m x.ω U := by
  have hRW : R ≤ 2 * R + 8 := by omega
  have hq : Marg R ((2 * R + 8 : ℕ) : ℤ) (fun _ => ((R : ℤ) + 3)) := by
    intro i; push_cast; constructor <;> omega
  have hfm : ∀ I J, (Function.support fun d => x.m I J d).Finite := by
    intro I J
    have := x.m_ok.finite.preimage (f := fun d : ZP => (I, J, d)) (by intro a _ b _ h; simpa using h)
    exact this
  have hfn : ∀ I J, (Function.support fun d => nulK τ σ I J d).Finite := by
    intro I J
    refine (Bx (R + 1)).finite_toSet.subset ?_
    intro d hd
    exact nulK_support R τ σ hτ hσ I J d hd
  set X : Site n → Fin 3 → Fin 3 → ZP → ℝ := fun z I J d =>
    inner ℝ (Fch Lg U z I) (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J)) with hX
  have hsplit : ∀ z I J, ∑ᶠ d, (x.m I J d - nulK τ σ I J d) * X z I J d =
      ∑ᶠ d, x.m I J d * X z I J d - ∑ᶠ d, nulK τ σ I J d * X z I J d := by
    intro z I J
    simp only [sub_mul]
    exact finsum_sub_distrib ((hfm I J).subset (Function.support_mul_subset_left _ _))
      ((hfn I J).subset (Function.support_mul_subset_left _ _))
  have tid := torus_identity Lg τ σ (fun i => (Bx R).finite_toSet.subset (fun d hd => hτ i d hd))
    (fun i => (Bx R).finite_toSet.subset (fun d hd => hσ i d hd)) U
  have hω : ∑ x' : Site n, omegaAt (omega1 Lg hRW p g x.ω τ σ (fun _ => ((R : ℤ) + 3))) U x' =
      ∑ x' : Site n, omegaAt x.ω U x' + (1 / (2 * g ^ 2)) * ∑ q : Site n, EZ Lg τ σ (pull n q U) 0 := by
    have step : ∀ x' : Site n, omegaAt (omega1 Lg hRW p g x.ω τ σ (fun _ => ((R : ℤ) + 3))) U x' =
        omegaAt x.ω U x' + (1 / (2 * g ^ 2)) * EZ Lg τ σ (pull n (x' + dsp n (fun _ => ((R : ℤ) + 3))) U) 0 := by
      intro x'
      rw [omegaAt_eq]
      unfold omega1
      rw [if_pos (GoodC_cubeRead Lg p g U hU x'), subC_cubeRead, Ec_cubeRead Lg R _ τ σ hτ hσ _ hq U x',
        EZ_pull_shift]
      rfl
    simp only [step]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    exact Fintype.sum_equiv (Equiv.addRight (dsp n (fun _ => ((R : ℤ) + 3)))) _ _ (fun x' => rfl)
  unfold Phi
  have hz : ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d : Fin 3 → ℤ,
      (x.m I J d - nulK τ σ I J d) * inner ℝ (Fch Lg U z I) (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J)) =
      ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d : Fin 3 → ℤ,
        x.m I J d * inner ℝ (Fch Lg U z I) (Lg.Ad (Tst U z d) (Fch Lg U (z + dsp n d) J)) -
      ∑ q : Site n, EZ Lg τ σ (pull n q U) 0 := by
    rw [← tid]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_)))
    exact hsplit z I J
  rw [hz, hω]
  ring

end Cube7
end Lat3
end UVLean
