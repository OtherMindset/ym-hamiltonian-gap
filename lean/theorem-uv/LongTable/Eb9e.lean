/- Job Eb9, part 5: measurability of the local term in the fields. No `sorry`. -/
import LongTable.Eb9d

open Finset Filter Topology UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3 MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt UVLean.Stmt2 UVLean.Cluster UVLean.Signed

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G) {L : ℕ} [NeZero L]

/-- the action `Ad` is measurable in both arguments (proved below for the two groups) -/
def AdMeas : Prop := Measurable fun p : G × Lg.𝔤 => Lg.Ad p.1 p.2

variable {Z : Type} [MeasurableSpace Z] {U : Z → Link L → G} {θ : Z → EE L L Lg.𝔤}
  {F : Z → FF L L Lg.𝔤}

theorem m_ad (hA : AdMeas Lg) {g : Z → G} {v : Z → Lg.𝔤} (hg : Measurable g) (hv : Measurable v) :
    Measurable fun z => Lg.Ad (g z) (v z) := hA.comp (hg.prodMk hv)

theorem m_curl (hA : AdMeas Lg) (hU : Measurable U) {v : Z → EE L L Lg.𝔤}
    (hv : ∀ l, Measurable fun z => v z l) (p : Sites L) :
    Measurable fun z => curlU Lg (U z) (v z) p := by
  have u : ∀ l, Measurable fun z => U z l := fun l => (measurable_pi_apply l).comp hU
  show Measurable fun z => Lg.Ad (U z (p, 0)) (v z (p, 0))
    + Lg.Ad (U z (p, 0) * U z (p + e0, 1)) (v z (p + e0, 1))
    - Lg.Ad (U z (p, 0) * U z (p + e0, 1)) (v z (p + e1, 0))
    - Lg.Ad (U z (p, 0) * U z (p + e0, 1) * (U z (p + e1, 0))⁻¹) (v z (p, 1))
  exact (((m_ad Lg hA (u _) (hv _)).add (m_ad Lg hA ((u _).mul (u _)) (hv _))).sub
    (m_ad Lg hA ((u _).mul (u _)) (hv _))).sub
    (m_ad Lg hA (((u _).mul (u _)).mul (u _).inv) (hv _))

theorem ad_symm (g : G) (v : Lg.𝔤) : (Lg.Ad g).symm v = Lg.Ad g⁻¹ v := by
  rw [map_inv]; rfl

theorem m_adj (hA : AdMeas Lg) (hU : Measurable U) {w : Z → FF L L Lg.𝔤}
    (hw : ∀ p, Measurable fun z => w z p) (l : Link L) :
    Measurable fun z => Ls (curlU Lg (U z)) (w z) l := by
  have u : ∀ l, Measurable fun z => U z l := fun l => (measurable_pi_apply l).comp hU
  have e : ∀ z, Ls (curlU Lg (U z)) (w z) l
      = adjFn (fun y => Lg.Ad (U z (y, 0))) (fun y => Lg.Ad (U z (y, 0) * U z (y + e0, 1)))
          (fun y => Lg.Ad (U z (y, 0) * U z (y + e0, 1)))
          (fun y => Lg.Ad (U z (y, 0) * U z (y + e0, 1) * (U z (y + e1, 0))⁻¹)) (w z) l := by
    intro z
    unfold curlU
    rw [Ls_eq]
  simp only [e]
  unfold adjFn
  by_cases h : l.2 = 0
  · simp only [ite_eq_left h, ad_symm]
    exact (m_ad Lg hA (u _).inv (hw _)).sub
      (m_ad Lg hA ((u _).mul (u _)).inv (hw _))
  · simp only [ite_eq_right h, ad_symm]
    exact (m_ad Lg hA ((u _).mul (u _)).inv (hw _)).sub
      (m_ad Lg hA (((u _).mul (u _)).mul (u _).inv).inv (hw _))

theorem m_w (hA : AdMeas Lg) (hU : Measurable U) (hθ : ∀ l, Measurable fun z => θ z l)
    (hF : ∀ p, Measurable fun z => F z p) (S : ℕ) (κ : ℝ) (n i : ℕ) (l : Link L) :
    Measurable fun z => wU Lg (U z) S n κ (θ z) (F z) i l := by
  induction n generalizing i l with
  | zero =>
    simp only [wU_zero]
    exact measurable_const
  | succ n ih =>
    by_cases hi : i ≤ S
    · simp only [wU_succ_l Lg _ S κ _ _ n i hi]
      refine Measurable.const_smul (Finset.measurable_sum _ fun k _ => Measurable.const_smul ?_ _) _
      refine m_adj Lg hA hU (fun p => ?_) l
      have e : ∀ z, PhiF Lg (U z) S n κ (θ z) (F z) k p
          = F z p + ((k : ℝ) / S) • curlU Lg (U z) (θ z) p
            + curlU Lg (U z) (wU Lg (U z) S n κ (θ z) (F z) k) p := fun z => rfl
      simp only [e]
      exact ((hF p).add ((m_curl Lg hA hU hθ p).const_smul _)).add
        (m_curl Lg hA hU (fun l' => ih k l') p)
    · have e : ∀ z, wU Lg (U z) S (n + 1) κ (θ z) (F z) i l = 0 := by
        intro z
        unfold wU
        rw [wG_out _ S (n + 1) κ _ _ i hi]; rfl
      simp only [e]
      exact measurable_const

theorem m_Phi (hA : AdMeas Lg) (hU : Measurable U) (hθ : ∀ l, Measurable fun z => θ z l)
    (hF : ∀ p, Measurable fun z => F z p) (S : ℕ) (κ : ℝ) (n i : ℕ) (p : Sites L) :
    Measurable fun z => PhiF Lg (U z) S n κ (θ z) (F z) i p := by
  have e : ∀ z, PhiF Lg (U z) S n κ (θ z) (F z) i p
      = F z p + ((i : ℝ) / S) • curlU Lg (U z) (θ z) p
        + curlU Lg (U z) (wU Lg (U z) S n κ (θ z) (F z) i) p := fun z => rfl
  simp only [e]
  exact ((hF p).add ((m_curl Lg hA hU hθ p).const_smul _)).add
    (m_curl Lg hA hU (fun l' => m_w Lg hA hU hθ hF S κ n i l') p)

theorem m_xF (hA : AdMeas Lg) (hU : Measurable U) (hθ : ∀ l, Measurable fun z => θ z l)
    (hF : ∀ p, Measurable fun z => F z p) (S : ℕ) (κ : ℝ) (n i : ℕ) (l : Link L) :
    Measurable fun z => xF Lg (U z) S n κ (θ z) (F z) i l := by
  have e : ∀ z, xF Lg (U z) S n κ (θ z) (F z) i l
      = U z l * Lg.expo (((i : ℝ) / S) • θ z l + wU Lg (U z) S n κ (θ z) (F z) i l) := fun z => rfl
  simp only [e]
  exact ((measurable_pi_apply l).comp hU).mul (Lg.expo_cont.measurable.comp
    (((hθ l).const_smul _).add (m_w Lg hA hU hθ hF S κ n i l)))

theorem m_xiF (hA : AdMeas Lg) (hU : Measurable U) (hθ : ∀ l, Measurable fun z => θ z l)
    (hF : ∀ p, Measurable fun z => F z p) (S : ℕ) (κ : ℝ) (n i : ℕ) (l : Link L) :
    Measurable fun z => xiF Lg (U z) S n κ (θ z) (F z) i l := by
  unfold xiF
  exact (Lg.Log_meas.comp ((m_xF Lg hA hU hθ hF S κ n i l).inv.mul
    (m_xF Lg hA hU hθ hF S κ n (i + 1) l))).const_smul _

theorem m_holS {V : Z → Link L → G} (hV : ∀ l, Measurable fun z => V z l) (p : Sites L) :
    Measurable fun z => holS (V z) p := by
  unfold holS
  exact (((hV _).mul (hV _)).mul (hV _).inv).mul (hV _).inv

theorem m_uext {j : ℕ} {x : Z → Link L → (Fin j → G)} (hx : Measurable x) (i : ℕ) (l : Link L) :
    Measurable fun z => uext (swapU (x z)) i l := by
  cases i with
  | zero => exact measurable_const
  | succ n =>
    simp only [uext]
    by_cases h : n < j
    · simp only [dif_pos h]
      exact (measurable_pi_apply (⟨n, h⟩ : Fin j)).comp ((measurable_pi_apply l).comp hx)
    · simp only [dif_neg h]
      exact measurable_const

theorem m_pfr (P : Par) (hA : AdMeas Lg) (hK : KernelFacts D) (hfc : Continuous D.f) (hτ : 0 < P.τ)
    (hU : Measurable U) (hθ : ∀ l, Measurable fun z => θ z l) (hF : ∀ p, Measurable fun z => F z p)
    {x : Z → Link L → (Fin P.j → G)} (hx : Measurable x) (q : Sites L) :
    Measurable fun z => pfr D Lg P (U z) (θ z) (F z) q (x z) := by
  have hδ : 0 < P.τ / ((P.j + 1 : ℕ) : ℝ) := by positivity
  have hp : Measurable fun g => D.p (P.τ / ((P.j + 1 : ℕ) : ℝ)) g :=
    (continuous_iff_continuousAt.2 fun g => (hK.cont.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ => ⟨hδ, Set.mem_univ _⟩).continuousAt).measurable
  have my : ∀ (i : ℕ) (l : Link L), Measurable fun z => yF Lg (swapU (x z)) i l := fun i l =>
    Lg.Log_meas.comp (m_uext hx i l)
  have mxi := fun i l => m_xiF Lg hA hU hθ hF (P.j + 1) (P.κ Lg) (P.m + 1) i l
  have mw := fun i l => m_w Lg hA hU hθ hF (P.j + 1) (P.κ Lg) (P.m + 1) i l
  have mA : ∀ l, Measurable fun z => Afac D Lg (U z) P.j P.m (P.κ Lg) (θ z) (F z)
      (P.τ / (P.j + 1 : ℕ)) P.τ (swapU (x z)) l := by
    intro l
    have mu : ∀ i, Measurable fun z =>
        uext (swapU (x z)) (i + 1) l * (uext (swapU (x z)) i l)⁻¹ := fun i =>
      (m_uext hx (i + 1) l).mul (m_uext hx i l).inv
    have mL : Measurable fun z =>
        LamE Lg (U z) P.j P.m (P.κ Lg) (θ z) (F z) P.τ (swapU (x z)) l := by
      unfold LamE
      refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => Measurable.inner ?_ (my i l)) _
      exact (((mw (i + 1) l).sub ((mw i l).const_smul _)).add (mw (i - 1) l)).const_smul _
    unfold Afac
    refine (Finset.measurable_prod _ fun i _ => ?_).mul (Real.measurable_exp.comp ?_)
    · exact (hp.comp ((Lg.expo_cont.measurable.comp ((mxi i l).const_smul _)).mul (mu i))).div
        (hp.comp (mu i))
    · exact (((Finset.measurable_sum _ fun i _ => (mxi i l).norm.pow_const 2).const_mul _).const_mul _).sub mL
  have mB : Measurable fun z => Bfac D Lg (U z) P.j P.m (P.κ Lg) (θ z) (F z) P.c P.τ
      (swapU (x z)) q := by
    have mxx := fun i l => m_xF Lg hA hU hθ hF (P.j + 1) (P.κ Lg) (P.m + 1) i l
    have mL : Measurable fun z =>
        LamP Lg (U z) P.j P.m (P.κ Lg) (θ z) (F z) P.τ (swapU (x z)) q := by
      unfold LamP Sp
      refine Measurable.const_mul (Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
        Measurable.const_mul ?_ _) _) _
      exact (m_Phi Lg hA hU hθ hF _ _ _ i q).inner
        (m_curl Lg hA hU (v := fun z => yF Lg (swapU (x z)) i) (fun l => my i l) q)
    unfold Bfac Sp
    refine Real.measurable_exp.comp (Measurable.add ?_ mL)
    refine Measurable.const_mul (Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
      Measurable.const_mul ?_ _) _) _
    refine Measurable.sub ?_ ?_
    · exact hfc.measurable.comp (m_holS (V := fun z => xF Lg (U z) (P.j + 1) (P.m + 1) (P.κ Lg)
        (θ z) (F z) i * uext (swapU (x z)) i) (fun l => (mxx i l).mul (m_uext hx i l)) q)
    · exact hfc.measurable.comp (m_holS (fun l => mxx i l) q)
  unfold pfr
  exact (mB.mul (Finset.measurable_prod _ fun l _ => (mA l).sqrt)).sub_const _

end
end UVLean.Eb
