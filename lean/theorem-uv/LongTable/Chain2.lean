/- Job B (reply 13): the level-0 measure `ν₀` and its total mass `ν₀(univ) = Z_m`, `m = N_t · S`. -/
import LongTable.Chain0
import LongTable.Chain1

open MeasureTheory Set

namespace UVLean
namespace Chain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {L : ℕ} [NeZero L]

instance etaProb (L Nt : ℕ) [NeZero L] [NeZero Nt] : IsProbabilityMeasure (Lat3.eta (n3 L Nt) G) := by
  unfold Lat3.eta; infer_instance

/-- The density of `ν₀` with respect to `η`: `w₀(U) = ∏_t k_S(U_t, (U_{t+1})^{h_t})`, with `k_S` the kernel
of one time step with `S = j + 1` sub-steps of size `τ` (so `t = τ` in `ht : 0 < τ`). -/
noncomputable def w0 (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (j : ℕ) {Nt : ℕ} [NeZero Nt] (U : Lat3.Conf (n3 L Nt) G) : ℝ :=
  ∏ t : ZMod Nt, (kStep (L := L) D hK hP lam hτ j).ev (spat U t, gact (temp U t) (spat U (t + 1)))

/-- `ν₀`: the measure with density `w₀` with respect to the Haar probability `η` on the finest torus. -/
noncomputable def nu0 (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (j : ℕ) (Nt : ℕ) [NeZero Nt] : Measure (Lat3.Conf (n3 L Nt) G) :=
  (Lat3.eta (n3 L Nt) G).withDensity fun U => ENNReal.ofReal (w0 D hK hP lam hτ j U)

theorem w0_nonneg (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (j : ℕ) {Nt : ℕ} [NeZero Nt] (U : Lat3.Conf (n3 L Nt) G) : 0 ≤ w0 D hK hP lam hτ j U :=
  Finset.prod_nonneg fun t _ => kStep_nonneg D hK hP lam hτ j _


theorem cont_w0 (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (lam : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (j : ℕ) {Nt : ℕ} [NeZero Nt] : Continuous (w0 (L := L) D hK hP lam hτ j (Nt := Nt) (G := G)) := by
  unfold w0
  refine continuous_finsetProd _ fun t _ => ?_
  have h1 : ∀ s : ZMod Nt, Continuous (fun U : Lat3.Conf (n3 L Nt) G => spat U s) := fun s =>
    continuous_pi fun e => continuous_apply _
  have h2 : ∀ s : ZMod Nt, Continuous (fun U : Lat3.Conf (n3 L Nt) G => temp U s) := fun s =>
    continuous_pi fun e => continuous_apply _
  exact (kStep (L := L) D hK hP lam hτ j).continuous_ev.comp
    ((h1 t).prodMk (continuous_gact_pair.comp ((h2 t).prodMk (h1 (t + 1)))))

theorem prod_cyc {X : Type*} (n : ℕ) (f : X → X → ℝ) (a : ZMod (n + 1) → X) :
    ∏ t : ZMod (n + 1), f (a t) (a (t + 1)) =
      (∏ j : Fin n, f (a (show ZMod (n + 1) from j.castSucc)) (a (show ZMod (n + 1) from j.succ))) *
        f (a (show ZMod (n + 1) from Fin.last n)) (a (show ZMod (n + 1) from (0 : Fin (n + 1)))) := by
  have key : ∀ g : ZMod (n + 1) → ℝ, ∏ s : ZMod (n + 1), g s = ∏ s : Fin (n + 1), g s := fun g => rfl
  rw [key, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [castSucc_add_one]
  · have h1 : (show ZMod (n + 1) from Fin.last n) + 1 = (show ZMod (n + 1) from (0 : Fin (n + 1))) := by
      rw [last_eq_neg_one]; simp; rfl
    rw [h1]

/-- **Total mass of `ν₀`, in kernel form**: with `N_t = n+1`, `∫ w₀ dη = Ichain P P n`, `P = (gauge-averaged
step kernel)^S`. -/
theorem integral_w0 (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam : ℝ)
    {τ : ℝ} (hτ : 0 < τ) (j n : ℕ) :
    ∫ U, w0 (L := L) D hK hP lam hτ j U ∂(Lat3.eta (n3 L (n + 1)) G) =
      Ker.Ichain (pw (KK (L := L) D hK hP lam hτ) j) (pw (KK D hK hP lam hτ) j) n := by
  set Fz : (ZMod (n + 1) → Link L → G) × (ZMod (n + 1) → Sites L → G) → ℝ := fun p =>
    ∏ t : ZMod (n + 1), (kStep (L := L) D hK hP lam hτ j).ev (p.1 t, gact (p.2 t) (p.1 (t + 1))) with hFz
  have hcontF : Continuous Fz := by
    refine continuous_finsetProd _ fun t _ => ?_
    have hh : Continuous (fun q : (ZMod (n + 1) → Link L → G) × (ZMod (n + 1) → Sites L → G) =>
        ((q.2 t, q.1 (t + 1)) : (Sites L → G) × (Link L → G))) :=
      ((continuous_apply t).comp continuous_snd).prodMk ((continuous_apply (t + 1)).comp continuous_fst)
    have hg : Continuous (fun q : (ZMod (n + 1) → Link L → G) × (ZMod (n + 1) → Sites L → G) =>
        gact (L := L) (q.2 t) (q.1 (t + 1))) := continuous_gact_pair.comp hh
    exact (kStep (L := L) D hK hP lam hτ j).continuous_ev.comp (((continuous_apply t).comp continuous_fst).prodMk hg)
  have h1 : ∫ U, w0 (L := L) D hK hP lam hτ j U ∂(Lat3.eta (n3 L (n + 1)) G) =
      ∫ p, Fz p ∂((Measure.pi fun _ : ZMod (n + 1) => μL L G).prod (Measure.pi fun _ : ZMod (n + 1) => νL L G)) := by
    rw [← (mp_Psi (G := G) L (n + 1)).integral_comp' Fz]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [hFz, w0, Psi_apply]
  rw [h1, integral_prod _ (hcontF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold Ker.Ichain
  have h2 : ∀ a : ZMod (n + 1) → Link L → G,
      ∫ b, Fz (a, b) ∂(Measure.pi fun _ : ZMod (n + 1) => νL L G) =
        ∏ t : ZMod (n + 1), (pw (KK (L := L) D hK hP lam hτ) j).ev (a t, a (t + 1)) := by
    intro a
    have := integral_fintype_prod_eq_prod (ι := ZMod (n + 1)) (𝕜 := ℝ) (E := fun _ => Sites L → G)
      (μ := fun _ => νL L G) (fun t β => (kStep (L := L) D hK hP lam hτ j).ev (a t, gact β (a (t + 1))))
    simp only [hFz]
    rw [this]
    refine Finset.prod_congr rfl fun t _ => ?_
    exact avgG_kStep D hK hP hC lam hτ j (a t) (a (t + 1))
  simp_rw [h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  exact prod_cyc n (fun u v => (pw (KK (L := L) D hK hP lam hτ) j).ev (u, v)) a


/-- **Milestone `nu0_univ`.** For the torus `(L, L, N_t)`, `N_t = n + 1`, with `S = j + 1` sub-steps of size
`τ = T / (N_t S)` per time step: `ν₀(everything) = Z_m`, `m = N_t · S` (the `Z_m` of `Statement`). -/
theorem nu0_univ (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (hC : PlaqConj D) (lam T : ℝ)
    (hT : 0 < T) (n j : ℕ) [NeZero ((n + 1) * (j + 1))]
    (hτ : 0 < T / (((n + 1) * (j + 1) : ℕ) : ℝ)) :
    nu0 (L := L) D hK hP lam hτ j (n + 1) Set.univ =
      ENNReal.ofReal (Zm D lam T L ((n + 1) * (j + 1))) := by
  unfold nu0
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_w0 D hK hP hC lam hτ j n, Ker.Ichain_eq, kmul_self_eq_pw, pw_pw_aux]
    have hm : (n + 1) * (j + 1) = (j + n * (j + 1)) + 1 := by ring
    rw [Zm_eq_tr_of (L := L) D hK hP hC lam T hT ((n + 1) * (j + 1)) (j + n * (j + 1)) hm]
  · exact (cont_w0 D hK hP lam hτ j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact Filter.Eventually.of_forall fun U => w0_nonneg D hK hP lam hτ j U

end
end Chain
end UVLean

#print axioms UVLean.Chain.nu0_univ