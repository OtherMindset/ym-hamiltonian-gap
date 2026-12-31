/- Reply 30, F6: the average over orderings of `A_c^σ(V)` on `n` equals `Ψ` of the cube configuration (`PsiSmall`
of `V̂`).  No `sorry`. -/
import LongTable.S12m6
import LongTable.S12f1

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section idx
variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]

/-- the index box `[-1, Wc]³` -/
def Kall (Wc : ℕ) : Finset ZP := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-1 : ℤ) Wc)

theorem mem_Kall (Wc : ℕ) (k : ZP) : k ∈ Kall Wc ↔ IdxBox Wc k := by
  simp [Kall, IdxBox, Fintype.mem_piFinset, Finset.mem_Icc]

theorem cellAt_inj_Kall (Wc : ℕ) (hs : ∀ j, Wc + 2 ≤ n' j / N) (o : Cube.CS n' N) :
    Set.InjOn (cellAt N o) (Kall Wc : Set ZP) := by
  intro k hk k' hk' e
  rw [Finset.mem_coe, mem_Kall] at hk hk'
  refine cellAt_inj N o k k' (fun j => ?_) e
  have := hk j; have := hk' j; have := hs j; omega

/-- the cells of the chart box -/
def Bchart (Wc : ℕ) (o : Cube.CS n' N) : Finset (Cube.CS n' N) := (Kall Wc).image (cellAt N o)

noncomputable def idxEquiv (Wc : ℕ) (hs : ∀ j, Wc + 2 ≤ n' j / N) (o : Cube.CS n' N) : Kall Wc ≃ Bchart N Wc o :=
  Equiv.ofBijective (fun k => ⟨cellAt N o k.1, Finset.mem_image.2 ⟨k.1, k.2, rfl⟩⟩)
    ⟨fun a b e => Subtype.ext (cellAt_inj_Kall N Wc hs o a.2 b.2 (congrArg Subtype.val e)),
     fun c => by
       obtain ⟨k, hk, hc⟩ := Finset.mem_image.1 c.2
       exact ⟨⟨k, hk⟩, Subtype.ext hc⟩⟩

theorem idxEquiv_apply (Wc : ℕ) (hs : ∀ j, Wc + 2 ≤ n' j / N) (o : Cube.CS n' N) (k : Kall Wc) :
    ((idxEquiv N Wc hs o k) : Cube.CS n' N) = cellAt N o k.1 := rfl

end idx

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)
variable {n : Tor} [∀ i, NeZero (n i)] (N : ℕ) [NeZero N] [∀ i, NeZero (n i / N)]

theorem card_equiv_fact (C : Type) [Fintype C] :
    (Fintype.card (C ≃ Fin (Fintype.card C)) : ℝ) = ((Fintype.card C).factorial : ℝ) := by
  rw [Fintype.card_equiv (Fintype.equivFin C)]

/-- **F6.** For `V` on `n` with the small-layer package and `V̂` small, the average over orderings of
`A_c^σ(V)` at the cell `c` at the centre of the box is `Ψ`'s `PsiSmall` of `V̂`. -/
theorem F6 (R r k0 ϱ : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
    (hjf : ∀ h X, jf (Lg.Ad h X) = jf X) (ω : (CubeLink R → G) → ℝ)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (g s0 : ℝ)
    (hf : SmallFam Lg R m g N r (tor0 N ϱ) s0) (hRN4 : 4 * R + 4 ≤ N) (hϱ : k0 * (2 * r + 4) + 3 * r + 12 ≤ ϱ)
    (hd : ∀ i, N ∣ n i) (hs : ∀ j, 2 * ϱ + 3 ≤ n j / N) (V : Conf n G) (PV : Pkg Lg R m g N r V)
    (o_out : Cube.CS n N)
    (hsm : Small Lg s0 (Vhat (boxLF V (cellRoot N o_out)) (boxW N ϱ) 0)) :
    (1 / (Fintype.card (Cube.CS n N ≃ Fin (Fintype.card (Cube.CS n N))) : ℝ)) *
      ∑ σ : Cube.CS n N ≃ Fin (Fintype.card (Cube.CS n N)),
        Acell Lg N R m V (labσ N σ) r (PV.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) hd
          (labσ_inj N σ) jf ω g (xfl Lg R m g V N r) σ k0 (cellAt N o_out (fun _ => (ϱ : ℤ))) =
    PsiSmall Lg N ϱ R r k0 m jf ω g s0 hf (Vhat (boxLF V (cellRoot N o_out)) (boxW N ϱ) 0) hsm := by
  set Wc := 2 * ϱ - 2 * r - 5 with hWc
  have hsW₁ : ∀ j, Wc + 2 ≤ n j / N := fun j => by have := hs j; omega
  have hsW₂ : ∀ j, Wc + 2 ≤ tor0 N ϱ j / N := fun j => by rw [tor0_div]; omega
  set o₁ : Cube.CS n N := cellAt N o_out (fun _ => ((r + 3 : ℕ) : ℤ)) with ho₁
  set o₂ : Cube.CS (tor0 N ϱ) N := cellAt N (0 : Cube.CS (tor0 N ϱ) N) (fun _ => ((r + 3 : ℕ) : ℤ)) with ho₂
  let ι : Bchart N Wc o₁ ≃ Bchart N Wc o₂ := (idxEquiv N Wc hsW₁ o₁).symm.trans (idxEquiv N Wc hsW₂ o₂)
  have hι : ∀ k : Kall Wc, ((ι (idxEquiv N Wc hsW₁ o₁ k) : Cube.CS (tor0 N ϱ) N)) = cellAt N o₂ k.1 := by
    intro k; simp [ι, idxEquiv_apply]
  have key := PermAvg.lemmaP_two (Bchart N Wc o₁) (Bchart N Wc o₂) ι
    (fun σ => Acell Lg N R m V (labσ N σ) r (PV.coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) hd
          (labσ_inj N σ) jf ω g (xfl Lg R m g V N r) σ k0 (cellAt N o_out (fun _ => (ϱ : ℤ))))
    (fun σ => Acell Lg N R m (Vhat (boxLF V (cellRoot N o_out)) (boxW N ϱ) 0) (labσ N σ) r
        ((hf _ hsm).coer _ (labσ_inj N σ)) (Nat.pos_of_ne_zero (NeZero.ne N)) (tor0_dvd N ϱ) (labσ_inj N σ)
        jf ω g (xfl Lg R m g (Vhat (boxLF V (cellRoot N o_out)) (boxW N ϱ) 0) N r) σ k0 (cen N ϱ))
    (fun σ₁ σ₂ hM => by
      refine Acell_comp Lg N R r k0 ϱ m jf hjf ω hω g s0 hf hRN4 hϱ hd hs V PV o_out hsm σ₁ σ₂ ?_
      intro k k' hk hk'
      have hk1 : k ∈ Kall Wc := (mem_Kall Wc k).2 hk
      have hk2 : k' ∈ Kall Wc := (mem_Kall Wc k').2 hk'
      have := hM (idxEquiv N Wc hsW₁ o₁ ⟨k, hk1⟩) (idxEquiv N Wc hsW₁ o₁ ⟨k', hk2⟩)
      rw [hι ⟨k, hk1⟩, hι ⟨k', hk2⟩] at this
      simp only [idxEquiv_apply] at this
      simp only [labσ, Nat.cast_lt]
      have e1 : cellAt N o₁ k = cellAt N o₁ k := rfl
      exact this)
  unfold PsiSmall
  have e1 : ((Fintype.card (Cube.CS n N ≃ Fin (Fintype.card (Cube.CS n N))) : ℕ) : ℝ) = ((Fintype.card (Cube.CS n N)).factorial : ℝ) := by
    rw [Fintype.card_equiv (Fintype.equivFin _)]
  have e2 : ((Fintype.card (Cube.CS (tor0 N ϱ) N ≃ Fin (Fintype.card (Cube.CS (tor0 N ϱ) N))) : ℕ) : ℝ) = ((Fintype.card (Cube.CS (tor0 N ϱ) N)).factorial : ℝ) := by
    rw [Fintype.card_equiv (Fintype.equivFin _)]
  rw [e1, e2, one_div, inv_mul_eq_div, one_div, inv_mul_eq_div]
  exact key

end Blk
end Lat3
end UVLean
