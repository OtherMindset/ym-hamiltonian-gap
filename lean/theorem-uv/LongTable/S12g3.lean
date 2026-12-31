/- Reply 29, T2 (part 3): `qb` with the second argument supported in the box, `phiC` matching, `lb` and `Lc`.
No `sorry`. -/
import LongTable.S12g2

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G)

variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)]

/-- **T2 (plaquette form, support on the right).** -/
theorem qb_transfer_r (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (W : ℕ) (hW1 : ∀ i, W < n₁ i) (hW2 : ∀ i, W < n₂ i)
    (x₁ : Site n₁) (x₂ : Site n₂) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (x₁ + dsp n₁ p, μ) = U₂ (x₂ + dsp n₂ p, μ))
    (a₁ b₁ : Site n₁ → Fin 3 → Lg.𝔤) (a₂ b₂ : Site n₂ → Fin 3 → Lg.𝔤)
    (hsb₁ : ∀ z I, b₁ z I ≠ 0 → ∃ p : ZP, (∀ i, (R : ℤ) ≤ p i ∧ p i ≤ (W : ℤ) - R - 2) ∧ z = x₁ + dsp n₁ p)
    (hsb₂ : ∀ z I, b₂ z I ≠ 0 → ∃ p : ZP, (∀ i, (R : ℤ) ≤ p i ∧ p i ≤ (W : ℤ) - R - 2) ∧ z = x₂ + dsp n₂ p)
    (hA : ∀ p : ZP, (∀ i, 0 ≤ p i ∧ p i ≤ (W : ℤ) - 2) → ∀ I, a₁ (x₁ + dsp n₁ p) I = a₂ (x₂ + dsp n₂ p) I)
    (hB : ∀ p : ZP, (∀ i, 0 ≤ p i ∧ p i ≤ (W : ℤ) - 2) → ∀ I, b₁ (x₁ + dsp n₁ p) I = b₂ (x₂ + dsp n₂ p) I) :
    qb Lg R m (T0 Lg U₁) a₁ b₁ = qb Lg R m (T0 Lg U₂) a₂ b₂ := by
  classical
  set In : Finset ZP := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (R : ℤ) ((W : ℤ) - R - 2)) with hIn
  have hmemIn : ∀ p, p ∈ In ↔ ∀ i, (R : ℤ) ≤ p i ∧ p i ≤ (W : ℤ) - R - 2 := by
    intro p; simp [hIn, Fintype.mem_piFinset, Finset.mem_Icc]
  have hpt : ∀ p ∈ In, ∀ d ∈ Bx R, (∀ i, 0 ≤ p i ∧ p i ≤ (W : ℤ) - 2) ∧ (∀ i, 0 ≤ (p - d) i ∧ (p - d) i ≤ (W : ℤ) - 2) := by
    intro p hp d hd
    have h1 := (hmemIn p).1 hp
    have h2 := (mem_Bx R d).1 hd
    refine ⟨fun i => ⟨by linarith [(h1 i).1, (Nat.cast_nonneg R : (0:ℤ) ≤ R)], by linarith [(h1 i).2, (Nat.cast_nonneg R : (0:ℤ) ≤ R)]⟩, fun i => ?_⟩
    have := h2 i
    simp only [Pi.sub_apply]
    constructor <;> linarith [(h1 i).1, (h1 i).2]
  have key : ∀ {n : Tor} [∀ i, NeZero (n i)] (x : Site n) (hWn : ∀ i, W < n i) (U : Conf n G)
      (a b : Site n → Fin 3 → Lg.𝔤)
      (hsb : ∀ z I, b z I ≠ 0 → ∃ p : ZP, (∀ i, (R : ℤ) ≤ p i ∧ p i ≤ (W : ℤ) - R - 2) ∧ z = x + dsp n p),
      qb Lg R m (T0 Lg U) a b =
        ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, ∑ p ∈ In,
          m I J d * inner ℝ (a (x + dsp n (p - d)) I)
            (Lg.Ad (TstZ (pull n x U) (p - d) d) (b (x + dsp n p) J)) := by
    intro n _ x hWn U a b hsb
    unfold qb
    calc _ = ∑ I : Fin 3, ∑ z : Site n, ∑ J : Fin 3, ∑ d ∈ Bx R,
          m I J d * inner ℝ (a z I) (T0 Lg U z d (b (z + dsp n d) J)) := Finset.sum_comm
      _ = ∑ I : Fin 3, ∑ J : Fin 3, ∑ z : Site n, ∑ d ∈ Bx R,
          m I J d * inner ℝ (a z I) (T0 Lg U z d (b (z + dsp n d) J)) :=
          Finset.sum_congr rfl fun I _ => Finset.sum_comm
      _ = ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, ∑ z : Site n,
          m I J d * inner ℝ (a z I) (T0 Lg U z d (b (z + dsp n d) J)) :=
          Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => Finset.sum_comm
      _ = _ := ?_
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun d hd => ?_
    rw [← (Equiv.subRight (dsp n d)).sum_comp]
    simp only [Equiv.subRight_apply, sub_add_cancel]
    have hsub : ∀ w ∈ (Finset.univ : Finset (Site n)), w ∉ In.image (fun p => x + dsp n p) →
        m I J d * inner ℝ (a (w - dsp n d) I) (T0 Lg U (w - dsp n d) d (b w J)) = 0 := by
      intro w _ hw
      have : b w J = 0 := by
        by_contra hne
        obtain ⟨p, hp, hz'⟩ := hsb w J hne
        exact hw (Finset.mem_image.2 ⟨p, (hmemIn p).2 hp, hz'.symm⟩)
      simp [this]
    rw [← Finset.sum_subset (Finset.subset_univ (In.image (fun p => x + dsp n p))) (fun w hw hw' => hsub w hw hw')]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have e : x + dsp n p - dsp n d = x + dsp n (p - d) := by rw [dsp_sub', add_sub_assoc]
      simp only [T0, e, pull_Tst]
    · intro p hp q hq h
      have hpi := (hmemIn p).1 hp
      have hqi := (hmemIn q).1 hq
      exact chart_inj x W hWn (fun i => ⟨by linarith [(hpi i).1, (Nat.cast_nonneg R : (0:ℤ) ≤ R)],
          by linarith [(hpi i).2, (Nat.cast_nonneg R : (0:ℤ) ≤ R)]⟩)
        (fun i => ⟨by linarith [(hqi i).1, (Nat.cast_nonneg R : (0:ℤ) ≤ R)],
          by linarith [(hqi i).2, (Nat.cast_nonneg R : (0:ℤ) ≤ R)]⟩) h
  rw [key x₁ hW1 U₁ a₁ b₁ hsb₁, key x₂ hW2 U₂ a₂ b₂ hsb₂]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun d hd => ?_
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h0, h1⟩ := hpt p hp d hd
  have hT : TstZ (pull n₁ x₁ U₁) (p - d) d = TstZ (pull n₂ x₂ U₂) (p - d) d :=
    TstZ_congr (W : ℤ) _ _ (fun q μ hq => hU q μ hq) (p - d) d (fun i => ⟨(h1 i).1, by linarith [(h1 i).2]⟩)
      (by rw [sub_add_cancel]; exact fun i => ⟨by linarith [(h0 i).1], by linarith [(h0 i).2]⟩)
  rw [hT, hA (p - d) h1 I, hB p h0 J]

/-- `phiC` matches at chart points `p ∈ [0,W-2]³` -/
theorem phiC_match (W : ℕ) (g : ℝ) (x₁ : Site n₁) (x₂ : Site n₂) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (x₁ + dsp n₁ p, μ) = U₂ (x₂ + dsp n₂ p, μ))
    (p : ZP) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ (W : ℤ) - 2) (I : Fin 3) :
    phiC Lg g U₁ (x₁ + dsp n₁ p) I = phiC Lg g U₂ (x₂ + dsp n₂ p) I := by
  unfold phiC
  rw [pull_hol, pull_hol]
  congr 2
  unfold holZ pull
  have c1 := InCube_shift (W : ℤ) p hp (planeDirs I).1 (planeDirs I).1
  have c2 := InCube_shift (W : ℤ) p hp (planeDirs I).2 (planeDirs I).2
  have e1 := InCube_shift (W : ℤ) p hp (planeDirs I).2 (planeDirs I).1
  have f1 := InCube_shift (W : ℤ) p hp (planeDirs I).1 (planeDirs I).2
  simp only [eZ]
  rw [hU p _ c1.1, hU p _ c2.1, hU _ _ (c1.2 _), hU _ _ (c2.2 _)]

end Ext
end Lat3
end UVLean
