/- Reply 29, T2 (part 1): the quadratic form `qb` of a plaquette field on one torus equals that on another torus when the
configurations and plaquette fields agree in the chart `p ↦ x + dsp p` on a cube `[0,W]³`, and the first field is supported
at chart points `p` with `R ≤ p_i ≤ W - R`.  No `sorry`. -/
import LongTable.S10a4
import LongTable.S7c3
import LongTable.S7c2

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G)

/-- the chart points `x + dsp p`, `p` in the cube, are distinct -/
theorem chart_inj {n : Tor} (x : Site n) (W : ℕ) (hW : ∀ i, W < n i) {p q : ZP}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ W) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ W)
    (h : x + dsp n p = x + dsp n q) : p = q := by
  funext i
  have h1 : dsp n p i = dsp n q i := by
    have := congrFun h i
    simpa using this
  simp only [dsp] at h1
  have h2 : ((p i - q i : ℤ) : ZMod (n i)) = 0 := by
    push_cast; rw [h1]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  have hp' := hp i; have hq' := hq i; have hw := hW i
  obtain ⟨k, hk⟩ := h2
  have hb : (W : ℤ) < n i := by exact_mod_cast hw
  have : k = 0 := by
    by_contra hk0
    have : (n i : ℤ) ≤ |p i - q i| := by
      rw [hk, abs_mul]
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      simp only [Nat.abs_cast]
      nlinarith [(Nat.cast_nonneg (n i) : (0 : ℤ) ≤ n i)]
    have : |p i - q i| ≤ W := by rw [abs_le]; constructor <;> linarith
    linarith
  rw [this] at hk; simp at hk; linarith

variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)]

/-- **T2 (plaquette form).** -/
theorem qb_transfer (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (W : ℕ) (hW1 : ∀ i, W < n₁ i) (hW2 : ∀ i, W < n₂ i)
    (x₁ : Site n₁) (x₂ : Site n₂) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (x₁ + dsp n₁ p, μ) = U₂ (x₂ + dsp n₂ p, μ))
    (a₁ b₁ : Site n₁ → Fin 3 → Lg.𝔤) (a₂ b₂ : Site n₂ → Fin 3 → Lg.𝔤)
    (hsa₁ : ∀ z I, a₁ z I ≠ 0 → ∃ p : ZP, (∀ i, (R : ℤ) ≤ p i ∧ p i ≤ (W : ℤ) - R - 2) ∧ z = x₁ + dsp n₁ p)
    (hsa₂ : ∀ z I, a₂ z I ≠ 0 → ∃ p : ZP, (∀ i, (R : ℤ) ≤ p i ∧ p i ≤ (W : ℤ) - R - 2) ∧ z = x₂ + dsp n₂ p)
    (hA : ∀ p : ZP, (∀ i, 0 ≤ p i ∧ p i ≤ (W : ℤ) - 2) → ∀ I, a₁ (x₁ + dsp n₁ p) I = a₂ (x₂ + dsp n₂ p) I)
    (hB : ∀ p : ZP, (∀ i, 0 ≤ p i ∧ p i ≤ (W : ℤ) - 2) → ∀ I, b₁ (x₁ + dsp n₁ p) I = b₂ (x₂ + dsp n₂ p) I) :
    qb Lg R m (T0 Lg U₁) a₁ b₁ = qb Lg R m (T0 Lg U₂) a₂ b₂ := by
  classical
  -- the inner cube
  set In : Finset ZP := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (R : ℤ) ((W : ℤ) - R - 2)) with hIn
  have hmemIn : ∀ p, p ∈ In ↔ ∀ i, (R : ℤ) ≤ p i ∧ p i ≤ (W : ℤ) - R - 2 := by
    intro p; simp [hIn, Fintype.mem_piFinset, Finset.mem_Icc]
  have hpt : ∀ p ∈ In, ∀ d ∈ Bx R, (∀ i, 0 ≤ p i ∧ p i ≤ (W : ℤ) - 2) ∧ (∀ i, 0 ≤ (p + d) i ∧ (p + d) i ≤ (W : ℤ) - 2) := by
    intro p hp d hd
    have h1 := (hmemIn p).1 hp
    have h2 := (mem_Bx R d).1 hd
    refine ⟨fun i => ⟨by linarith [(h1 i).1, (Nat.cast_nonneg R : (0:ℤ) ≤ R)], by linarith [(h1 i).2, (Nat.cast_nonneg R : (0:ℤ) ≤ R)]⟩, fun i => ?_⟩
    have := h2 i
    simp only [Pi.add_apply]
    constructor <;> linarith [(h1 i).1, (h1 i).2]
  have key : ∀ {n : Tor} [∀ i, NeZero (n i)] (x : Site n) (hWn : ∀ i, W < n i) (U : Conf n G)
      (a b : Site n → Fin 3 → Lg.𝔤)
      (hsa : ∀ z I, a z I ≠ 0 → ∃ p : ZP, (∀ i, (R : ℤ) ≤ p i ∧ p i ≤ (W : ℤ) - R - 2) ∧ z = x + dsp n p),
      qb Lg R m (T0 Lg U) a b =
        ∑ p ∈ In, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
          m I J d * inner ℝ (a (x + dsp n p) I)
            (Lg.Ad (TstZ (pull n x U) p d) (b (x + dsp n (p + d)) J)) := by
    intro n _ x hWn U a b hsa
    unfold qb
    have hsub : ∀ z ∈ (Finset.univ : Finset (Site n)), z ∉ In.image (fun p => x + dsp n p) →
        (∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, m I J d * inner ℝ (a z I) (T0 Lg U z d (b (z + dsp n d) J))) = 0 := by
      intro z _ hz
      refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun d _ => ?_
      have : a z I = 0 := by
        by_contra hne
        obtain ⟨p, hp, hz'⟩ := hsa z I hne
        exact hz (Finset.mem_image.2 ⟨p, (hmemIn p).2 hp, hz'.symm⟩)
      simp [this]
    rw [← Finset.sum_subset (Finset.subset_univ (In.image (fun p => x + dsp n p))) (fun z hz hz' => hsub z hz hz')]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp => ?_
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun d _ => ?_
      simp only [T0, pull_Tst, dsp_add', add_assoc]
    · intro p hp q hq h
      exact chart_inj x W hWn (fun i => ⟨by linarith [((hmemIn p).1 hp i).1, (Nat.cast_nonneg R : (0:ℤ) ≤ R)],
          by linarith [((hmemIn p).1 hp i).2, (Nat.cast_nonneg R : (0:ℤ) ≤ R)]⟩)
        (fun i => ⟨by linarith [((hmemIn q).1 hq i).1, (Nat.cast_nonneg R : (0:ℤ) ≤ R)],
          by linarith [((hmemIn q).1 hq i).2, (Nat.cast_nonneg R : (0:ℤ) ≤ R)]⟩) h
  rw [key x₁ hW1 U₁ a₁ b₁ hsa₁, key x₂ hW2 U₂ a₂ b₂ hsa₂]
  refine Finset.sum_congr rfl fun p hp => ?_
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨h0, h1⟩ := hpt p hp d hd
  have hT : TstZ (pull n₁ x₁ U₁) p d = TstZ (pull n₂ x₂ U₂) p d :=
    TstZ_congr (W : ℤ) _ _ (fun q μ hq => hU q μ hq) p d (fun i => ⟨(h0 i).1, by linarith [(h0 i).2]⟩) (fun i => ⟨(h1 i).1, by linarith [(h1 i).2]⟩)
  rw [hT, hA p h0 I, hB (p + d) h1 J]

end Ext
end Lat3
end UVLean
