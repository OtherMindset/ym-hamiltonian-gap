/- Reply 29, T2 (part 2): `L0` of a link field supported in a chart box is the same on two tori, and `Hb` agrees.
No `sorry`. -/
import LongTable.S12g1
import LongTable.S10h3

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G)

/-- support of a link field in the chart box `[R+1, W-R-2]³` based at `x0` -/
def SuppBox {n : Tor} (R W : ℕ) (x0 : Site n) (x : Link n → Lg.𝔤) : Prop :=
  ∀ z μ, x (z, μ) ≠ 0 → ∃ q : ZP, (∀ i, (R : ℤ) + 1 ≤ q i ∧ q i ≤ (W : ℤ) - R - 2) ∧ z = x0 + dsp n q

/-- matching of two link fields in the charts -/
def MatchLink {n₁ n₂ : Tor} (W : ℕ) (x₁ : Site n₁) (x₂ : Site n₂) (a : Link n₁ → Lg.𝔤) (b : Link n₂ → Lg.𝔤) : Prop :=
  ∀ p μ, InCube (W : ℤ) p μ → a (x₁ + dsp n₁ p, μ) = b (x₂ + dsp n₂ p, μ)

theorem L0_chart {n : Tor} [∀ i, NeZero (n i)] (v : Conf n G) (x : Link n → Lg.𝔤) (x0 : Site n) (p : ZP) (I : Fin 3) :
    L0 Lg v x (x0 + dsp n p) I =
      x (x0 + dsp n p, (planeDirs I).1) + Lg.Ad (v (x0 + dsp n p, (planeDirs I).1))
        (x (x0 + dsp n (p + Pi.single (planeDirs I).1 1), (planeDirs I).2))
      - Lg.Ad (v (x0 + dsp n p, (planeDirs I).2)) (x (x0 + dsp n (p + Pi.single (planeDirs I).2 1), (planeDirs I).1))
      - x (x0 + dsp n p, (planeDirs I).2) := by
  unfold L0; rw [shift_dsp, shift_dsp]

theorem InCube_shift (W : ℤ) (p : ZP) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ W - 2) (μ ν : Fin 3) :
    InCube W p μ ∧ ∀ ρ, InCube W (p + Pi.single ν 1) ρ := by
  have h1 : ∀ i, 0 ≤ (p + Pi.single ν 1 : ZP) i ∧ (p + Pi.single ν 1 : ZP) i ≤ W - 1 := by
    intro i
    have := hp i
    by_cases h : i = ν
    · subst h; simp; omega
    · simp [Pi.single_eq_of_ne h]; omega
  refine ⟨⟨fun i => ⟨(hp i).1, by linarith [(hp i).2]⟩, by linarith [(hp μ).2]⟩, fun ρ => ⟨fun i => ⟨(h1 i).1, by linarith [(h1 i).2]⟩, ?_⟩⟩
  · have := (h1 ρ).2
    have h2 : (p + Pi.single ν 1 : ZP) ρ + 1 ≤ W := by
      have := hp ρ
      by_cases h : ρ = ν
      · subst h; simp; omega
      · simp [Pi.single_eq_of_ne h]; omega
    exact h2

/-- `L0` matches at chart points `p ∈ [0,W-2]³` -/
theorem L0_match {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] (W : ℕ) (x₁ : Site n₁) (x₂ : Site n₂)
    (U₁ : Conf n₁ G) (U₂ : Conf n₂ G) (a₁ : Link n₁ → Lg.𝔤) (a₂ : Link n₂ → Lg.𝔤)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (x₁ + dsp n₁ p, μ) = U₂ (x₂ + dsp n₂ p, μ))
    (ha : MatchLink Lg W x₁ x₂ a₁ a₂) (p : ZP) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ (W : ℤ) - 2) (I : Fin 3) :
    L0 Lg U₁ a₁ (x₁ + dsp n₁ p) I = L0 Lg U₂ a₂ (x₂ + dsp n₂ p) I := by
  rw [L0_chart, L0_chart]
  have c1 := InCube_shift (W : ℤ) p hp (planeDirs I).1 (planeDirs I).1
  have c2 := InCube_shift (W : ℤ) p hp (planeDirs I).2 (planeDirs I).2
  have e1 := InCube_shift (W : ℤ) p hp (planeDirs I).2 (planeDirs I).1
  rw [ha p _ c1.1, ha p _ e1.1, hU p _ c1.1, hU p _ e1.1,
    ha _ _ (c1.2 _), ha _ _ (c2.2 _)]

/-- the support of `L0 x` lies in the chart box `[R, W-R-2]³` -/
theorem L0_supp {n : Tor} [∀ i, NeZero (n i)] (R W : ℕ) (x0 : Site n) (v : Conf n G) (x : Link n → Lg.𝔤)
    (hx : SuppBox Lg R W x0 x) (z : Site n) (I : Fin 3) (h : L0 Lg v x z I ≠ 0) :
    ∃ p : ZP, (∀ i, (R : ℤ) ≤ p i ∧ p i ≤ (W : ℤ) - R - 2) ∧ z = x0 + dsp n p := by
  by_contra hno
  apply h
  have hz : ∀ μ, x (z, μ) ≠ 0 → False := by
    intro μ hμ
    obtain ⟨q, hq, hzq⟩ := hx z μ hμ
    exact hno ⟨q, fun i => ⟨by linarith [(hq i).1], (hq i).2⟩, hzq⟩
  have hs : ∀ μ ν, x (shift μ z, ν) ≠ 0 → False := by
    intro μ ν hμ
    obtain ⟨q, hq, hzq⟩ := hx _ ν hμ
    apply hno
    refine ⟨q - Pi.single μ 1, fun i => ?_, ?_⟩
    · have := hq i
      by_cases hi : i = μ
      · subst hi; simp; constructor <;> linarith [this.1, this.2]
      · simp [Pi.single_eq_of_ne hi]; constructor <;> linarith [this.1, this.2]
    · have e : shift μ z = z + ee n μ := rfl
      have e2 : z = x0 + dsp n q - ee n μ := by rw [← hzq, e]; abel
      rw [e2, ← dsp_eZ, dsp_sub']
      simp [eZ]; abel
  unfold L0
  have a1 : x (z, (planeDirs I).1) = 0 := by by_contra hc; exact hz _ hc
  have a2 : x (z, (planeDirs I).2) = 0 := by by_contra hc; exact hz _ hc
  have a3 : x (shift (planeDirs I).1 z, (planeDirs I).2) = 0 := by by_contra hc; exact hs _ _ hc
  have a4 : x (shift (planeDirs I).2 z, (planeDirs I).1) = 0 := by by_contra hc; exact hs _ _ hc
  rw [a1, a2, a3, a4]; simp

variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)]

/-- **T2 (Hb).** -/
theorem Hb_transfer (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (W : ℕ) (hW1 : ∀ i, W < n₁ i) (hW2 : ∀ i, W < n₂ i)
    (x₁ : Site n₁) (x₂ : Site n₂) (U₁ : Conf n₁ G) (U₂ : Conf n₂ G)
    (hU : ∀ p μ, InCube (W : ℤ) p μ → U₁ (x₁ + dsp n₁ p, μ) = U₂ (x₂ + dsp n₂ p, μ))
    (a₁ b₁ : Link n₁ → Lg.𝔤) (a₂ b₂ : Link n₂ → Lg.𝔤)
    (hsa₁ : SuppBox Lg R W x₁ a₁) (hsb₁ : SuppBox Lg R W x₁ b₁)
    (hsa₂ : SuppBox Lg R W x₂ a₂) (hsb₂ : SuppBox Lg R W x₂ b₂)
    (ha : MatchLink Lg W x₁ x₂ a₁ a₂) (hb : MatchLink Lg W x₁ x₂ b₁ b₂) :
    Hb Lg R m U₁ a₁ b₁ = Hb Lg R m U₂ a₂ b₂ := by
  classical
  -- agreement of L0 on all points of the cube
  have agree : ∀ (a₁ : Link n₁ → Lg.𝔤) (a₂ : Link n₂ → Lg.𝔤), SuppBox Lg R W x₁ a₁ → SuppBox Lg R W x₂ a₂ →
      MatchLink Lg W x₁ x₂ a₁ a₂ → ∀ p, PtIn (W : ℤ) p → ∀ I,
        L0 Lg U₁ a₁ (x₁ + dsp n₁ p) I = L0 Lg U₂ a₂ (x₂ + dsp n₂ p) I := by
    intro a₁ a₂ s₁ s₂ hm p hp I
    by_cases hin : ∀ i, 0 ≤ p i ∧ p i ≤ (W : ℤ) - 2
    · exact L0_match Lg W x₁ x₂ U₁ U₂ a₁ a₂ hU hm p hin I
    · have z1 : L0 Lg U₁ a₁ (x₁ + dsp n₁ p) I = 0 := by
        by_contra hne
        obtain ⟨q, hq, hzq⟩ := L0_supp Lg R W x₁ U₁ a₁ s₁ _ I hne
        have := chart_inj x₁ W hW1 (fun i => hp i) (fun i => ⟨by linarith [(hq i).1, (Nat.cast_nonneg R : (0:ℤ) ≤ R)], by linarith [(hq i).2, (Nat.cast_nonneg R : (0:ℤ) ≤ R)]⟩) hzq
        apply hin; intro i; rw [this]; constructor <;> linarith [(hq i).1, (hq i).2, (Nat.cast_nonneg R : (0:ℤ) ≤ R)]
      have z2 : L0 Lg U₂ a₂ (x₂ + dsp n₂ p) I = 0 := by
        by_contra hne
        obtain ⟨q, hq, hzq⟩ := L0_supp Lg R W x₂ U₂ a₂ s₂ _ I hne
        have := chart_inj x₂ W hW2 (fun i => hp i) (fun i => ⟨by linarith [(hq i).1, (Nat.cast_nonneg R : (0:ℤ) ≤ R)], by linarith [(hq i).2, (Nat.cast_nonneg R : (0:ℤ) ≤ R)]⟩) hzq
        apply hin; intro i; rw [this]; constructor <;> linarith [(hq i).1, (hq i).2, (Nat.cast_nonneg R : (0:ℤ) ≤ R)]
      rw [z1, z2]
  have supp : ∀ {n : Tor} [∀ i, NeZero (n i)] (x0 : Site n) (U : Conf n G) (a : Link n → Lg.𝔤), SuppBox Lg R W x0 a →
      ∀ z I, L0 Lg U a z I ≠ 0 → ∃ p : ZP, (∀ i, (R : ℤ) ≤ p i ∧ p i ≤ (W : ℤ) - R - 2) ∧ z = x0 + dsp n p := by
    intro n _ x0 U a s z I h
    exact L0_supp Lg R W x0 U a s z I h
  unfold Hb
  have q1 := qb_transfer Lg R m W hW1 hW2 x₁ x₂ U₁ U₂ hU (L0 Lg U₁ a₁) (L0 Lg U₁ b₁)
    (L0 Lg U₂ a₂) (L0 Lg U₂ b₂) (fun z I => supp x₁ U₁ a₁ hsa₁ z I) (fun z I => supp x₂ U₂ a₂ hsa₂ z I)
    (fun p hp I => agree a₁ a₂ hsa₁ hsa₂ ha p (fun i => ⟨(hp i).1, by linarith [(hp i).2]⟩) I) (fun p hp I => agree b₁ b₂ hsb₁ hsb₂ hb p (fun i => ⟨(hp i).1, by linarith [(hp i).2]⟩) I)
  have q2 := qb_transfer Lg R m W hW1 hW2 x₁ x₂ U₁ U₂ hU (L0 Lg U₁ b₁) (L0 Lg U₁ a₁)
    (L0 Lg U₂ b₂) (L0 Lg U₂ a₂) (fun z I => supp x₁ U₁ b₁ hsb₁ z I) (fun z I => supp x₂ U₂ b₂ hsb₂ z I)
    (fun p hp I => agree b₁ b₂ hsb₁ hsb₂ hb p (fun i => ⟨(hp i).1, by linarith [(hp i).2]⟩) I) (fun p hp I => agree a₁ a₂ hsa₁ hsa₂ ha p (fun i => ⟨(hp i).1, by linarith [(hp i).2]⟩) I)
  rw [q1, q2]

end Ext
end Lat3
end UVLean
