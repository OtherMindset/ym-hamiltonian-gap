/- Theorem UV, modules 5 and 6 (first part): gauge data, the torus, the partition function Z (Section 3.2 with
  the limit taken along m = 2^n), the statement of Theorem UV for it, and the reduction of hypothesis (b)
  of `assembly` to bounds on Z.  Facts about the heat kernels and Z that are not proved yet are `Prop`s
  (`KernelFacts`, `ZLimit`, `ZBounds`, `PartH`) that appear as visible hypotheses of the final theorems. -/
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Analysis.Quaternion
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import LongTable.Assembly

open MeasureTheory TopologicalSpace Set Filter Topology

namespace UVLean

/-! ## Haar measure, normalised -/

section Haar
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G]

/-- The normalised Haar measure of a compact group. -/
noncomputable def haarP : Measure G := Measure.haarMeasure (⊤ : PositiveCompacts G)

instance : IsProbabilityMeasure (haarP G) := by
  refine ⟨?_⟩
  have := Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G))
  simpa [haarP] using this

instance : (haarP G).IsHaarMeasure := by unfold haarP; infer_instance
end Haar

/-! ## The torus and the action -/

abbrev Sites (L : ℕ) := ZMod L × ZMod L
abbrev Link (L : ℕ) := Sites L × Fin 2

def shift {L : ℕ} (μ : Fin 2) (x : Sites L) : Sites L :=
  if μ = 0 then (x.1 + 1, x.2) else (x.1, x.2 + 1)

section Gauge
variable {G : Type} [Group G]

/-- Heat kernel at time `t` and plaquette potential `v = f ∘ (ordered product around the plaquette)`. -/
structure Gauge (G : Type) where
  p : ℝ → G → ℝ
  f : G → ℝ

/-- The ordered product `U_x` around the plaquette at `x`. -/
def plaq {L : ℕ} (U : Link L → G) (x : Sites L) : G :=
  U (x, 0) * U (shift 0 x, 1) * (U (shift 1 x, 0))⁻¹ * (U (x, 1))⁻¹

/-- `U^h(x, μ) = h_x U(x, μ) h_{x+μ}⁻¹`. -/
def gact {L : ℕ} (h : Sites L → G) (U : Link L → G) : Link L → G :=
  fun e => h e.1 * U e * (h (shift e.2 e.1))⁻¹

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- The seam: `V_s = U_{s+1}` for `s ≠ -1`, `V_{-1} = (U_0)^h`. -/
def seam {L m : ℕ} [NeZero m] (h : Sites L → G) (U : ZMod m → Link L → G) (s : ZMod m) : Link L → G :=
  if s = -1 then gact h (U 0) else U (s + 1)

/-- `Z_m(λ, L, T)`: the integral over the gauge transformation `h` and the `m` time slices. -/
noncomputable def Zm (D : Gauge G) (lam T : ℝ) (L m : ℕ) [NeZero L] [NeZero m] : ℝ :=
  ∫ h : Sites L → G, ∫ U : ZMod m → Link L → G,
      (∏ s : ZMod m, ∏ e : Link L, D.p (T / m) ((U s e)⁻¹ * seam h U s e)) *
        ∏ s : ZMod m, Real.exp (-(T / m) * lam * ∑ x : Sites L, D.f (plaq (U s) x))
    ∂(Measure.pi fun _ : ZMod m => Measure.pi fun _ : Link L => haarP G)
    ∂(Measure.pi fun _ : Sites L => haarP G)

/-- `Z(λ, L, T) = lim_n Z_{2^n}(λ, L, T)`. `limUnder` returns a junk value if there is no limit, so
`ZLimit` below is a hypothesis. For `L = 0` the value is `0` (it is never used). -/
noncomputable def Zfun (D : Gauge G) (lam : ℝ) (L : ℕ) (T : ℝ) : ℝ :=
  if h : L = 0 then 0 else
    haveI : NeZero L := ⟨h⟩
    limUnder atTop (fun n : ℕ => Zm D lam T L (2 ^ n))

/-- The limit exists (monotone along `2^n` and bounded below). Stated, not proved. -/
def ZLimit (D : Gauge G) : Prop :=
  ∀ (lam T : ℝ) (L : ℕ) [NeZero L], 0 < T →
    Tendsto (fun n : ℕ => Zm D lam T L (2 ^ n)) atTop (𝓝 (Zfun D lam L T))

end Gauge

/-! ## The two groups -/

/-- U(1). -/
noncomputable def U1 : Gauge Circle where
  p t z := ∑' m : ℤ, Real.exp (-t * (m : ℝ) ^ 2 / 2) * (((z : ℂ)) ^ m).re
  f z := 2 - 2 * (z : ℂ).re

/-- The unit quaternions, as a type of its own so that its instances do not clash with Mathlib's. -/
def S3 : Type := Metric.sphere (0 : Quaternion ℝ) 1

namespace S3
noncomputable instance : Group S3 := inferInstanceAs (Group (Metric.sphere (0 : Quaternion ℝ) 1))
instance : TopologicalSpace S3 := inferInstanceAs (TopologicalSpace (Metric.sphere (0 : Quaternion ℝ) 1))
instance : IsTopologicalGroup S3 := inferInstanceAs (IsTopologicalGroup (Metric.sphere (0 : Quaternion ℝ) 1))
instance : CompactSpace S3 := inferInstanceAs (CompactSpace (Metric.sphere (0 : Quaternion ℝ) 1))
instance : T2Space S3 := inferInstanceAs (T2Space (Metric.sphere (0 : Quaternion ℝ) 1))
instance : SecondCountableTopology S3 :=
  inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : Quaternion ℝ) 1))
instance : MeasurableSpace S3 := borel S3
instance : BorelSpace S3 := ⟨rfl⟩

/-- The underlying quaternion. -/
def val (g : S3) : Quaternion ℝ := Subtype.val (α := Quaternion ℝ) (p := fun x => x ∈ Metric.sphere (0 : Quaternion ℝ) 1) g

theorem continuous_val : Continuous val :=
  continuous_subtype_val (p := fun x : Quaternion ℝ => x ∈ Metric.sphere (0 : Quaternion ℝ) 1)

theorem norm_val (g : S3) : ‖val g‖ = 1 := by
  have := g.2
  simpa [val] using this
end S3

/-- SU(2) as the unit quaternions, `tr g = 2 Re g`; `U_{n-1}` is the Chebyshev polynomial of the second
kind and `χ_n(g) = U_{n-1}(tr g / 2)`; `p_t = Σ_{n ≥ 1} n exp(-t(n²-1)/8) χ_n`. -/
noncomputable def SU2 : Gauge S3 where
  p t g := ∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-t * (((n : ℝ) + 1) ^ 2 - 1) / 8) *
    (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval ((S3.val g).re)
  f g := 2 - 2 * (S3.val g).re

/-! ## Facts about the plaquette potential (proved) and about the heat kernel (stated) -/

section Facts
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- `0 ≤ v ≤ 4` and `v` continuous. -/
structure PlaqFacts (D : Gauge G) : Prop where
  cont : Continuous D.f
  nonneg : ∀ g, 0 ≤ D.f g
  le_four : ∀ g, D.f g ≤ 4

/-- The facts the proof uses about the heat kernel (kernel facts). They are **not proved yet**. -/
structure KernelFacts (D : Gauge G) : Prop where
  cont : ContinuousOn (fun q : ℝ × G => D.p q.1 q.2) (Ioi 0 ×ˢ univ)
  symm : ∀ t g, D.p t g⁻¹ = D.p t g
  conj : ∀ t g h, D.p t (h * g * h⁻¹) = D.p t g
  pos : ∀ t, 0 < t → ∀ g, 0 < D.p t g
  mass : ∀ t, 0 < t → ∫ g, D.p t g ∂(haarP G) = 1
  semigroup : ∀ s t, 0 < s → 0 < t → ∀ g, ∫ h, D.p s h * D.p t (h⁻¹ * g) ∂(haarP G) = D.p (s + t) g

end Facts

theorem U1_plaq : PlaqFacts U1 where
  cont := by unfold U1; fun_prop
  nonneg := fun z => by
    have := Complex.abs_re_le_norm (z : ℂ)
    have h1 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    have := abs_le.1 (h1 ▸ this)
    simp only [U1]; linarith
  le_four := fun z => by
    have := Complex.abs_re_le_norm (z : ℂ)
    have h1 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    have := abs_le.1 (h1 ▸ this)
    simp only [U1]; linarith

theorem SU2_re_bound (g : S3) : |(S3.val g).re| ≤ 1 := by
  have h1 := S3.norm_val g
  have h2 := Quaternion.normSq_eq_norm_mul_self (S3.val g)
  rw [h1] at h2
  have h3 : (S3.val g).re * (S3.val g).re ≤ 1 := by
    have : Quaternion.normSq (S3.val g) = (S3.val g).re * (S3.val g).re +
        (S3.val g).imI * (S3.val g).imI + (S3.val g).imJ * (S3.val g).imJ +
        (S3.val g).imK * (S3.val g).imK := by
      simp [Quaternion.normSq_def']; ring
    nlinarith [mul_self_nonneg (S3.val g).imI, mul_self_nonneg (S3.val g).imJ,
      mul_self_nonneg (S3.val g).imK]
  exact abs_le_one_iff_mul_self_le_one.2 h3

theorem SU2_plaq : PlaqFacts SU2 where
  cont := by
    unfold SU2
    exact continuous_const.sub (continuous_const.mul (Quaternion.continuous_re.comp S3.continuous_val))
  nonneg := fun g => by have := abs_le.1 (SU2_re_bound g); simp only [SU2]; linarith
  le_four := fun g => by have := abs_le.1 (SU2_re_bound g); simp only [SU2]; linarith

/-! ## From bounds on Z to hypothesis (b) of `assembly` -/

/-- The two-sided bounds, for `T` in a compact interval of `(0, ∞)`:
`exp(-4 λ T L²) m^{2L²} ≤ Z(λ, L, T) ≤ M^{2L²}`. Stated, not proved, for the concrete `Z`. -/
def ZBounds (Z : ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ T₁ T₂ : ℝ, 0 < T₁ → T₁ ≤ T₂ → ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
    ∀ lam : ℝ, 0 ≤ lam → ∀ T ∈ Icc T₁ T₂,
      Real.exp (-4 * lam * T * (L : ℝ) ^ 2) * m ^ (2 * L ^ 2) ≤ Z lam L T ∧ Z lam L T ≤ M ^ (2 * L ^ 2)

theorem logZ_bdd {Z : ℝ → ℕ → ℝ → ℝ} (hZ : ZBounds Z) {L : ℕ} (hL : 0 < L) {T₁ T₂ : ℝ}
    (h1 : 0 < T₁) (h12 : T₁ ≤ T₂) (Λ : ℝ) :
    ∃ K : ℝ, ∀ lam ∈ Icc (0 : ℝ) Λ, ∀ T ∈ Icc T₁ T₂, |Real.log (Z lam L T)| ≤ K := by
  obtain ⟨m, M, hm, hM, hb⟩ := hZ L hL T₁ T₂ h1 h12
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  refine ⟨4 * |Λ| * T₂ * (L : ℝ) ^ 2 + 2 * (L : ℝ) ^ 2 * (|Real.log m| + |Real.log M|), ?_⟩
  intro lam hlam T hT
  obtain ⟨hl0, hlΛ⟩ := hlam
  obtain ⟨hlo, hhi⟩ := hb lam hl0 T hT
  have hT0 : 0 < T := h1.trans_le hT.1
  have hpos : 0 < Real.exp (-4 * lam * T * (L : ℝ) ^ 2) * m ^ (2 * L ^ 2) := by positivity
  have hZpos : 0 < Z lam L T := hpos.trans_le hlo
  have hup : Real.log (Z lam L T) ≤ 2 * (L : ℝ) ^ 2 * Real.log M := by
    calc Real.log (Z lam L T) ≤ Real.log (M ^ (2 * L ^ 2)) := Real.log_le_log hZpos hhi
      _ = 2 * (L : ℝ) ^ 2 * Real.log M := by rw [Real.log_pow]; push_cast; ring
  have hdown : -4 * lam * T * (L : ℝ) ^ 2 + 2 * (L : ℝ) ^ 2 * Real.log m ≤ Real.log (Z lam L T) := by
    calc -4 * lam * T * (L : ℝ) ^ 2 + 2 * (L : ℝ) ^ 2 * Real.log m
        = Real.log (Real.exp (-4 * lam * T * (L : ℝ) ^ 2) * m ^ (2 * L ^ 2)) := by
          rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
          push_cast; ring
      _ ≤ Real.log (Z lam L T) := Real.log_le_log hpos hlo
  have hlamT : lam * T ≤ |Λ| * T₂ := by
    have : lam ≤ |Λ| := hlΛ.trans (le_abs_self _)
    exact mul_le_mul this hT.2 hT0.le (abs_nonneg _)
  have h4 : 4 * (lam * T) * (L : ℝ) ^ 2 ≤ 4 * (|Λ| * T₂) * (L : ℝ) ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hL2.le
    linarith
  have h5 := le_abs_self (Real.log M)
  have h6 := neg_abs_le (Real.log m)
  rw [abs_le]
  constructor
  · nlinarith [abs_nonneg (Real.log m), abs_nonneg (Real.log M), mul_nonneg hL2.le (abs_nonneg (Real.log m)),
      mul_nonneg hL2.le (abs_nonneg (Real.log M)), mul_le_mul_of_nonneg_left h6 hL2.le]
  · nlinarith [abs_nonneg (Real.log m), abs_nonneg (Real.log M), mul_nonneg hL2.le (abs_nonneg (Real.log m)),
      mul_nonneg hL2.le (abs_nonneg (Real.log M)), mul_le_mul_of_nonneg_left h5 hL2.le,
      mul_nonneg (mul_nonneg (abs_nonneg Λ) (h1.trans_le h12).le) hL2.le]

theorem Delta_bdd {Z : ℝ → ℕ → ℝ → ℝ} (hZ : ZBounds Z) {L0 : ℕ} (hL0 : 0 < L0) (j : ℕ) {T₁ T₂ : ℝ}
    (h1 : 0 < T₁) (h12 : T₁ ≤ T₂) :
    ∃ B : ℝ, ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ T ∈ Icc T₁ T₂, |Delta Z l0 T L0 j| ≤ B := by
  have hL1 : 0 < 2 ^ j * L0 := by positivity
  have hL2 : 0 < 2 * (2 ^ j * L0) := by positivity
  obtain ⟨K₁, hK₁⟩ := logZ_bdd hZ hL1 h1 h12 (4 ^ j * 4)
  obtain ⟨K₂, hK₂⟩ := logZ_bdd hZ hL2 (show 0 < 2 * T₁ by linarith) (show 2 * T₁ ≤ 2 * T₂ by linarith)
    (4 ^ j * 4)
  refine ⟨8 * K₁ + K₂, fun l0 hl0 T hT => ?_⟩
  have hlam : lam l0 j ∈ Icc (0 : ℝ) (4 ^ j * 4) := by
    unfold lam
    exact ⟨by have := hl0.1; positivity, mul_le_mul_of_nonneg_left hl0.2 (by positivity)⟩
  have hT2 : 2 * T ∈ Icc (2 * T₁) (2 * T₂) := ⟨by linarith [hT.1], by linarith [hT.2]⟩
  have a1 := hK₁ _ hlam T hT
  have a2 := hK₂ _ hlam _ hT2
  unfold Delta
  calc |8 * Real.log (Z (lam l0 j) (2 ^ j * L0) T) - Real.log (Z (lam l0 j) (2 * (2 ^ j * L0)) (2 * T))|
      ≤ |8 * Real.log (Z (lam l0 j) (2 ^ j * L0) T)| + |Real.log (Z (lam l0 j) (2 * (2 ^ j * L0)) (2 * T))| :=
        abs_sub _ _
    _ ≤ 8 * K₁ + K₂ := by
        rw [abs_mul]
        norm_num
        linarith

theorem sqrt_range {l0 : ℝ} (h : l0 ∈ Icc (1 : ℝ) 4) : 1 ≤ √l0 ∧ √l0 ≤ 2 := by
  constructor
  · calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √l0 := Real.sqrt_le_sqrt h.1
  · calc √l0 ≤ √4 := Real.sqrt_le_sqrt h.2
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Hypothesis (b) of `assembly` follows from `ZBounds`.** -/
theorem partB {Z : ℝ → ℕ → ℝ → ℝ} (hZ : ZBounds Z) {c : ℝ} (hc : 0 < c) {L0 M0 : ℕ} (hL0 : 0 < L0)
    (hM0 : 0 < M0) (j : ℕ) : ∃ B : ℝ, ∀ l0 ∈ Icc (1 : ℝ) 4,
      |Delta Z l0 (M0 * c / Real.sqrt l0) L0 (j + 1) - Delta Z l0 (M0 * c / Real.sqrt l0) L0 j| ≤ B := by
  have hMc : 0 < (M0 : ℝ) * c := by positivity
  have h1 : 0 < (M0 : ℝ) * c / 2 := by positivity
  have h12 : (M0 : ℝ) * c / 2 ≤ M0 * c := by linarith
  obtain ⟨B₁, hB₁⟩ := Delta_bdd hZ hL0 (j + 1) h1 h12
  obtain ⟨B₀, hB₀⟩ := Delta_bdd hZ hL0 j h1 h12
  refine ⟨B₁ + B₀, fun l0 hl0 => ?_⟩
  obtain ⟨hs1, hs2⟩ := sqrt_range hl0
  have hs0 : 0 < √l0 := by linarith
  have hT : (M0 : ℝ) * c / √l0 ∈ Icc ((M0 : ℝ) * c / 2) (M0 * c) :=
    ⟨by rw [div_le_div_iff₀ (by norm_num) hs0]; nlinarith,
     by rw [div_le_iff₀ hs0]; nlinarith⟩
  have a1 := hB₁ l0 hl0 _ hT
  have a0 := hB₀ l0 hl0 _ hT
  calc _ ≤ |Delta Z l0 (M0 * c / √l0) L0 (j + 1)| + |Delta Z l0 (M0 * c / √l0) L0 j| := abs_sub _ _
    _ ≤ B₁ + B₀ := add_le_add a1 a0

/-- Part H, as the interface fixed in `assembly`: for large `j`, `log Z_j(T_s) - log Z_{j+1}(T_s)`
is `G` (resp. `8 G`) up to `C₁ 2^{-θ j}`, with `G` depending on `j`, `λ₀`, `c`, `L₀`, `M₀`,
and `θ`, `C₁`, `j₀` uniform in `λ₀ ∈ [1,4]`. -/
def PartH (Z : ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∃ c0 > 0, ∀ c ∈ Set.Icc (c0 / 8) (c0 / 2),
    ∀ L0 M0 : ℕ, 0 < L0 → 0 < M0 → Even L0 → Even M0 →
      ∃ θ C₁ : ℝ, 0 < θ ∧ ∃ j₀ : ℕ,
        ∀ l0 ∈ Set.Icc (1 : ℝ) 4, ∀ j : ℕ, j₀ ≤ j → ∃ G : ℝ,
          |(logZ Z 1 l0 (M0 * c / Real.sqrt l0) L0 j - logZ Z 1 l0 (M0 * c / Real.sqrt l0) L0 (j + 1)) - G|
              ≤ C₁ * (2 : ℝ) ^ (-(θ * j)) ∧
          |(logZ Z 2 l0 (M0 * c / Real.sqrt l0) L0 j - logZ Z 2 l0 (M0 * c / Real.sqrt l0) L0 (j + 1))
              - 8 * G| ≤ C₁ * (2 : ℝ) ^ (-(θ * j))

/-- Part H and the bounds on `Z` give Theorem UV; hypothesis (b) is no longer needed. -/
theorem TheoremUV_of_partH {Z : ℝ → ℕ → ℝ → ℝ} (hb : ZBounds Z) (hH : PartH Z) : TheoremUV Z := by
  obtain ⟨c0, hc0, hH⟩ := hH
  refine assembly Z ⟨c0, hc0, fun c hc L0 M0 hL hM hLe hMe => ?_⟩
  obtain ⟨θ, C₁, hθ, j₀, hlate⟩ := hH c hc L0 M0 hL hM hLe hMe
  exact ⟨θ, C₁, hθ, j₀, hlate, fun j => partB hb (lt_of_lt_of_le (by positivity) hc.1) hL hM j⟩

/-! ## `PartH` is equivalent to Theorem UV; the real hypothesis is `PartH'` -/

/-- **Warning.** `PartH` is *equivalent* to Theorem UV for large `j`: take `G` to be the first difference.
Assuming it assumes the theorem. It is kept for the proof of `PartH' → PartH` only. -/
theorem partH_of_theoremUV {Z : ℝ → ℕ → ℝ → ℝ} (h : TheoremUV Z) : PartH Z := by
  obtain ⟨c0, hc0, h⟩ := h
  refine ⟨c0, hc0, fun c hc L0 M0 hL hM hLe hMe => ?_⟩
  obtain ⟨C, θ, hθ, hC⟩ := h c hc L0 M0 hL hM hLe hMe
  refine ⟨θ, |C|, hθ, 0, fun l0 hl0 j _ => ?_⟩
  have hpos : 0 < (2 : ℝ) ^ (-(θ * j)) := Real.rpow_pos_of_pos two_pos _
  refine ⟨logZ Z 1 l0 (M0 * c / Real.sqrt l0) L0 j - logZ Z 1 l0 (M0 * c / Real.sqrt l0) L0 (j + 1), ?_, ?_⟩
  · simp only [sub_self, abs_zero]
    exact mul_nonneg (abs_nonneg _) hpos.le
  · have h1 := hC l0 hl0 j
    have h2 := Delta_diff Z l0 (M0 * c / Real.sqrt l0) L0 j
    have h3 : |logZ Z 2 l0 (M0 * c / √l0) L0 j - logZ Z 2 l0 (M0 * c / √l0) L0 (j + 1) -
        8 * (logZ Z 1 l0 (M0 * c / √l0) L0 j - logZ Z 1 l0 (M0 * c / √l0) L0 (j + 1))| =
        |Delta Z l0 (M0 * c / √l0) L0 (j + 1) - Delta Z l0 (M0 * c / √l0) L0 j| := by
      congr 1
      linarith [h2]
    rw [h3]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hpos.le)

/-- Extensivity with a constant that does not see the torus (the real content of Part H):
`γ` depends on `λ₀` and `j` only. -/
def PartH' (Z : ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∃ c0 > 0, ∀ c ∈ Set.Icc (c0 / 8) (c0 / 2), ∃ γ : ℝ → ℕ → ℝ,
    ∀ L0 M0 : ℕ, 0 < L0 → 0 < M0 → Even L0 → Even M0 →
      ∃ θ C₁ : ℝ, 0 < θ ∧ ∃ j₀ : ℕ, ∀ l0 ∈ Set.Icc (1 : ℝ) 4, ∀ j : ℕ, j₀ ≤ j →
        |(logZ Z 1 l0 (M0 * c / Real.sqrt l0) L0 j
            - logZ Z 1 l0 (M0 * c / Real.sqrt l0) L0 (j + 1))
          - γ l0 j * ((L0 : ℝ) ^ 2 * M0)| ≤ C₁ * (2 : ℝ) ^ (-(θ * j))

theorem logZ_two (Z : ℝ → ℕ → ℝ → ℝ) (l0 T : ℝ) (L0 j : ℕ) :
    logZ Z 2 l0 T L0 j = logZ Z 1 l0 (2 * T) (2 * L0) j := by
  unfold logZ
  have : (2 : ℕ) * (2 ^ j * L0) = 1 * (2 ^ j * (2 * L0)) := by ring
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, this]

theorem rpow_mono_aux {θ θ₁ C : ℝ} {j : ℕ} (h : θ ≤ θ₁) (_hj : (0 : ℝ) ≤ j) :
    C * (2 : ℝ) ^ (-(θ₁ * j)) ≤ |C| * (2 : ℝ) ^ (-(θ * j)) := by
  have h1 : (2 : ℝ) ^ (-(θ₁ * j)) ≤ (2 : ℝ) ^ (-(θ * j)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have h2 : 0 < (2 : ℝ) ^ (-(θ₁ * j)) := Real.rpow_pos_of_pos two_pos _
  calc C * (2 : ℝ) ^ (-(θ₁ * j)) ≤ |C| * (2 : ℝ) ^ (-(θ₁ * j)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) h2.le
    _ ≤ |C| * (2 : ℝ) ^ (-(θ * j)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)

/-- `PartH'` gives `PartH`: apply it to `(L₀, M₀)` and `(2L₀, 2M₀)`; `T₂` for the first is `T₁` for the
second, and `(2L₀)² · 2M₀ = 8 L₀² M₀`. -/
theorem partH_of_partH' {Z : ℝ → ℕ → ℝ → ℝ} (h : PartH' Z) : PartH Z := by
  obtain ⟨c0, hc0, h⟩ := h
  refine ⟨c0, hc0, fun c hc L0 M0 hL hM hLe hMe => ?_⟩
  obtain ⟨γ, hγ⟩ := h c hc
  obtain ⟨θ₁, C₁, hθ₁, j₁, h1⟩ := hγ L0 M0 hL hM hLe hMe
  obtain ⟨θ₂, C₂, hθ₂, j₂, h2⟩ := hγ (2 * L0) (2 * M0) (by omega) (by omega) (even_two_mul L0)
    (even_two_mul M0)
  refine ⟨min θ₁ θ₂, |C₁| + |C₂|, lt_min hθ₁ hθ₂, max j₁ j₂, fun l0 hl0 j hj => ?_⟩
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj1 : j₁ ≤ j := (le_max_left _ _).trans hj
  have hj2 : j₂ ≤ j := (le_max_right _ _).trans hj
  have hpos : 0 < (2 : ℝ) ^ (-(min θ₁ θ₂ * j)) := Real.rpow_pos_of_pos two_pos _
  refine ⟨γ l0 j * ((L0 : ℝ) ^ 2 * M0), ?_, ?_⟩
  · have := (h1 l0 hl0 j hj1).trans (rpow_mono_aux (min_le_left θ₁ θ₂) hj0)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
    linarith [abs_nonneg C₂]
  · have e1 := h2 l0 hl0 j hj2
    have eT : ((2 * M0 : ℕ) : ℝ) * c / √l0 = 2 * ((M0 : ℝ) * c / √l0) := by push_cast; ring
    rw [eT] at e1
    have e2 : logZ Z 1 l0 (2 * ((M0 : ℝ) * c / √l0)) (2 * L0) j =
        logZ Z 2 l0 ((M0 : ℝ) * c / √l0) L0 j := (logZ_two Z l0 _ L0 j).symm
    have e3 : logZ Z 1 l0 (2 * ((M0 : ℝ) * c / √l0)) (2 * L0) (j + 1) =
        logZ Z 2 l0 ((M0 : ℝ) * c / √l0) L0 (j + 1) := (logZ_two Z l0 _ L0 (j + 1)).symm
    rw [e2, e3] at e1
    have e4 : γ l0 j * (((2 * L0 : ℕ) : ℝ) ^ 2 * ((2 * M0 : ℕ) : ℝ)) = 8 * (γ l0 j * ((L0 : ℝ) ^ 2 * M0)) := by
      push_cast; ring
    rw [e4] at e1
    have := e1.trans (rpow_mono_aux (min_le_right θ₁ θ₂) hj0)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hpos.le)
    linarith [abs_nonneg C₁]

/-- `PartH'` is satisfiable: `Z = 1`, `γ = 0`. -/
theorem partH'_nonvacuous : PartH' (fun _ _ _ => (1 : ℝ)) :=
  ⟨1, one_pos, fun _ _ => ⟨fun _ _ => 0, fun _ _ _ _ _ _ => ⟨1, 0, one_pos, 0,
    fun _ _ _ _ => by simp [logZ]⟩⟩⟩

/-- Theorem UV from the bounds on `Z` and `PartH'`. -/
theorem TheoremUV_of_partH' {Z : ℝ → ℕ → ℝ → ℝ} (hb : ZBounds Z) (hH : PartH' Z) : TheoremUV Z :=
  TheoremUV_of_partH hb (partH_of_partH' hH)

/-- Theorem UV for the concrete `Z` of Section 3.2, `G = U(1)`. The hypotheses are exactly what is not
proved yet: the bounds on `Z` and `PartH'` (extensivity with a constant that does not see the torus; this is the whole analytic content of the proof). -/
theorem TheoremUV_U1 (hb : ZBounds (Zfun U1)) (hH : PartH' (Zfun U1)) : TheoremUV (Zfun U1) :=
  TheoremUV_of_partH' hb hH

/-- The same for `G = SU(2)`. -/
theorem TheoremUV_SU2 (hb : ZBounds (Zfun SU2)) (hH : PartH' (Zfun SU2)) : TheoremUV (Zfun SU2) :=
  TheoremUV_of_partH' hb hH

/-! ## The hypotheses are satisfiable, and one sanity statement -/

/-- `KernelFacts` is not contradictory: the constant kernel `p = 1` satisfies it on any compact group. -/
theorem kernelFacts_nonvacuous {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    (f : G → ℝ) :
    KernelFacts (⟨fun _ _ => 1, f⟩ : Gauge G) where
  cont := continuousOn_const
  symm := fun _ _ => rfl
  conj := fun _ _ _ => rfl
  pos := fun _ _ _ => one_pos
  mass := fun _ _ => by simp
  semigroup := fun _ _ _ _ _ => by simp

/-- `ZBounds` is satisfiable: `Z = 1`. -/
theorem zBounds_nonvacuous : ZBounds (fun _ _ _ => (1 : ℝ)) := fun L _ _ _ _ _ =>
  ⟨1, 1, one_pos, one_pos, fun lam hlam T hT => by
    have h1 : Real.exp (-4 * lam * T * (L : ℝ) ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := hT.1; have : (0 : ℝ) < T := lt_of_lt_of_le ‹_› hT.1
      have : 0 ≤ lam * T * (L : ℝ) ^ 2 := by positivity
      linarith
    simp only [one_pow, mul_one]
    exact ⟨h1, le_rfl⟩⟩

/-- Sanity statement (item 6): at `λ = 0`, `Z_{2^n}` does not depend on `n`. It follows from the semigroup
identity of `KernelFacts`; **not proved yet**. -/
def ZmLambdaZero {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] (D : Gauge G) : Prop :=
  ∀ (T : ℝ) (L : ℕ) [NeZero L] (n : ℕ), 0 < T → Zm D 0 T L (2 ^ n) = Zm D 0 T L (2 ^ (n + 1))

end UVLean

#print axioms UVLean.kernelFacts_nonvacuous
#print axioms UVLean.zBounds_nonvacuous
#print axioms UVLean.U1_plaq
#print axioms UVLean.SU2_plaq
#print axioms UVLean.logZ_bdd
#print axioms UVLean.partB
#print axioms UVLean.TheoremUV_of_partH
#print axioms UVLean.partH_of_theoremUV
#print axioms UVLean.partH_of_partH'
#print axioms UVLean.partH'_nonvacuous
#print axioms UVLean.TheoremUV_U1
#print axioms UVLean.TheoremUV_SU2
