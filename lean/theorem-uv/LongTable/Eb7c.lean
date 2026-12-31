/- Job Eb7, part 3: 7b, the local term is close to its value at the flat field. No `sorry`. -/
import LongTable.Eb7b

open Finset Filter Topology UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 MeasureTheory UVLean.Cluster
  UVLean.Signed
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp

theorem grp_U1 : GrpOK lieU1 where
  mul a b := by
    show ‖((a * b : Circle) : ℂ) - 1‖ ≤ ‖(a : ℂ) - 1‖ + ‖(b : ℂ) - 1‖
    have e : ((a * b : Circle) : ℂ) - 1 = (a : ℂ) * ((b : ℂ) - 1) + ((a : ℂ) - 1) := by
      rw [Circle.coe_mul]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Circle.norm_coe, one_mul, add_comm]
  ad := u1_Ad_near
  logc g h := by
    have e : h * g * h⁻¹ = g := by rw [mul_comm h g, mul_assoc, mul_inv_cancel, mul_one]
    rw [e]; rfl
  exp y := (u1_chord_le_dist _).trans (u1_dist_expo_le y)

theorem grp_SU2 : GrpOK lieSU2 where
  mul a b := by
    show ‖S3.val (a * b) - 1‖ ≤ ‖S3.val a - 1‖ + ‖S3.val b - 1‖
    have e : S3.val (a * b) - 1 = S3.val a * (S3.val b - 1) + (S3.val a - 1) := by
      rw [show S3.val (a * b) = S3.val a * S3.val b from rfl]; noncomm_ring
    have n : ‖S3.val a‖ = 1 := S3.norm_val a
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, n, one_mul, add_comm]
  ad := su2_Ad_near
  logc g h := Subtype.ext (LieSU2.logq_conj h g)
  exp y := lieEst3_SU2.dist_expo_le y

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G} {d : G → ℝ} {D0 : ℕ}
variable {L : ℕ} [NeZero L]

/-- expectations under the bridges, lower integral -/
theorem lint_PB (hK : KernelFacts D) {j : ℕ} {δ τ : ℝ} (hδ : 0 < δ)
    (hτ : τ = (j + 1 : ℕ) * δ) (g : (Link L → (Fin j → G)) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂(PB D δ τ j L)
      = ∫⁻ u, g (fun e i => u i e) * ENNReal.ofReal (dens D δ τ u)
          ∂(Measure.pi fun _ : Fin j => μL L G) := by
  have hflip : Measurable (fun u : Fin j → (Link L → G) => fun (e : Link L) (i : Fin j) => u i e) :=
    measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun i =>
      (measurable_pi_apply e).comp (measurable_pi_apply i)
  have hd := meas_dens (L := L) hK hδ (τ := τ) (j := j)
  rw [← map_dens hK hδ hτ, lintegral_map hg hflip,
    lintegral_withDensity_eq_lintegral_mul _ hd.ennreal_ofReal
      (g := fun u => g (fun e i => u i e)) (hg.comp hflip)]
  exact lintegral_congr fun u => mul_comm _ _

theorem meas_yF4 {j : ℕ} (i : ℕ) (e : Link L) :
    Measurable fun x : Link L → (Fin j → G) => ‖yF Lg (swapU x) i e‖ ^ 4 := by
  refine Measurable.pow_const (Measurable.norm ?_) 4
  exact Lg.Log_meas.comp ((measurable_pi_apply e).comp ((meas_uext i).comp meas_swapU))

/-- the flat step -/
def flat (s : Step G L) : Step G L := { s with U := fun _ => 1, U' := fun _ => 1 }

theorem V_nn (s : Step G L) (hτ : 0 < s.τ) (u : Fin s.j → (Link L → G)) (p : Sites L) :
    0 ≤ s.V Lg u p := by
  unfold Step.V Step.κ Sp QuadBound.wt
  refine mul_nonneg (div_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) hτ.le)
    (mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)))
  split_ifs <;> norm_num

theorem Fu_abs (s : Step G L) (hτ : 0 < s.τ) (q : Sites L) (x : Link L → (Fin s.j → G)) :
    |Fu s Lg q x| ≤ 1 := by
  unfold Fu Step.fU
  have h1 : Real.exp (-s.V Lg (swapU x) q) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (V_nn s hτ _ q))
  have h2 := Real.exp_pos (-s.V Lg (swapU x) q)
  rw [abs_le]; constructor <;> linarith

/-- the transported curl differs from the flat one by the size of the links -/
theorem curl_flat (H : GrpOK Lg) (U : Link L → G) (y : EE L L Lg.𝔤) (p : Sites L) {t : ℝ}
    (hU : ∀ l ∈ linksOf (a := L) (b := L) p, Lg.dist1 (U l) ≤ t) :
    ‖curlU Lg U y p - curlU Lg (fun _ => 1) y p‖
        ≤ 6 * t * (‖y (p, 0)‖ + ‖y (p + e0, 1)‖ + ‖y (p + e1, 0)‖ + ‖y (p, 1)‖)
      ∧ ‖curlU Lg U y p‖ ≤ ‖y (p, 0)‖ + ‖y (p + e0, 1)‖ + ‖y (p + e1, 0)‖ + ‖y (p, 1)‖
      ∧ ‖curlU Lg (fun _ => 1) y p‖
          ≤ ‖y (p, 0)‖ + ‖y (p + e0, 1)‖ + ‖y (p + e1, 0)‖ + ‖y (p, 1)‖ := by
  have h1 := hU (p, 0) (by simp [linksOf])
  have h2 := hU (p + e0, 1) (by simp [linksOf])
  have h3 := hU (p + e1, 0) (by simp [linksOf])
  have t0 : 0 ≤ t := (Lg.dist1_nonneg _).trans h1
  have tri : ∀ a b c d : Lg.𝔤, ‖a + b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d =>
    (norm_sub_le _ _).trans (by
      have := norm_sub_le (a + b) c
      have := norm_add_le a b
      linarith)
  have cur : ∀ V : Link L → G, curlU Lg V y p
      = Lg.Ad (V (p, 0)) (y (p, 0)) + Lg.Ad (V (p, 0) * V (p + e0, 1)) (y (p + e0, 1))
        - Lg.Ad (V (p, 0) * V (p + e0, 1)) (y (p + e1, 0))
        - Lg.Ad (V (p, 0) * V (p + e0, 1) * (V (p + e1, 0))⁻¹) (y (p, 1)) := fun V => rfl
  have d1 : Lg.dist1 (U (p, 0)) ≤ 3 * t := by linarith
  have d2 : Lg.dist1 (U (p, 0) * U (p + e0, 1)) ≤ 3 * t := by
    have := H.mul (U (p, 0)) (U (p + e0, 1)); linarith
  have d3 : Lg.dist1 (U (p, 0) * U (p + e0, 1) * (U (p + e1, 0))⁻¹) ≤ 3 * t := by
    have h := H.mul (U (p, 0) * U (p + e0, 1)) (U (p + e1, 0))⁻¹
    have := H.mul (U (p, 0)) (U (p + e0, 1))
    rw [Lg.dist1_inv] at h; linarith
  have ad : ∀ (g : G) (v : Lg.𝔤), Lg.dist1 g ≤ 3 * t → ‖Lg.Ad g v - v‖ ≤ 6 * t * ‖v‖ := by
    intro g v hg
    refine (H.ad g v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have one : ∀ v : Lg.𝔤, Lg.Ad 1 v = v := fun v => by rw [map_one]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [cur U, cur fun _ => 1]
    simp only [mul_one, inv_one, one]
    have e : ∀ a b c d a' b' c' d' : Lg.𝔤, a + b - c - d - (a' + b' - c' - d')
        = (a - a') + (b - b') - (c - c') - (d - d') := fun a b c d a' b' c' d' => by abel
    rw [e]
    refine (tri _ _ _ _).trans ?_
    have := ad _ (y (p, 0)) d1
    have := ad _ (y (p + e0, 1)) d2
    have := ad _ (y (p + e1, 0)) d2
    have := ad _ (y (p, 1)) d3
    linarith
  · rw [cur U]
    refine (tri _ _ _ _).trans ?_
    simp only [LinearIsometryEquiv.norm_map]
    exact le_rfl
  · rw [cur fun _ => 1]
    refine (tri _ _ _ _).trans ?_
    simp only [LinearIsometryEquiv.norm_map]
    exact le_rfl

/-- the four squared lengths of the plaquette `p` -/
noncomputable def Zq (Lg : LieData G) {j : ℕ} (p : Sites L) (x : Link L → (Fin j → G)) (i : ℕ) : ℝ :=
  ‖yF Lg (swapU x) i (p, 0)‖ ^ 4 + ‖yF Lg (swapU x) i (p + e0, 1)‖ ^ 4
    + ‖yF Lg (swapU x) i (p + e1, 0)‖ ^ 4 + ‖yF Lg (swapU x) i (p, 1)‖ ^ 4

theorem sq4 (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :=
  four_sq a b c d

/-- pointwise bound for `f^U − f^1` -/
theorem Fu_diff (H : GrpOK Lg) (s : Step G L) (hτ : 0 < s.τ) (p : Sites L) {t : ℝ} (t0 : 0 ≤ t)
    (hU : ∀ l ∈ linksOf (a := L) (b := L) p, Lg.dist1 (s.U l) ≤ t) (x : Link L → (Fin s.j → G)) :
    (Fu s Lg p x - Fu (flat s) Lg p x) ^ 2
      ≤ (48 * s.κ Lg * t / s.τ) ^ 2
        * (4 / (s.S : ℝ) * ∑ i ∈ Ico 1 s.S, Zq Lg p x i) := by
  have hκ0 : 0 ≤ s.κ Lg := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS : (0 : ℝ) < (s.S : ℝ) := by unfold Step.S; positivity
  set Z : ℕ → ℝ := fun i => ‖yF Lg (swapU x) i (p, 0)‖ ^ 2 + ‖yF Lg (swapU x) i (p + e0, 1)‖ ^ 2
    + ‖yF Lg (swapU x) i (p + e1, 0)‖ ^ 2 + ‖yF Lg (swapU x) i (p, 1)‖ ^ 2 with hZ
  have Z0 : ∀ i, 0 ≤ Z i := fun i => by rw [hZ]; positivity
  have y0 : ∀ e, yF Lg (swapU x) 0 e = 0 := fun e => by
    show Lg.Log (1 : G) = 0
    exact Lg.Log_one
  have yS : ∀ e, yF Lg (swapU x) s.S e = 0 := fun e => by
    show Lg.Log (uext (swapU x) (s.j + 1) e) = 0
    have : uext (swapU x) (s.j + 1) = (1 : Link L → G) := by
      simp [uext]
    rw [this]; exact Lg.Log_one
  have ZE0 : Z 0 = 0 := by simp [hZ, y0]
  have ZES : Z s.S = 0 := by simp [hZ, yS]
  have sumZ : ∑ i ∈ range (s.S + 1), Z i = ∑ i ∈ Ico 1 s.S, Z i := by
    rw [sum_range_succ, ZES, add_zero]
    have h1 : 1 ≤ s.S := by unfold Step.S; omega
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < s.S), ZE0, zero_add]
  have pt : ∀ i, |‖curlU Lg s.U (yF Lg (swapU x) i) p‖ ^ 2
      - ‖curlU Lg (flat s).U (yF Lg (swapU x) i) p‖ ^ 2| ≤ 48 * t * Z i := by
    intro i
    obtain ⟨h1, h2, h3⟩ := curl_flat H s.U (yF Lg (swapU x) i) p hU
    set A := curlU Lg s.U (yF Lg (swapU x) i) p
    set B := curlU Lg (fun _ => 1) (yF Lg (swapU x) i) p
    change |‖A‖ ^ 2 - ‖B‖ ^ 2| ≤ _
    set Y := ‖yF Lg (swapU x) i (p, 0)‖ + ‖yF Lg (swapU x) i (p + e0, 1)‖
      + ‖yF Lg (swapU x) i (p + e1, 0)‖ + ‖yF Lg (swapU x) i (p, 1)‖ with hY
    have Y0 : 0 ≤ Y := by positivity
    have hYZ : Y ^ 2 ≤ 4 * Z i := sq4 _ _ _ _
    have h4 : |‖A‖ - ‖B‖| ≤ 6 * t * Y := (abs_norm_sub_norm_le A B).trans h1
    have e : ‖A‖ ^ 2 - ‖B‖ ^ 2 = (‖A‖ - ‖B‖) * (‖A‖ + ‖B‖) := by ring
    rw [e, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg A) (norm_nonneg B))]
    have h5 : |‖A‖ - ‖B‖| * (‖A‖ + ‖B‖) ≤ (6 * t * Y) * (2 * Y) :=
      mul_le_mul h4 (by linarith) (by positivity) (by positivity)
    have h6 := mul_le_mul_of_nonneg_left hYZ (by positivity : 0 ≤ 12 * t)
    nlinarith [h5, h6]
  set W : ℝ := 1 / (s.S : ℝ) * ∑ i ∈ Ico 1 s.S, Z i with hW
  have W0 : 0 ≤ W := mul_nonneg (by positivity) (sum_nonneg fun i _ => Z0 i)
  have hV : |s.V Lg (swapU x) p - (flat s).V Lg (swapU x) p| ≤ 48 * s.κ Lg * t / s.τ * W := by
    have e : s.V Lg (swapU x) p - (flat s).V Lg (swapU x) p
        = s.κ Lg / s.τ * (1 / (s.S : ℝ) * ∑ i ∈ range (s.S + 1), QuadBound.wt s.S i *
          (‖curlU Lg s.U (yF Lg (swapU x) i) p‖ ^ 2
            - ‖curlU Lg (flat s).U (yF Lg (swapU x) i) p‖ ^ 2)) := by
      unfold Step.V Sp
      simp only [mul_sub, sum_sub_distrib]
      rfl
    rw [e, abs_mul, abs_of_nonneg (div_nonneg hκ0 hτ.le), abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (s.S : ℝ))]
    have hs : |∑ i ∈ range (s.S + 1), QuadBound.wt s.S i * (‖curlU Lg s.U (yF Lg (swapU x) i) p‖ ^ 2
          - ‖curlU Lg (flat s).U (yF Lg (swapU x) i) p‖ ^ 2)|
        ≤ 48 * t * ∑ i ∈ Ico 1 s.S, Z i := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← sumZ, mul_sum]
      refine sum_le_sum fun i _ => ?_
      have w01 : 0 ≤ QuadBound.wt s.S i ∧ QuadBound.wt s.S i ≤ 1 := by unfold QuadBound.wt; split_ifs <;> norm_num
      rw [abs_mul, abs_of_nonneg w01.1]
      exact (mul_le_mul_of_nonneg_right w01.2 (abs_nonneg _)).trans (by rw [one_mul]; exact pt i)
    calc s.κ Lg / s.τ * (1 / (s.S : ℝ) * _)
        ≤ s.κ Lg / s.τ * (1 / (s.S : ℝ) * (48 * t * ∑ i ∈ Ico 1 s.S, Z i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity))
            (div_nonneg hκ0 hτ.le)
      _ = 48 * s.κ Lg * t / s.τ * W := by rw [hW]; ring
  have hexp : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
      intro a b ha hab
      have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 := Real.add_one_le_exp (-(b - a))
      have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      have h5 : Real.exp (-a) * (1 - Real.exp (-(b - a))) ≤ 1 * (b - a) :=
        mul_le_mul h4 (by linarith)
          (by have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith); linarith)
          zero_le_one
      rw [h2]; linarith
    intro a b ha hb
    rcases le_total a b with h | h
    · exact key a b ha h
    · rw [abs_sub_comm, abs_sub_comm a]; exact key b a hb h
  have hd : |Fu s Lg p x - Fu (flat s) Lg p x| ≤ 48 * s.κ Lg * t / s.τ * W := by
    have e : Fu s Lg p x - Fu (flat s) Lg p x
        = Real.exp (-s.V Lg (swapU x) p) - Real.exp (-(flat s).V Lg (swapU x) p) := by
      unfold Fu Step.fU
      show (Real.exp (-s.V Lg (swapU x) p) - 1) - (Real.exp (-(flat s).V Lg (swapU x) p) - 1) = _
      ring
    rw [e]
    exact (hexp _ _ (V_nn s hτ _ p) (V_nn (flat s) hτ _ p)).trans hV
  have hW2 : W ^ 2 ≤ 4 / (s.S : ℝ) * ∑ i ∈ Ico 1 s.S, Zq Lg p x i := by
    have cs := sq_sum_le_card_mul_sum_sq (s := Ico 1 s.S) (f := Z)
    have hc : ((Ico 1 s.S).card : ℝ) ≤ (s.S : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
    have hZ2 : ∀ i, Z i ^ 2 ≤ 4 * Zq Lg p x i := by
      intro i
      have h := sq4 (‖yF Lg (swapU x) i (p, 0)‖ ^ 2) (‖yF Lg (swapU x) i (p + e0, 1)‖ ^ 2)
        (‖yF Lg (swapU x) i (p + e1, 0)‖ ^ 2) (‖yF Lg (swapU x) i (p, 1)‖ ^ 2)
      simp only [← pow_mul] at h
      exact h
    have h1 : (∑ i ∈ Ico 1 s.S, Z i) ^ 2 ≤ (s.S : ℝ) * (4 * ∑ i ∈ Ico 1 s.S, Zq Lg p x i) := by
      refine cs.trans (mul_le_mul hc ?_ (sum_nonneg fun _ _ => sq_nonneg _) hS.le)
      rw [mul_sum]; exact sum_le_sum fun i _ => hZ2 i
    have e : W ^ 2 = (∑ i ∈ Ico 1 s.S, Z i) ^ 2 / (s.S : ℝ) ^ 2 := by rw [hW]; ring
    rw [e, div_le_iff₀ (pow_pos hS 2)]
    refine h1.trans (le_of_eq ?_)
    field_simp
  have := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs, mul_pow] at this
  exact this.trans (mul_le_mul_of_nonneg_left hW2 (sq_nonneg _))

/-- `‖f^U_p − f^1_p‖_{L²} ≤ C κ t` when the four links of `p` are within `t` of `1` -/
theorem flat_sq (H : GrpOK Lg) (hK : KernelFacts D) (hH : HeatFacts D d D0) (hG : GaussBound D d)
    (hLog : ∀ g, ‖Lg.Log g‖ ≤ d g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (s : Step G L), 0 < s.τ → s.τ ≤ 1 / 4 → 1 ≤ s.j →
      ∀ (p : Sites L) (t : ℝ), 0 ≤ t → (∀ l ∈ linksOf (a := L) (b := L) p, Lg.dist1 (s.U l) ≤ t) →
        Integrable (fun x => (Fu s Lg p x - Fu (flat s) Lg p x) ^ 2) (PB D s.δ s.τ s.j L) ∧
        ∫ x, (Fu s Lg p x - Fu (flat s) Lg p x) ^ 2 ∂(PB D s.δ s.τ s.j L)
          ≤ (C * s.κ Lg * t) ^ 2 := by
  obtain ⟨C4, hC4, h4⟩ := four_mom (Lg := Lg) hK hH hG hLog
  refine ⟨48 * Real.sqrt (16 * C4), by positivity, ?_⟩
  intro L _ s hτ hτ4 hj p t t0 hU
  have hδ : 0 < s.δ := by unfold Step.δ; positivity
  have hτS : s.τ = (s.j + 1 : ℕ) * s.δ := by unfold Step.δ; field_simp
  have := br1_prob hK hδ s.j hτS
  have : IsProbabilityMeasure (PB D s.δ s.τ s.j L) := by unfold PB; infer_instance
  have hκ0 : 0 ≤ s.κ Lg := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hS : (0 : ℝ) < (s.S : ℝ) := by unfold Step.S; positivity
  have hm : Measurable fun x => (Fu s Lg p x - Fu (flat s) Lg p x) ^ 2 :=
    ((meas_Fu (Lg := Lg) s p).sub (meas_Fu (Lg := Lg) (flat s) p)).pow_const 2
  have hi : Integrable (fun x => (Fu s Lg p x - Fu (flat s) Lg p x) ^ 2) (PB D s.δ s.τ s.j L) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 4 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := abs_le.1 (Fu_abs (Lg := Lg) s hτ p x)
    have h2 : |Fu (flat s) Lg p x| ≤ 1 := Fu_abs (Lg := Lg) (flat s) hτ p x
    have h2' := abs_le.1 h2
    nlinarith [h1.1, h1.2, h2'.1, h2'.2]
  refine ⟨hi, ?_⟩
  set A : ℝ := (48 * s.κ Lg * t / s.τ) ^ 2 * (4 / (s.S : ℝ)) with hA
  have A0 : 0 ≤ A := by positivity
  have hZm : ∀ i, Measurable fun x : Link L → (Fin s.j → G) => Zq Lg p x i := fun i =>
    (((meas_yF4 i _).add (meas_yF4 i _)).add (meas_yF4 i _)).add (meas_yF4 i _)
  have Z0 : ∀ (i : ℕ) (x : Link L → (Fin s.j → G)), 0 ≤ Zq Lg p x i := fun i x => by
    unfold Zq; positivity
  have one : ∀ i ∈ Ico 1 s.S, ∫⁻ x, ENNReal.ofReal (Zq Lg p x i) ∂(PB D s.δ s.τ s.j L)
      ≤ ENNReal.ofReal (4 * (C4 * s.τ ^ 2)) := by
    intro i hi'
    obtain ⟨i1, i2⟩ := mem_Ico.1 hi'
    have i3 : i ≤ s.j := by unfold Step.S at i2; omega
    have he4 : ∀ e : Link L, ∫⁻ x, ENNReal.ofReal (‖yF Lg (swapU x) i e‖ ^ 4) ∂(PB D s.δ s.τ s.j L)
        ≤ ENNReal.ofReal (C4 * s.τ ^ 2) := by
      intro e
      rw [lint_PB hK hδ hτS _ (meas_yF4 i e).ennreal_ofReal]
      exact h4 L s.j s.δ s.τ hδ hτS hτ4 hj e i i1 i3
    have hm4 : ∀ e : Link L, Measurable fun x : Link L → (Fin s.j → G) =>
        ENNReal.ofReal (‖yF Lg (swapU x) i e‖ ^ 4) := fun e => (meas_yF4 i e).ennreal_ofReal
    have split : ∀ x : Link L → (Fin s.j → G), ENNReal.ofReal (Zq Lg p x i)
        = ENNReal.ofReal (‖yF Lg (swapU x) i (p, 0)‖ ^ 4)
          + ENNReal.ofReal (‖yF Lg (swapU x) i (p + e0, 1)‖ ^ 4)
          + ENNReal.ofReal (‖yF Lg (swapU x) i (p + e1, 0)‖ ^ 4)
          + ENNReal.ofReal (‖yF Lg (swapU x) i (p, 1)‖ ^ 4) := by
      intro x
      unfold Zq
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
    simp_rw [split]
    rw [lintegral_add_right _ (hm4 _), lintegral_add_right _ (hm4 _),
      lintegral_add_right _ (hm4 _)]
    refine (add_le_add (add_le_add (add_le_add (he4 _) (he4 _)) (he4 _)) (he4 _)).trans (le_of_eq ?_)
    have c0 : 0 ≤ C4 * s.τ ^ 2 := by positivity
    rw [← ENNReal.ofReal_add c0 c0, ← ENNReal.ofReal_add (add_nonneg c0 c0) c0,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg c0 c0) c0) c0]
    congr 1; ring
  have hsum : ∫⁻ x, ENNReal.ofReal ((Fu s Lg p x - Fu (flat s) Lg p x) ^ 2) ∂(PB D s.δ s.τ s.j L)
      ≤ ENNReal.ofReal ((48 * Real.sqrt (16 * C4) * s.κ Lg * t) ^ 2) := by
    have h1 : ∀ x : Link L → (Fin s.j → G),
        ENNReal.ofReal ((Fu s Lg p x - Fu (flat s) Lg p x) ^ 2)
          ≤ ENNReal.ofReal A * ∑ i ∈ Ico 1 s.S, ENNReal.ofReal (Zq Lg p x i) := by
      intro x
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Z0 i x, ← ENNReal.ofReal_mul A0]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (Fu_diff H s hτ p t0 hU x).trans (le_of_eq ?_)
      rw [hA]; ring
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun i _ => (hZm i).ennreal_ofReal]
    refine (mul_le_mul_right (sum_le_sum one) _).trans ?_
    have c0 : 0 ≤ 4 * (C4 * s.τ ^ 2) := by positivity
    rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul A0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hc : ((Ico 1 s.S).card : ℝ) ≤ (s.S : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc c0) A0).trans (le_of_eq ?_)
    have e : Real.sqrt (16 * C4) ^ 2 = 16 * C4 := Real.sq_sqrt (by positivity)
    rw [hA]
    rw [mul_pow, mul_pow, mul_pow, e]
    field_simp
    ring
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hsum

end
end UVLean.Eb
