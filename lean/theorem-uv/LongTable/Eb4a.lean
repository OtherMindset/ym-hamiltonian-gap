/- Job Eb4, part a: the truncated background field — adjoint of the curl, local sup-norm bounds,
   locality and gauge covariance. -/
import LongTable.Eb8b

open Finset UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3
open scoped RealInnerProductSpace

namespace UVLean.Eb
set_option linter.unusedSectionVars false

variable {a b : ℕ} [NeZero a] [NeZero b]

/-! ### neighbourhoods -/

/-- the four links of a plaquette -/
def linksOf (p : Curl2.P a b) : Finset (LinkS a b) :=
  {(p, 0), (p + e0, 1), (p + e1, 0), (p, 1)}

/-- the two plaquettes containing a link -/
def plaqOf (l : LinkS a b) : Finset (Curl2.P a b) :=
  if l.2 = 0 then {l.1, l.1 - e1} else {l.1 - e0, l.1}

/-- the links within `r` plaquettes of `e` -/
def Ball (e : LinkS a b) : ℕ → Finset (LinkS a b)
  | 0 => {e}
  | r + 1 => (Ball e r).biUnion fun l => (plaqOf l).biUnion linksOf

theorem mem_linksOf_plaqOf {l : LinkS a b} {p : Curl2.P a b} (h : p ∈ plaqOf l) : l ∈ linksOf p := by
  obtain ⟨x, μ⟩ := l
  unfold plaqOf at h
  unfold linksOf
  fin_cases μ
  · simp at h
    rcases h with rfl | rfl <;> simp
  · simp at h
    rcases h with rfl | rfl <;> simp

theorem ball_step {e l l' : LinkS a b} {r : ℕ} (hl : l ∈ Ball e r) {p : Curl2.P a b}
    (hp : p ∈ plaqOf l) (hl' : l' ∈ linksOf p) : l' ∈ Ball e (r + 1) := by
  simp only [Ball, mem_biUnion]
  exact ⟨l, hl, p, hp, hl'⟩

theorem plaqOf_nonempty (l : LinkS a b) : (plaqOf l).Nonempty := by
  unfold plaqOf; split_ifs <;> exact insert_nonempty _ _

theorem ball_mono (e : LinkS a b) {r r' : ℕ} (h : r ≤ r') : Ball e r ⊆ Ball e r' := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih =>
    intro l hl
    obtain ⟨p, hp⟩ := plaqOf_nonempty l
    exact ball_step (ih hl) hp (mem_linksOf_plaqOf hp)

/-! ### the curl and its adjoint, pointwise -/

section adj
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (t0 t1 t2 t3 : Curl2.P a b → V ≃ₗᵢ[ℝ] V)

def adjFn (v : FF a b V) : LinkS a b → V := fun l =>
  if l.2 = 0 then (t0 l.1).symm (v l.1) - (t2 (l.1 - e1)).symm (v (l.1 - e1))
  else (t1 (l.1 - e0)).symm (v (l.1 - e0)) - (t3 l.1).symm (v l.1)

theorem Ls_eq (v : FF a b V) :
    Ls (curlL t0 t1 t2 t3) v = WithLp.toLp 2 (adjFn t0 t1 t2 t3 v) := by
  refine ext_inner_right ℝ fun y => ?_
  show ⟪LinearMap.adjoint (curlL t0 t1 t2 t3) v, y⟫ = _
  rw [LinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply,
    Fintype.sum_prod_type (f := fun l : LinkS a b =>
      ⟪(WithLp.toLp 2 (adjFn t0 t1 t2 t3 v) : EE a b V) l, y l⟫)]
  have flip : ∀ (t : V ≃ₗᵢ[ℝ] V) (u w : V), ⟪u, t w⟫ = ⟪t.symm u, w⟫ := by
    intro t u w
    rw [← t.inner_map_map (t.symm u) w, t.apply_symm_apply]
  have sh : ∀ (c : Curl2.P a b) (g : Curl2.P a b → Curl2.P a b → ℝ),
      ∑ z, g z (z + c) = ∑ z, g (z - c) z := by
    intro c g
    refine Fintype.sum_equiv (Equiv.addRight c) _ _ (fun z => ?_)
    simp
  simp only [curlL_apply, inner_sub_right, inner_add_right, flip, Fin.sum_univ_two, adjFn,
    one_ne_zero, if_true, if_false, inner_sub_left, sum_add_distrib, sum_sub_distrib]
  rw [sh e0 (fun z w => ⟪(t1 z).symm (v z), y (w, 1)⟫),
    sh e1 (fun z w => ⟪(t2 z).symm (v z), y (w, 0)⟫)]
  ring

theorem curl_le (y : EE a b V) (p : Curl2.P a b) {B : ℝ} (h : ∀ l ∈ linksOf p, ‖y l‖ ≤ B) :
    ‖curlL t0 t1 t2 t3 y p‖ ≤ 4 * B := by
  have h1 := h (p, 0) (by simp [linksOf])
  have h2 := h (p + e0, 1) (by simp [linksOf])
  have h3 := h (p + e1, 0) (by simp [linksOf])
  have h4 := h (p, 1) (by simp [linksOf])
  rw [curlL_apply]
  have n1 := norm_sub_le (t0 p (y (p, 0)) + t1 p (y (p + e0, 1)) - t2 p (y (p + e1, 0)))
    (t3 p (y (p, 1)))
  have n2 := norm_sub_le (t0 p (y (p, 0)) + t1 p (y (p + e0, 1))) (t2 p (y (p + e1, 0)))
  have n3 := norm_add_le (t0 p (y (p, 0))) (t1 p (y (p + e0, 1)))
  simp only [LinearIsometryEquiv.norm_map] at n1 n2 n3
  linarith

theorem adj_le (v : FF a b V) (l : LinkS a b) {B : ℝ} (h : ∀ p ∈ plaqOf l, ‖v p‖ ≤ B) :
    ‖Ls (curlL t0 t1 t2 t3) v l‖ ≤ 2 * B := by
  rw [Ls_eq]
  show ‖adjFn t0 t1 t2 t3 v l‖ ≤ 2 * B
  unfold adjFn
  unfold plaqOf at h
  split_ifs with h0
  · rw [if_pos h0] at h
    have h1 := h l.1 (by simp)
    have h2 := h (l.1 - e1) (by simp)
    have n := norm_sub_le ((t0 l.1).symm (v l.1)) ((t2 (l.1 - e1)).symm (v (l.1 - e1)))
    simp only [LinearIsometryEquiv.norm_map] at n
    linarith
  · rw [if_neg h0] at h
    have h1 := h (l.1 - e0) (by simp)
    have h2 := h l.1 (by simp)
    have n := norm_sub_le ((t1 (l.1 - e0)).symm (v (l.1 - e0))) ((t3 l.1).symm (v l.1))
    simp only [LinearIsometryEquiv.norm_map] at n
    linarith

end adj

/-! ### `w⁽ⁿ⁾` for the covariant curl -/

section field
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G)

/-- `Φ⁽ʲ⁾_i = F + L(s_i θ + w⁽ʲ⁾_i)` -/
noncomputable def PhiF (U : LinkS a b → G) (S j : ℕ) (κ : ℝ) (θ : EE a b Lg.𝔤) (f : FF a b Lg.𝔤)
    (i : ℕ) : FF a b Lg.𝔤 :=
  f + ((i : ℝ) / S) • curlU Lg U θ + curlU Lg U (wG (curlU Lg U) S j κ θ f i)

/-- `w⁽ʲ⁾` for `L = L_U` -/
noncomputable def wU (U : LinkS a b → G) (S j : ℕ) (κ : ℝ) (θ : EE a b Lg.𝔤) (f : FF a b Lg.𝔤)
    (i : ℕ) : EE a b Lg.𝔤 := wG (curlU Lg U) S j κ θ f i

variable (U : LinkS a b → G) (S : ℕ) (κ : ℝ) (θ : EE a b Lg.𝔤) (f : FF a b Lg.𝔤)

theorem wU_zero (i : ℕ) : wU Lg U S 0 κ θ f i = 0 := wG_zero _ S κ θ f i

theorem wU_succ (j i : ℕ) (hi : i ≤ S) :
    wU Lg U S (j + 1) κ θ f i
      = (-(2 * κ)) • ∑ k ∈ Ioo 0 S, gr S i k • Ls (curlU Lg U) (PhiF Lg U S j κ θ f k) :=
  wG_succ _ S j κ θ f i hi

theorem wU_succ_l (j i : ℕ) (hi : i ≤ S) (l : LinkS a b) :
    wU Lg U S (j + 1) κ θ f i l
      = (-(2 * κ)) • ∑ k ∈ Ioo 0 S, gr S i k • Ls (curlU Lg U) (PhiF Lg U S j κ θ f k) l := by
  rw [wU_succ Lg U S κ θ f j i hi]
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]

/-- the data are bounded by `M` on the links within `n` plaquettes of `e` -/
def Small (e : LinkS a b) (n : ℕ) (M : ℝ) : Prop :=
  ∀ l ∈ Ball e n, ‖θ l‖ ≤ M ∧ ∀ p ∈ plaqOf l, ‖f p‖ ≤ M

variable {e : LinkS a b} {n : ℕ} {M : ℝ}

theorem phi_le (hS : 0 < S) {j r : ℕ} (hsm : Small Lg θ f e n M) (hr : r + 1 ≤ n)
    {B : ℝ} (hw : ∀ l ∈ Ball e (r + 1), ∀ i ≤ S, ‖wU Lg U S j κ θ f i l‖ ≤ B)
    {l : LinkS a b} (hl : l ∈ Ball e r) {p : Curl2.P a b} (hp : p ∈ plaqOf l) (i : ℕ) (hi : i ≤ S) :
    ‖PhiF Lg U S j κ θ f i p‖ ≤ 5 * M + 4 * B := by
  have hf := (hsm l (ball_mono e (by omega) hl)).2 p hp
  have hθ : ‖curlU Lg U θ p‖ ≤ 4 * M :=
    curl_le _ _ _ _ θ p (fun l' hl' => (hsm l' (ball_mono e hr (ball_step hl hp hl'))).1)
  have hw' : ‖curlU Lg U (wG (curlU Lg U) S j κ θ f i) p‖ ≤ 4 * B :=
    curl_le _ _ _ _ _ p (fun l' hl' => hw l' (ball_step hl hp hl') i hi)
  have s1 : ((i : ℝ) / S) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hi) (Nat.cast_nonneg _)
  have s2 : ‖((i : ℝ) / S) • curlU Lg U θ p‖ ≤ 4 * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ 1 * ‖curlU Lg U θ p‖ := mul_le_mul_of_nonneg_right s1 (norm_nonneg _)
      _ ≤ 4 * M := by rw [one_mul]; exact hθ
  have := norm_add₃_le (a := f p) (b := ((i : ℝ) / S) • curlU Lg U θ p)
    (c := curlU Lg U (wG (curlU Lg U) S j κ θ f i) p)
  show ‖f p + ((i : ℝ) / S) • curlU Lg U θ p + curlU Lg U (wG (curlU Lg U) S j κ θ f i) p‖ ≤ _
  linarith

theorem adj_phi_le (v : FF a b Lg.𝔤) (l : LinkS a b) {B : ℝ} (h : ∀ p ∈ plaqOf l, ‖v p‖ ≤ B) :
    ‖Ls (curlU Lg U) v l‖ ≤ 2 * B := adj_le _ _ _ _ v l h

theorem green_le (hS : 0 < S) (i : ℕ) (hi : i ≤ S) (v : ℕ → Lg.𝔤) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k ∈ Ioo 0 S, ‖v k‖ ≤ B) : ‖∑ k ∈ Ioo 0 S, gr S i k • v k‖ ≤ (1 / 8) * B := by
  refine (norm_sum_le _ _).trans ?_
  have t : ∀ k ∈ Ioo 0 S, ‖gr S i k • v k‖ ≤ gr S i k * B := by
    intro k hk
    have hk' := (mem_Ioo.1 hk).2.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (gr_nonneg S i k hi hk')]
    exact mul_le_mul_of_nonneg_left (h k hk) (gr_nonneg S i k hi hk')
  refine (sum_le_sum t).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (gr_sum_Ioo_le S i hS hi) hB

variable (hS : 0 < S) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (hM : 0 ≤ M) (hsm : Small Lg θ f e n M)
include hS hκ0 hκ1 hM hsm

/-- `|w⁽ʲ⁾| ≤ 4κM` within `n − j` plaquettes of `e` -/
theorem w_sup (j : ℕ) : ∀ r, r + j ≤ n → ∀ l ∈ Ball e r, ∀ i ≤ S,
    ‖wU Lg U S j κ θ f i l‖ ≤ 4 * κ * M := by
  induction j with
  | zero =>
    intro r _ l _ i _
    rw [wU_zero]; simp; positivity
  | succ j ih =>
    intro r hr l hl i hi
    rw [wU_succ_l Lg U S κ θ f j i hi, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
    have hB : ∀ k ∈ Ioo 0 S, ‖Ls (curlU Lg U) (PhiF Lg U S j κ θ f k) l‖ ≤ 12 * M := by
      intro k hk
      have hk' := (mem_Ioo.1 hk).2.le
      have h := adj_phi_le Lg U (PhiF Lg U S j κ θ f k) l (B := 5 * M + 4 * (4 * κ * M))
        (fun p hp => phi_le Lg U S κ θ f hS hsm (by omega : r + 1 ≤ n)
          (ih (r + 1) (by omega)) hl hp k hk')
      have : κ * M ≤ 1 / 16 * M := mul_le_mul_of_nonneg_right hκ1 hM
      nlinarith
    have g := green_le Lg S hS i hi _ (by positivity) hB
    refine (mul_le_mul_of_nonneg_left g (by positivity)).trans ?_
    nlinarith [mul_nonneg hκ0 hM]

/-- `|w⁽ʲ⁺¹⁾ − w⁽ʲ⁾| ≤ 3κM (2κ)ʲ` -/
theorem w_diff (j : ℕ) : ∀ r, r + (j + 1) ≤ n → ∀ l ∈ Ball e r, ∀ i ≤ S,
    ‖wU Lg U S (j + 1) κ θ f i l - wU Lg U S j κ θ f i l‖ ≤ (2 * κ) ^ j * (3 * κ * M) := by
  induction j with
  | zero =>
    intro r hr l hl i hi
    have z : wU Lg U S 0 κ θ f i l = 0 := by rw [wU_zero]; rfl
    rw [z, sub_zero, pow_zero, one_mul]
    rw [wU_succ_l Lg U S κ θ f 0 i hi, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
    have hB : ∀ k ∈ Ioo 0 S, ‖Ls (curlU Lg U) (PhiF Lg U S 0 κ θ f k) l‖ ≤ 10 * M := by
      intro k hk
      have hk' := (mem_Ioo.1 hk).2.le
      have h := adj_phi_le Lg U (PhiF Lg U S 0 κ θ f k) l (B := 5 * M + 4 * 0)
        (fun p hp => phi_le Lg U S κ θ f hS hsm (by omega : r + 1 ≤ n)
          (fun l' _ i' _ => by rw [wU_zero]; simp) hl hp k hk')
      linarith
    have g := green_le Lg S hS i hi _ (by positivity) hB
    refine (mul_le_mul_of_nonneg_left g (by positivity)).trans ?_
    nlinarith [mul_nonneg hκ0 hM]
  | succ j ih =>
    intro r hr l hl i hi
    set d : ℕ → EE a b Lg.𝔤 := fun k => wU Lg U S (j + 1) κ θ f k - wU Lg U S j κ θ f k with hd
    have e1 : wU Lg U S (j + 1 + 1) κ θ f i l - wU Lg U S (j + 1) κ θ f i l
        = (-(2 * κ)) • ∑ k ∈ Ioo 0 S, gr S i k • Ls (curlU Lg U) (curlU Lg U (d k)) l := by
      rw [wU_succ_l Lg U S κ θ f (j + 1) i hi, wU_succ_l Lg U S κ θ f j i hi, ← smul_sub,
        ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [← smul_sub]
      congr 1
      have : curlU Lg U (d k) = PhiF Lg U S (j + 1) κ θ f k - PhiF Lg U S j κ θ f k := by
        simp only [hd, PhiF, wU, map_sub]; abel
      rw [this, map_sub]; rfl
    rw [e1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have hB : ∀ k ∈ Ioo 0 S, ‖Ls (curlU Lg U) (curlU Lg U (d k)) l‖
        ≤ 8 * ((2 * κ) ^ j * (3 * κ * M)) := by
      intro k hk
      have hk' := (mem_Ioo.1 hk).2.le
      have h := adj_phi_le Lg U (curlU Lg U (d k)) l (B := 4 * ((2 * κ) ^ j * (3 * κ * M)))
        (fun p hp => curl_le _ _ _ _ (d k) p (fun l' hl' =>
          ih (r + 1) (by omega) l' (ball_step hl hp hl') k hk'))
      linarith
    have pos : 0 ≤ (2 * κ) ^ j * (3 * κ * M) := by
      have : 0 ≤ 2 * κ := by linarith
      positivity
    have g := green_le Lg S hS i hi _ (by positivity) hB
    refine (mul_le_mul_of_nonneg_left g (by positivity)).trans (le_of_eq ?_)
    rw [pow_succ]; ring

/-- `|L*Φ⁽ʲ⁾| ≤ 12M` at `e`, `j < n` -/
theorem adjPhi_sup (j : ℕ) (hj : j + 1 ≤ n) (k : ℕ) (hk : k ≤ S) :
    ‖Ls (curlU Lg U) (PhiF Lg U S j κ θ f k) e‖ ≤ 12 * M := by
  have h0 : e ∈ Ball e 0 := by simp [Ball]
  have h := adj_phi_le Lg U (PhiF Lg U S j κ θ f k) e (B := 5 * M + 4 * (4 * κ * M))
    (fun p hp => phi_le Lg U S κ θ f hS hsm (by omega : 0 + 1 ≤ n)
      (w_sup Lg U S κ θ f hS hκ0 hκ1 hM hsm j (0 + 1) (by omega)) h0 hp k hk)
  have : κ * M ≤ 1 / 16 * M := mul_le_mul_of_nonneg_right hκ1 hM
  nlinarith

/-- `|w'| ≤ 24κM`, `w'_i = S(w_{i+1} − w_i)` -/
theorem w_one (j : ℕ) (hj : j + 1 ≤ n) (i : ℕ) (hi : i + 1 ≤ S) :
    ‖(S : ℝ) • (wU Lg U S (j + 1) κ θ f (i + 1) e - wU Lg U S (j + 1) κ θ f i e)‖
      ≤ 24 * κ * M := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  set v : ℕ → Lg.𝔤 := fun k => Ls (curlU Lg U) (PhiF Lg U S j κ θ f k) e with hv
  have e1 : (S : ℝ) • (wU Lg U S (j + 1) κ θ f (i + 1) e - wU Lg U S (j + 1) κ θ f i e)
      = (-(2 * κ)) • ∑ k ∈ Ioo 0 S, ((S : ℝ) * (gr S (i + 1) k - gr S i k)) • v k := by
    rw [wU_succ_l Lg U S κ θ f j (i + 1) hi, wU_succ_l Lg U S κ θ f j i (by omega),
      ← smul_sub, ← sum_sub_distrib, smul_comm, smul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← sub_smul, smul_smul]
  rw [e1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have h : ‖∑ k ∈ Ioo 0 S, ((S : ℝ) * (gr S (i + 1) k - gr S i k)) • v k‖ ≤ 12 * M := by
    refine (norm_sum_le _ _).trans ?_
    have t : ∀ k ∈ Ioo 0 S, ‖((S : ℝ) * (gr S (i + 1) k - gr S i k)) • v k‖
        ≤ 1 / S * (12 * M) := by
      intro k hk
      have hk' := (mem_Ioo.1 hk).2.le
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (gr_diff S i k hS hi hk')
        (adjPhi_sup Lg U S κ θ f hS hκ0 hκ1 hM hsm j hj k hk') (norm_nonneg _) (by positivity)
    refine (sum_le_sum t).trans ?_
    rw [sum_const, Nat.card_Ioo, nsmul_eq_mul]
    have c : ((S - 0 - 1 : ℕ) : ℝ) ≤ S := by exact_mod_cast (by omega : S - 0 - 1 ≤ S)
    calc ((S - 0 - 1 : ℕ) : ℝ) * (1 / S * (12 * M)) ≤ S * (1 / S * (12 * M)) :=
          mul_le_mul_of_nonneg_right c (by positivity)
      _ = 12 * M := by field_simp
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq (by ring))

omit hκ0 hκ1 hM hsm in
/-- **`w″_i = 2κ L*Φ⁽ⁿ⁻¹⁾_i`** -/
theorem w_two_eq (j i : ℕ) (hi : 1 ≤ i) (hi' : i + 1 ≤ S) :
    ((S : ℝ) ^ 2) • (wU Lg U S (j + 1) κ θ f (i + 1) - (2 : ℝ) • wU Lg U S (j + 1) κ θ f i
        + wU Lg U S (j + 1) κ θ f (i - 1))
      = (2 * κ) • Ls (curlU Lg U) (PhiF Lg U S j κ θ f i) := by
  set v : ℕ → EE a b Lg.𝔤 := fun k => Ls (curlU Lg U) (PhiF Lg U S j κ θ f k) with hv
  rw [wU_succ Lg U S κ θ f j (i + 1) hi', wU_succ Lg U S κ θ f j i (by omega),
    wU_succ Lg U S κ θ f j (i - 1) (by omega)]
  have key : ∑ k ∈ Ioo 0 S, ((S : ℝ) ^ 2 * (gr S (i + 1) k - 2 * gr S i k + gr S (i - 1) k)) • v k
      = - v i := by
    have h : ∀ k ∈ Ioo 0 S, ((S : ℝ) ^ 2 * (gr S (i + 1) k - 2 * gr S i k + gr S (i - 1) k)) • v k
        = if i = k then - v i else 0 := by
      intro k hk
      have hk' := mem_Ioo.1 hk
      have g := gr_second_diff S i k hS hi hi' (by omega) (by omega)
      have g' : (S : ℝ) ^ 2 * (gr S (i + 1) k - 2 * gr S i k + gr S (i - 1) k)
          = -(if i = k then 1 else 0) := by rw [← g]; ring
      rw [g']
      split_ifs with hik
      · subst hik; simp
      · simp
    rw [sum_congr rfl h, sum_ite_eq, if_pos (mem_Ioo.2 ⟨by omega, by omega⟩)]
  have lin : (S : ℝ) ^ 2 • ((-(2 * κ)) • ∑ k ∈ Ioo 0 S, gr S (i + 1) k • v k
        - (2 : ℝ) • ((-(2 * κ)) • ∑ k ∈ Ioo 0 S, gr S i k • v k)
        + (-(2 * κ)) • ∑ k ∈ Ioo 0 S, gr S (i - 1) k • v k)
      = (-(2 * κ)) • ∑ k ∈ Ioo 0 S,
          ((S : ℝ) ^ 2 * (gr S (i + 1) k - 2 * gr S i k + gr S (i - 1) k)) • v k := by
    have e : ∑ k ∈ Ioo 0 S, ((S : ℝ) ^ 2 * (gr S (i + 1) k - 2 * gr S i k + gr S (i - 1) k)) • v k
        = (S : ℝ) ^ 2 • (∑ k ∈ Ioo 0 S, gr S (i + 1) k • v k
            - (2 : ℝ) • ∑ k ∈ Ioo 0 S, gr S i k • v k
            + ∑ k ∈ Ioo 0 S, gr S (i - 1) k • v k) := by
      rw [smul_sum, ← sum_sub_distrib, ← sum_add_distrib, smul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_smul, add_smul, sub_smul, mul_smul]
    rw [e]
    module
  rw [lin, key, smul_neg, neg_smul, neg_neg]

/-- `|w″| ≤ 24κM` -/
theorem w_two (j : ℕ) (hj : j + 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi' : i + 1 ≤ S) :
    ‖((S : ℝ) ^ 2) • (wU Lg U S (j + 1) κ θ f (i + 1) e - (2 : ℝ) • wU Lg U S (j + 1) κ θ f i e
        + wU Lg U S (j + 1) κ θ f (i - 1) e)‖ ≤ 24 * κ * M := by
  have h := congrArg (fun y : EE a b Lg.𝔤 => y e) (w_two_eq Lg U S κ θ f hS j i hi hi')
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply] at h
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := adjPhi_sup Lg U S κ θ f hS hκ0 hκ1 hM hsm j hj i (by omega)
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))

omit hsm in
/-- `|Φ − Φ°| ≤ 12κM(2κ)ⁿ⁻¹` at a plaquette whose links all satisfy the small-field condition -/
theorem phi_diff (j : ℕ) (p : Curl2.P a b) (hsm' : ∀ l ∈ linksOf p, Small Lg θ f l (j + 1) M)
    (i : ℕ) (hi : i ≤ S) :
    ‖PhiF Lg U S (j + 1) κ θ f i p - PhiF Lg U S j κ θ f i p‖
      ≤ 12 * κ * M * (2 * κ) ^ j := by
  have ee1 : PhiF Lg U S (j + 1) κ θ f i p - PhiF Lg U S j κ θ f i p
      = curlU Lg U (wU Lg U S (j + 1) κ θ f i - wU Lg U S j κ θ f i) p := by
    simp only [PhiF, wU, map_sub, PiLp.add_apply, PiLp.sub_apply]; abel
  rw [ee1]
  have h := curl_le (fun z => Lg.Ad (U (z, 0))) (fun z => Lg.Ad (U (z, 0) * U (z + e0, 1)))
    (fun z => Lg.Ad (U (z, 0) * U (z + e0, 1)))
    (fun z => Lg.Ad (U (z, 0) * U (z + e0, 1) * (U (z + e1, 0))⁻¹))
    (wU Lg U S (j + 1) κ θ f i - wU Lg U S j κ θ f i) p (B := (2 * κ) ^ j * (3 * κ * M))
    (fun l hl => w_diff Lg U S κ θ f hS hκ0 hκ1 hM (hsm' l hl) j 0 (by omega) l (by simp [Ball]) i hi)
  refine h.trans (le_of_eq (by ring))

end field

/-! ### locality and covariance -/

section local_
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G)

theorem curl_congr (U U' : LinkS a b → G) (y y' : EE a b Lg.𝔤) (p : Curl2.P a b)
    (hU : ∀ l ∈ linksOf p, U l = U' l) (hy : ∀ l ∈ linksOf p, y l = y' l) :
    curlU Lg U y p = curlU Lg U' y' p := by
  have h1 : (p, (0 : Fin 2)) ∈ linksOf p := by simp [linksOf]
  have h2 : (p + e0, (1 : Fin 2)) ∈ linksOf p := by simp [linksOf]
  have h3 : (p + e1, (0 : Fin 2)) ∈ linksOf p := by simp [linksOf]
  have h4 : (p, (1 : Fin 2)) ∈ linksOf p := by simp [linksOf]
  unfold curlU
  simp only [curlL_apply, hU _ h1, hU _ h2, hU _ h3, hy _ h1, hy _ h2, hy _ h3, hy _ h4]

theorem adj_congr (U U' : LinkS a b → G) (v v' : FF a b Lg.𝔤) (l : LinkS a b)
    (hU : ∀ p ∈ plaqOf l, ∀ l' ∈ linksOf p, U l' = U' l') (hv : ∀ p ∈ plaqOf l, v p = v' p) :
    Ls (curlU Lg U) v l = Ls (curlU Lg U') v' l := by
  unfold curlU
  rw [Ls_eq, Ls_eq]
  simp only [WithLp.ofLp_toLp]
  unfold adjFn
  unfold plaqOf at hU hv
  have m0 : ∀ q : Curl2.P a b, (q, (0 : Fin 2)) ∈ linksOf q := fun q => by simp [linksOf]
  have m1 : ∀ q : Curl2.P a b, (q + e0, (1 : Fin 2)) ∈ linksOf q := fun q => by simp [linksOf]
  have m2 : ∀ q : Curl2.P a b, (q + e1, (0 : Fin 2)) ∈ linksOf q := fun q => by simp [linksOf]
  split_ifs with h0
  · rw [if_pos h0] at hU hv
    have p1 : l.1 ∈ ({l.1, l.1 - e1} : Finset (Curl2.P a b)) := by simp
    have p2 : l.1 - e1 ∈ ({l.1, l.1 - e1} : Finset (Curl2.P a b)) := by simp
    dsimp only
    rw [hv _ p1, hv _ p2, hU _ p1 _ (m0 _), hU _ p2 _ (m0 _), hU _ p2 _ (m1 _)]
  · rw [if_neg h0] at hU hv
    have p1 : l.1 - e0 ∈ ({l.1 - e0, l.1} : Finset (Curl2.P a b)) := by simp
    have p2 : l.1 ∈ ({l.1 - e0, l.1} : Finset (Curl2.P a b)) := by simp
    dsimp only
    rw [hv _ p1, hv _ p2, hU _ p1 _ (m0 _), hU _ p1 _ (m1 _), hU _ p2 _ (m0 _),
      hU _ p2 _ (m1 _), hU _ p2 _ (m2 _)]

/-- **locality:** `w⁽ʲ⁾` near `e` depends only on the data within `n` plaquettes of `e` -/
theorem w_local (U U' : LinkS a b → G) (S : ℕ) (κ : ℝ) (θ θ' : EE a b Lg.𝔤)
    (f f' : FF a b Lg.𝔤) (e : LinkS a b) (n : ℕ)
    (h : ∀ l ∈ Ball e n, θ l = θ' l ∧ U l = U' l ∧ ∀ p ∈ plaqOf l, f p = f' p) (j : ℕ) :
    ∀ r, r + j ≤ n → ∀ l ∈ Ball e r, ∀ i ≤ S,
      wU Lg U S j κ θ f i l = wU Lg U' S j κ θ' f' i l := by
  induction j with
  | zero => intro r _ l _ i _; rw [wU_zero, wU_zero]
  | succ j ih =>
    intro r hr l hl i hi
    rw [wU_succ_l Lg U S κ θ f j i hi, wU_succ_l Lg U' S κ θ' f' j i hi]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hk' := (mem_Ioo.1 hk).2.le
    congr 1
    have links : ∀ p ∈ plaqOf l, ∀ l' ∈ linksOf p, l' ∈ Ball e (r + 1) :=
      fun p hp l' hl' => ball_step hl hp hl'
    have inN : ∀ l' ∈ Ball e (r + 1), l' ∈ Ball e n := fun l' hl' =>
      ball_mono e (by omega : r + 1 ≤ n) hl'
    refine adj_congr Lg U U' _ _ l (fun p hp l' hl' => (h l' (inN _ (links p hp l' hl'))).2.1)
      (fun p hp => ?_)
    have hf := (h l (ball_mono e (by omega : r ≤ n) hl)).2.2 p hp
    have c1 : curlU Lg U θ p = curlU Lg U' θ' p :=
      curl_congr Lg U U' θ θ' p (fun l' hl' => (h l' (inN _ (links p hp l' hl'))).2.1)
        (fun l' hl' => (h l' (inN _ (links p hp l' hl'))).1)
    have c2 : curlU Lg U (wG (curlU Lg U) S j κ θ f k) p
        = curlU Lg U' (wG (curlU Lg U') S j κ θ' f' k) p :=
      curl_congr Lg U U' _ _ p (fun l' hl' => (h l' (inN _ (links p hp l' hl'))).2.1)
        (fun l' hl' => ih (r + 1) (by omega) l' (links p hp l' hl') k hk')
    show f p + ((k : ℝ) / S) • curlU Lg U θ p + curlU Lg U (wG (curlU Lg U) S j κ θ f k) p
      = f' p + ((k : ℝ) / S) • curlU Lg U' θ' p
        + curlU Lg U' (wG (curlU Lg U') S j κ θ' f' k) p
    rw [hf, c1, c2]

/-- the gauge action on plaquette fields -/
noncomputable def gaugeF (h : Curl2.P a b → G) (f : FF a b Lg.𝔤) : FF a b Lg.𝔤 :=
  WithLp.toLp 2 fun p => Lg.Ad (h p) (f p)

theorem gaugeF_inner (h : Curl2.P a b → G) (f f' : FF a b Lg.𝔤) :
    ⟪gaugeF Lg h f, gaugeF Lg h f'⟫ = ⟪f, f'⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact sum_congr rfl fun p _ => (Lg.Ad (h p)).inner_map_map _ _

theorem gaugeY_inner (h : Curl2.P a b → G) (y y' : EE a b Lg.𝔤) :
    ⟪gaugeY Lg h y, gaugeY Lg h y'⟫ = ⟪y, y'⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact sum_congr rfl fun l _ => (Lg.Ad _).inner_map_map _ _

theorem gaugeY_surj (h : Curl2.P a b → G) : Function.Surjective (gaugeY Lg h) := by
  intro y
  refine ⟨WithLp.toLp 2 fun l => (Lg.Ad (h (l.1 + eμ l.2))).symm (y l), ?_⟩
  ext l
  simp [gaugeY]

theorem curl_cov (h : Curl2.P a b → G) (U : LinkS a b → G) (y : EE a b Lg.𝔤) :
    curlU Lg (gactS h U) (gaugeY Lg h y) = gaugeF Lg h (curlU Lg U y) := by
  ext p
  exact curlU_covariant Lg h U y p

theorem adj_cov (h : Curl2.P a b → G) (U : LinkS a b → G) (v : FF a b Lg.𝔤) :
    Ls (curlU Lg (gactS h U)) (gaugeF Lg h v) = gaugeY Lg h (Ls (curlU Lg U) v) := by
  refine ext_inner_right ℝ fun z => ?_
  obtain ⟨y, rfl⟩ := gaugeY_surj Lg h z
  show ⟪LinearMap.adjoint (curlU Lg (gactS h U)) (gaugeF Lg h v), gaugeY Lg h y⟫
    = ⟪gaugeY Lg h (LinearMap.adjoint (curlU Lg U) v), gaugeY Lg h y⟫
  rw [LinearMap.adjoint_inner_left, curl_cov, gaugeF_inner, gaugeY_inner,
    LinearMap.adjoint_inner_left]

theorem gaugeY_smul (h : Curl2.P a b → G) (c : ℝ) (y : EE a b Lg.𝔤) :
    gaugeY Lg h (c • y) = c • gaugeY Lg h y := by
  ext l; simp [gaugeY]

theorem gaugeY_sum (h : Curl2.P a b → G) (s : Finset ℕ) (y : ℕ → EE a b Lg.𝔤) :
    gaugeY Lg h (∑ k ∈ s, y k) = ∑ k ∈ s, gaugeY Lg h (y k) := by
  ext l; simp [gaugeY, map_sum]

/-- **covariance:** `w⁽ʲ⁾(U^h, θ^h, F^h) = (w⁽ʲ⁾(U, θ, F))^h` -/
theorem w_cov (h : Curl2.P a b → G) (U : LinkS a b → G) (S : ℕ) (κ : ℝ) (θ : EE a b Lg.𝔤)
    (f : FF a b Lg.𝔤) (j i : ℕ) (hi : i ≤ S) :
    wU Lg (gactS h U) S j κ (gaugeY Lg h θ) (gaugeF Lg h f) i
      = gaugeY Lg h (wU Lg U S j κ θ f i) := by
  induction j generalizing i with
  | zero =>
    rw [wU_zero, wU_zero]
    ext l; simp [gaugeY]
  | succ j ih =>
    rw [wU_succ Lg _ S κ _ _ j i hi, wU_succ Lg U S κ θ f j i hi, gaugeY_smul, gaugeY_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hk' := (mem_Ioo.1 hk).2.le
    rw [gaugeY_smul, ← adj_cov]
    congr 2
    have e : wG (curlU Lg (gactS h U)) S j κ (gaugeY Lg h θ) (gaugeF Lg h f) k
        = gaugeY Lg h (wG (curlU Lg U) S j κ θ f k) := ih k hk'
    unfold PhiF
    rw [e, curl_cov, curl_cov]
    ext p
    simp [gaugeF]

end local_

end UVLean.Eb
