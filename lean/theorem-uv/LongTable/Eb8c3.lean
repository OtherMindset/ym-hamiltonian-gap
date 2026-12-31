/- Job Eb8c, part 3: the density of `𝒬` at a general field against its value at `U = 1`.  No `sorry`. -/
import LongTable.Eb8c2
import LongTable.Eb4a
import LongTable.Eb7b
import LongTable.Eb7c

open Finset UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3

namespace UVLean.Eb
set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {L : ℕ} [NeZero L]

theorem dist1_mul3 (H : GrpOK Lg) (a b c : G) {s : ℝ} (ha : Lg.dist1 a ≤ s) (hb : Lg.dist1 b ≤ s)
    (hc : Lg.dist1 c ≤ s) : Lg.dist1 (a * b * c⁻¹) ≤ 3 * s := by
  have h1 := H.mul (a * b) c⁻¹
  have h2 := H.mul a b
  rw [Lg.dist1_inv] at h1
  linarith

/-- a transport close to the identity moves vectors little -/
theorem ad_symm_le (H : GrpOK Lg) (g : G) (v : Lg.𝔤) {s : ℝ} (hg : Lg.dist1 g ≤ s) :
    ‖(Lg.Ad g).symm v - v‖ ≤ 2 * s * ‖v‖ := by
  have h := H.ad g ((Lg.Ad g).symm v)
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map, norm_sub_rev] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- `L_U* − L_1*` at a link -/
theorem adj_flat (H : GrpOK Lg) (U : Link L → G) (v : FF L L Lg.𝔤) (l : Link L) {s B : ℝ}
    (hs : 0 ≤ s) (hU : ∀ q ∈ plaqOf (a := L) (b := L) l, ∀ l' ∈ linksOf q, Lg.dist1 (U l') ≤ s)
    (hv : ∀ q ∈ plaqOf (a := L) (b := L) l, ‖v q‖ ≤ B) :
    ‖Ls (curlU Lg U) v l - Ls (curlU Lg (fun _ => 1)) v l‖ ≤ 12 * s * B := by
  have h1 : Lg.Ad 1 = LinearIsometryEquiv.refl ℝ Lg.𝔤 := by rw [map_one]; rfl
  have key : ∀ (g : G) (q : Sites L), Lg.dist1 g ≤ 3 * s → q ∈ plaqOf (a := L) (b := L) l →
      ‖(Lg.Ad g).symm (v q) - v q‖ ≤ 6 * s * B := by
    intro g q hg hq
    refine (ad_symm_le Lg H g (v q) hg).trans ?_
    have e : 6 * s * B = 2 * (3 * s) * B := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (hv q hq) (by linarith)
  have tl : ∀ q ∈ plaqOf (a := L) (b := L) l, Lg.dist1 (U (q, 0)) ≤ 3 * s
      ∧ Lg.dist1 (U (q, 0) * U (q + e0, 1)) ≤ 3 * s
      ∧ Lg.dist1 (U (q, 0) * U (q + e0, 1) * (U (q + e1, 0))⁻¹) ≤ 3 * s := by
    intro q hq
    have a := hU q hq (q, 0) (by simp [linksOf])
    have b := hU q hq (q + e0, 1) (by simp [linksOf])
    have c := hU q hq (q + e1, 0) (by simp [linksOf])
    refine ⟨by linarith, ?_, dist1_mul3 Lg H _ _ _ a b c⟩
    exact (H.mul _ _).trans (by linarith)
  have two : ∀ (a b c d : Lg.𝔤) (x y : Lg.𝔤), ‖a - x‖ ≤ 6 * s * B → ‖b - y‖ ≤ 6 * s * B →
      c = x → d = y → ‖(a - b) - (c - d)‖ ≤ 12 * s * B := by
    intro a b c d x y ha hb hc hd
    subst hc hd
    have e : (a - b) - (c - d) = (a - c) - (b - d) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  unfold curlU
  rw [Ls_eq, Ls_eq]
  simp only [WithLp.ofLp_toLp]
  simp only [PiLp.sub_apply, adjFn]
  unfold plaqOf at key tl
  split_ifs with h0
  · rw [if_pos h0] at key tl
    refine two _ _ _ _ (v l.1) (v (l.1 - e1)) (key _ _ (tl _ (mem_insert_self _ _)).1
      (mem_insert_self _ _)) (key _ _ (tl _ (mem_insert_of_mem (mem_singleton_self _))).2.1
      (mem_insert_of_mem (mem_singleton_self _))) ?_ ?_
    · simp only [mul_one, inv_one, h1]; rfl
    · simp only [mul_one, inv_one, h1]; rfl
  · rw [if_neg h0] at key tl
    refine two _ _ _ _ (v (l.1 - e0)) (v l.1) (key _ _ (tl _ (mem_insert_self _ _)).2.1
      (mem_insert_self _ _)) (key _ _ (tl _ (mem_insert_of_mem (mem_singleton_self _))).2.2
      (mem_insert_of_mem (mem_singleton_self _))) ?_ ?_
    · simp only [mul_one, inv_one, h1]; rfl
    · simp only [mul_one, inv_one, h1]; rfl

/-! ### the comparison of `w⁽ʲ⁾` -/

section
variable (V : Link L → G) (S : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤) (f : FF L L Lg.𝔤)
variable {e : Link L} {N : ℕ} {M s : ℝ}

/-- the links within `N` plaquettes of `e` carry transports within `s` of `1` -/
def Near (e : Link L) (N : ℕ) (s : ℝ) : Prop := ∀ l ∈ Ball (a := L) (b := L) e N, Lg.dist1 (V l) ≤ s

/-- the three bounds at a plaquette next to the ball -/
theorem phi_cmp (H : GrpOK Lg) (hS : 0 < S) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (hM : 0 ≤ M)
    (hs : 0 ≤ s) (hsm : Small Lg θ f e N M) (hV : Near Lg V e N s) {j r : ℕ}
    (hr : r + 1 + j ≤ N) {D : ℝ} (hD : ∀ l ∈ Ball e (r + 1), ∀ i ≤ S,
      ‖wU Lg V S j κ θ f i l - wU Lg (fun _ => 1) S j κ θ f i l‖ ≤ D)
    {l : Link L} (hl : l ∈ Ball e r) {q : Sites L} (hq : q ∈ plaqOf (a := L) (b := L) l)
    (i : ℕ) (hi : i ≤ S) :
    ‖PhiF Lg V S j κ θ f i q‖ ≤ 6 * M
      ∧ ‖PhiF Lg (fun _ => 1) S j κ θ f i q‖ ≤ 6 * M
      ∧ ‖PhiF Lg V S j κ θ f i q - PhiF Lg (fun _ => 1) S j κ θ f i q‖ ≤ 30 * s * M + 4 * D := by
  have lb : ∀ l' ∈ linksOf (a := L) (b := L) q, l' ∈ Ball e (r + 1) := fun l' hl' =>
    ball_step hl hq hl'
  have hθ : ∀ l' ∈ linksOf (a := L) (b := L) q, ‖θ l'‖ ≤ M := fun l' hl' =>
    (hsm l' (ball_mono e (by omega) (lb l' hl'))).1
  have hw : ∀ U' : Link L → G, ∀ l' ∈ linksOf (a := L) (b := L) q,
      ‖wU Lg U' S j κ θ f i l'‖ ≤ M / 4 := by
    intro U' l' hl'
    refine (w_sup Lg U' S κ θ f hS hκ0 hκ1 hM hsm j (r + 1) (by omega) l' (lb l' hl') i hi).trans ?_
    nlinarith
  have B1 : ∀ U' : Link L → G, ‖PhiF Lg U' S j κ θ f i q‖ ≤ 6 * M := by
    intro U'
    refine (phi_le Lg U' S κ θ f hS hsm (r := r) (by omega) (B := M / 4) ?_ hl hq i hi).trans
      (by linarith)
    intro l' hl' i' hi'
    refine (w_sup Lg U' S κ θ f hS hκ0 hκ1 hM hsm j (r + 1) (by omega) l' hl' i' hi').trans ?_
    nlinarith
  refine ⟨B1 V, B1 _, ?_⟩
  have U4 : ∀ l' ∈ linksOf (a := L) (b := L) q, Lg.dist1 (V l') ≤ s := fun l' hl' =>
    hV l' (ball_mono e (by omega) (lb l' hl'))
  set c : ℝ := (i : ℝ) / S with hc
  have c0 : 0 ≤ c := by positivity
  have c1 : c ≤ 1 := by
    rw [hc, div_le_one (by exact_mod_cast hS)]
    exact_mod_cast hi
  set wV := wU Lg V S j κ θ f i with hwV
  set w1 := wU Lg (fun _ => 1) S j κ θ f i with hw1
  have flat4 : ∀ (y : EE L L Lg.𝔤) (B : ℝ), (∀ l' ∈ linksOf (a := L) (b := L) q, ‖y l'‖ ≤ B) →
      ‖curlU Lg V y q - curlU Lg (fun _ => 1) y q‖ ≤ 24 * s * B := by
    intro y B hy
    refine (curl_flat H V y q U4).1.trans ?_
    have a := hy (q, 0) (by simp [linksOf])
    have b := hy (q + e0, 1) (by simp [linksOf])
    have c' := hy (q + e1, 0) (by simp [linksOf])
    have d := hy (q, 1) (by simp [linksOf])
    have e' : 24 * s * B = 6 * s * (B + B + B + B) := by ring
    rw [e']
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have dec : PhiF Lg V S j κ θ f i q - PhiF Lg (fun _ => 1) S j κ θ f i q
      = c • (curlU Lg V θ q - curlU Lg (fun _ => 1) θ q)
        + (curlU Lg V wV q - curlU Lg (fun _ => 1) wV q)
        + curlU Lg (fun _ => 1) (wV - w1) q := by
    have a : ∀ U' : Link L → G, PhiF Lg U' S j κ θ f i q
        = f q + c • curlU Lg U' θ q + curlU Lg U' (wU Lg U' S j κ θ f i) q := fun U' => by
      unfold PhiF wU
      simp only [PiLp.add_apply, PiLp.smul_apply]
      rfl
    rw [a, a, ← hwV, ← hw1, map_sub, PiLp.sub_apply, smul_sub]
    abel
  rw [dec]
  have p1 : ‖c • (curlU Lg V θ q - curlU Lg (fun _ => 1) θ q)‖ ≤ 24 * s * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg c0]
    exact (mul_le_of_le_one_left (norm_nonneg _) c1).trans (flat4 θ M hθ)
  have p2 : ‖curlU Lg V wV q - curlU Lg (fun _ => 1) wV q‖ ≤ 6 * s * M := by
    refine (flat4 wV (M / 4) (hw V)).trans (le_of_eq (by ring))
  have p3 : ‖curlU Lg (fun _ => 1) (wV - w1) q‖ ≤ 4 * D := by
    refine curl_le _ _ _ _ _ q (fun l' hl' => ?_)
    exact hD l' (lb l' hl') i hi
  exact (norm_add₃_le).trans (by linarith)

/-- the difference of `L*Φ` at a link of the ball -/
theorem z_cmp (H : GrpOK Lg) (hS : 0 < S) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (hM : 0 ≤ M)
    (hs : 0 ≤ s) (hsm : Small Lg θ f e N M) (hV : Near Lg V e N s) {j r : ℕ}
    (hr : r + 1 + j ≤ N) {D : ℝ} (hD : ∀ l ∈ Ball e (r + 1), ∀ i ≤ S,
      ‖wU Lg V S j κ θ f i l - wU Lg (fun _ => 1) S j κ θ f i l‖ ≤ D)
    {l : Link L} (hl : l ∈ Ball e r) (i : ℕ) (hi : i ≤ S) :
    ‖Ls (curlU Lg V) (PhiF Lg V S j κ θ f i) l‖ ≤ 12 * M
      ∧ ‖Ls (curlU Lg (fun _ => 1)) (PhiF Lg (fun _ => 1) S j κ θ f i) l‖ ≤ 12 * M
      ∧ ‖Ls (curlU Lg V) (PhiF Lg V S j κ θ f i) l
          - Ls (curlU Lg (fun _ => 1)) (PhiF Lg (fun _ => 1) S j κ θ f i) l‖
            ≤ 132 * s * M + 8 * D := by
  have P := fun (q : Sites L) (hq : q ∈ plaqOf (a := L) (b := L) l) =>
    phi_cmp Lg V S κ θ f H hS hκ0 hκ1 hM hs hsm hV hr hD hl hq i hi
  refine ⟨?_, ?_, ?_⟩
  · exact (adj_phi_le Lg V _ l (fun q hq => (P q hq).1)).trans (le_of_eq (by ring))
  · exact (adj_phi_le Lg _ _ l (fun q hq => (P q hq).2.1)).trans (le_of_eq (by ring))
  set a := PhiF Lg V S j κ θ f i with ha
  set b := PhiF Lg (fun _ => 1) S j κ θ f i with hb
  have split : Ls (curlU Lg V) a l - Ls (curlU Lg (fun _ => 1)) b l
      = Ls (curlU Lg V) (a - b) l
        + (Ls (curlU Lg V) b l - Ls (curlU Lg (fun _ => 1)) b l) := by
    rw [map_sub, PiLp.sub_apply]; abel
  rw [split]
  have t1 : ‖Ls (curlU Lg V) (a - b) l‖ ≤ 2 * (30 * s * M + 4 * D) :=
    adj_phi_le Lg V _ l (fun q hq => (P q hq).2.2)
  have t2 : ‖Ls (curlU Lg V) b l - Ls (curlU Lg (fun _ => 1)) b l‖ ≤ 12 * s * (6 * M) := by
    refine adj_flat Lg H V b l hs (fun q hq l' hl' => ?_) (fun q hq => (P q hq).2.1)
    exact hV l' (ball_mono e (by omega) (ball_step hl hq hl'))
  exact (norm_add_le _ _).trans (by linarith)

/-- **the comparison**: `‖w⁽ʲ⁾(V) − w⁽ʲ⁾(1)‖ ≤ 4 s M`, uniformly in `j` -/
theorem w_cmp (H : GrpOK Lg) (hS : 0 < S) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (hM : 0 ≤ M)
    (hs : 0 ≤ s) (hsm : Small Lg θ f e N M) (hV : Near Lg V e N s) (j : ℕ) :
    ∀ r, r + j ≤ N → ∀ l ∈ Ball e r, ∀ i ≤ S,
      ‖wU Lg V S j κ θ f i l - wU Lg (fun _ => 1) S j κ θ f i l‖ ≤ 4 * s * M := by
  have sM : 0 ≤ s * M := mul_nonneg hs hM
  induction j with
  | zero =>
    intro r _ l _ i _
    rw [wU_zero, wU_zero]; simp; linarith
  | succ j ih =>
    intro r hr l hl i hi
    have Z := fun (k : ℕ) (hk : k ∈ Ioo 0 S) => z_cmp Lg V S κ θ f H hS hκ0 hκ1 hM hs hsm hV
      (j := j) (r := r) (by omega) (D := 4 * s * M) (ih (r + 1) (by omega)) hl k (mem_Ioo.1 hk).2.le
    have g := green_le Lg S hS i hi
      (fun k => Ls (curlU Lg V) (PhiF Lg V S j κ θ f k) l
        - Ls (curlU Lg (fun _ => 1)) (PhiF Lg (fun _ => 1) S j κ θ f k) l)
      (B := 164 * s * M) (by linarith) (fun k hk => (Z k hk).2.2.trans (by linarith))
    rw [wU_succ_l Lg V S κ θ f j i hi, wU_succ_l Lg _ S κ θ f j i hi, ← smul_sub,
      ← sum_sub_distrib]
    simp only [← smul_sub]
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * κ)]
    refine (mul_le_mul (by linarith : 2 * κ ≤ 1 / 8) g (norm_nonneg _) (by norm_num)).trans ?_
    linarith

/-- the same for the increments `S (w_{i+1} − w_i)`, together with their size -/
theorem dw_cmp (H : GrpOK Lg) (hS : 0 < S) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (hM : 0 ≤ M)
    (hs : 0 ≤ s) (hsm : Small Lg θ f e N M) (hV : Near Lg V e N s) (j : ℕ) (hj : j ≤ N)
    (i : ℕ) (hi : i < S) :
    ‖(S : ℝ) • (wU Lg V S j κ θ f (i + 1) e - wU Lg V S j κ θ f i e)‖ ≤ 2 * M
      ∧ ‖(S : ℝ) • (wU Lg (fun _ => 1) S j κ θ f (i + 1) e
            - wU Lg (fun _ => 1) S j κ θ f i e)‖ ≤ 2 * M
      ∧ ‖(S : ℝ) • (wU Lg V S j κ θ f (i + 1) e - wU Lg V S j κ θ f i e)
          - (S : ℝ) • (wU Lg (fun _ => 1) S j κ θ f (i + 1) e
              - wU Lg (fun _ => 1) S j κ θ f i e)‖ ≤ 21 * s * M := by
  have sM : 0 ≤ s * M := mul_nonneg hs hM
  cases j with
  | zero =>
    simp only [wU_zero]
    simp
    exact ⟨hM, by linarith⟩
  | succ j =>
    have hl : e ∈ Ball (a := L) (b := L) e 0 := mem_singleton_self e
    have Z := fun (k : ℕ) (hk : k ∈ Ioo 0 S) => z_cmp Lg V S κ θ f H hS hκ0 hκ1 hM hs hsm hV
      (j := j) (r := 0) (by omega) (D := 4 * s * M)
      (w_cmp Lg V S κ θ f H hS hκ0 hκ1 hM hs hsm hV j 1 (by omega)) hl k (mem_Ioo.1 hk).2.le
    have sum1 : ∀ (v : ℕ → Lg.𝔤) (B : ℝ), 0 ≤ B → (∀ k ∈ Ioo 0 S, ‖v k‖ ≤ B) →
        ‖∑ k ∈ Ioo 0 S, ((S : ℝ) * (gr S (i + 1) k - gr S i k)) • v k‖ ≤ B := by
      intro v B hB h
      refine (norm_sum_le _ _).trans ?_
      have t : ∀ k ∈ Ioo 0 S, ‖((S : ℝ) * (gr S (i + 1) k - gr S i k)) • v k‖ ≤ (1 / S) * B := by
        intro k hk
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (gr_diff S i k hS (by omega) (mem_Ioo.1 hk).2.le) (h k hk)
          (norm_nonneg _) (by positivity)
      refine (sum_le_sum t).trans ?_
      rw [sum_const, Nat.card_Ioo, nsmul_eq_mul]
      have hSr : (0 : ℝ) < S := by exact_mod_cast hS
      have c : ((S - 0 - 1 : ℕ) : ℝ) ≤ S := by exact_mod_cast (by omega : S - 0 - 1 ≤ S)
      calc ((S - 0 - 1 : ℕ) : ℝ) * (1 / S * B) ≤ (S : ℝ) * (1 / S * B) :=
            mul_le_mul_of_nonneg_right c (mul_nonneg (by positivity) hB)
        _ = B := by field_simp
    have form : ∀ U' : Link L → G,
        (S : ℝ) • (wU Lg U' S (j + 1) κ θ f (i + 1) e - wU Lg U' S (j + 1) κ θ f i e)
          = (-(2 * κ)) • ∑ k ∈ Ioo 0 S, ((S : ℝ) * (gr S (i + 1) k - gr S i k))
              • Ls (curlU Lg U') (PhiF Lg U' S j κ θ f k) e := by
      intro U'
      rw [wU_succ_l Lg U' S κ θ f j (i + 1) (by omega), wU_succ_l Lg U' S κ θ f j i hi.le,
        ← smul_sub, ← sum_sub_distrib, smul_comm]
      congr 1
      rw [smul_sum]
      exact sum_congr rfl fun k _ => by rw [← sub_smul, smul_smul]
    have n2 : ‖(-(2 * κ))‖ ≤ 1 / 8 := by
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
    have fin : ∀ (v : ℕ → Lg.𝔤) (B C : ℝ), 0 ≤ B → (∀ k ∈ Ioo 0 S, ‖v k‖ ≤ B) → 1 / 8 * B ≤ C →
        ‖(-(2 * κ)) • ∑ k ∈ Ioo 0 S, ((S : ℝ) * (gr S (i + 1) k - gr S i k)) • v k‖ ≤ C := by
      intro v B C hB h hC
      rw [norm_smul]
      exact (mul_le_mul n2 (sum1 v B hB h) (norm_nonneg _) (by norm_num)).trans hC
    refine ⟨?_, ?_, ?_⟩
    · rw [form]; exact fin _ (12 * M) _ (by linarith) (fun k hk => (Z k hk).1) (by linarith)
    · rw [form]; exact fin _ (12 * M) _ (by linarith) (fun k hk => (Z k hk).2.1) (by linarith)
    · rw [form, form, ← smul_sub, ← sum_sub_distrib]
      simp only [← smul_sub]
      exact fin _ (164 * s * M) _ (by linarith) (fun k hk => (Z k hk).2.2.trans (by linarith))
        (by linarith)

end

theorem sq_cmp {E : Type*} [NormedAddCommGroup E] (a b : E) {A d : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A)
    (h : ‖a - b‖ ≤ d) : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * A * d := by
  have h1 := abs_norm_sub_norm_le a b
  have e : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖), mul_comm (2 * A)]
  exact mul_le_mul (h1.trans h) (by linarith) (by positivity) ((norm_nonneg _).trans h)

/-- **`|𝗊_p(V) − 𝗊_p(1)| ≤ 200 s M²`** -/
theorem qd_cmp (H : GrpOK Lg) (V : Link L → G) (S n : ℕ) (hS : 0 < S) (κ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 16) (θ : EE L L Lg.𝔤) (f : FF L L Lg.𝔤) (p : Sites L) (N : ℕ) (hN : n + 1 ≤ N)
    {M s : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s)
    (hsm : ∀ e ∈ linksOf (a := L) (b := L) p, Small Lg θ f e N M)
    (hV : ∀ e ∈ linksOf (a := L) (b := L) p, Near Lg V e N s) :
    |qd Lg V S n κ θ f p - qd Lg (fun _ => 1) S n κ θ f p| ≤ 200 * s * M ^ 2 := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have sM : 0 ≤ s * M := mul_nonneg hs hM
  have hp0 : (p, (0 : Fin 2)) ∈ linksOf p := by simp [linksOf]
  have hp1 : (p, (1 : Fin 2)) ∈ linksOf p := by simp [linksOf]
  have he : ∀ μ : Fin 2, (p, μ) ∈ linksOf (a := L) (b := L) p := by
    intro μ; fin_cases μ
    exacts [hp0, hp1]
  have V1 : ∀ μ : Fin 2, ∀ i ∈ range S,
      |‖vT Lg V S n κ θ f i (p, μ)‖ ^ 2 - ‖vT Lg (fun _ => 1) S n κ θ f i (p, μ)‖ ^ 2|
        ≤ 126 * s * M ^ 2 := by
    intro μ i hi
    have h := dw_cmp Lg V S κ θ f H hS hκ0 hκ1 hM hs (hsm _ (he μ)) (hV _ (he μ)) n (by omega) i
      (mem_range.1 hi)
    have hθ : ‖θ (p, μ)‖ ≤ M := (hsm _ (he μ) (p, μ) (ball_mono _ (Nat.zero_le _)
      (mem_singleton_self _))).1
    have b1 : ‖vT Lg V S n κ θ f i (p, μ)‖ ≤ 3 * M :=
      (norm_add_le _ _).trans (by linarith [h.1])
    have b2 : ‖vT Lg (fun _ => 1) S n κ θ f i (p, μ)‖ ≤ 3 * M :=
      (norm_add_le _ _).trans (by linarith [h.2.1])
    have d : ‖vT Lg V S n κ θ f i (p, μ) - vT Lg (fun _ => 1) S n κ θ f i (p, μ)‖
        ≤ 21 * s * M := by
      unfold vT
      rw [add_sub_add_left_eq_sub]
      exact h.2.2
    exact (sq_cmp _ _ b1 b2 d).trans (le_of_eq (by ring))
  have P1 : ∀ i ∈ range (S + 1),
      |‖pT Lg V S n κ θ f i p‖ ^ 2 - ‖pT Lg (fun _ => 1) S n κ θ f i p‖ ^ 2|
        ≤ 552 * s * M ^ 2 := by
    intro i hi
    have hl : (p, (0 : Fin 2)) ∈ Ball (a := L) (b := L) (p, 0) 0 := mem_singleton_self _
    have hq : p ∈ plaqOf (a := L) (b := L) (p, 0) := by simp [plaqOf]
    have h := phi_cmp Lg V S κ θ f H hS hκ0 hκ1 hM hs (hsm _ hp0) (hV _ hp0) (j := n) (r := 0)
      (by omega) (D := 4 * s * M)
      (w_cmp Lg V S κ θ f H hS hκ0 hκ1 hM hs (hsm _ hp0) (hV _ hp0) n 1 (by omega))
      hl hq i (by have := mem_range.1 hi; omega)
    have eq : ∀ U' : Link L → G, pT Lg U' S n κ θ f i p = PhiF Lg U' S n κ θ f i p := by
      intro U'
      unfold pT PhiF wU
      rw [map_add, map_smul, add_assoc]
      simp only [PiLp.add_apply]
    rw [eq, eq]
    exact (sq_cmp _ _ h.1 h.2.1 (h.2.2.trans (by linarith : 30 * s * M + 4 * (4 * s * M)
      ≤ 46 * s * M))).trans (le_of_eq (by ring))
  unfold qd Sp
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib]
  have t1 : |(1 / (2 * (S : ℝ))) * ∑ i ∈ range S,
      (∑ μ : Fin 2, ‖vT Lg V S n κ θ f i (p, μ)‖ ^ 2
        - ∑ μ : Fin 2, ‖vT Lg (fun _ => 1) S n κ θ f i (p, μ)‖ ^ 2)| ≤ 126 * s * M ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (S : ℝ)))]
    have h : ∀ i ∈ range S, |∑ μ : Fin 2, ‖vT Lg V S n κ θ f i (p, μ)‖ ^ 2
        - ∑ μ : Fin 2, ‖vT Lg (fun _ => 1) S n κ θ f i (p, μ)‖ ^ 2| ≤ 252 * s * M ^ 2 := by
      intro i hi
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [Fin.sum_univ_two]
      exact (add_le_add (V1 0 i hi) (V1 1 i hi)).trans (le_of_eq (by ring))
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h))
      (by positivity)).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  have t2 : |(κ / S) * ∑ i ∈ range (S + 1),
      (wt S i * ‖pT Lg V S n κ θ f i p‖ ^ 2
        - wt S i * ‖pT Lg (fun _ => 1) S n κ θ f i p‖ ^ 2)| ≤ 35 * s * M ^ 2 := by
    have c0 : 0 ≤ κ / (S : ℝ) := div_nonneg hκ0 hSr.le
    have W : ∀ i, 0 ≤ wt S i := fun i => by unfold wt; split_ifs <;> norm_num
    rw [abs_mul, abs_of_nonneg c0]
    have h : ∀ i ∈ range (S + 1), |wt S i * ‖pT Lg V S n κ θ f i p‖ ^ 2
        - wt S i * ‖pT Lg (fun _ => 1) S n κ θ f i p‖ ^ 2| ≤ wt S i * (552 * s * M ^ 2) := by
      intro i hi
      rw [← mul_sub, abs_mul, abs_of_nonneg (W i)]
      exact mul_le_mul_of_nonneg_left (P1 i hi) (W i)
    have ws : ∑ i ∈ range (S + 1), wt S i = S := by
      have h := sp_const S hS 1
      unfold Sp at h
      simpa using h
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h)) c0).trans ?_
    rw [← sum_mul, ws]
    have e : κ / (S : ℝ) * ((S : ℝ) * (552 * s * M ^ 2)) = κ * (552 * s * M ^ 2) := by field_simp
    rw [e]
    have nn : 0 ≤ s * M ^ 2 := mul_nonneg hs (sq_nonneg _)
    nlinarith
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  have nn : 0 ≤ s * M ^ 2 := mul_nonneg hs (sq_nonneg _)
  nlinarith

end UVLean.Eb
