/- Job Eb8b: the kernel `m` of the quadratic part is `KernelOK`. -/
import LongTable.Eb8a
import LongTable.ActionClass

open Finset UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3

namespace UVLean.Eb

/-! ### uniform bounds for `w⁽ⁿ⁾` -/

section bounds
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F)

/-- `w⁽ⁿ⁾` for a general curl -/
noncomputable def wG (S n : ℕ) (κ : ℝ) (θ : E) (f : F) : ℕ → E :=
  extN ((UVLean.QuadMin.Phi L S κ θ f)^[n] (fun _ => 0))

theorem wG_zero (S : ℕ) (κ : ℝ) (θ : E) (f : F) (i : ℕ) : wG L S 0 κ θ f i = 0 := by
  unfold wG extN
  split_ifs <;> rfl

theorem wG_succ (S n : ℕ) (κ : ℝ) (θ : E) (f : F) (i : ℕ) (hi : i ≤ S) :
    wG L S (n + 1) κ θ f i = Rhs L S κ θ f (wG L S n κ θ f) i := by
  unfold wG
  rw [Function.iterate_succ_apply']
  set x := (UVLean.QuadMin.Phi L S κ θ f)^[n] (fun _ => 0)
  have h : i < S + 1 := by omega
  simp only [extN, dite_eq_left h, UVLean.QuadMin.Phi]
  split_ifs with h1
  · rfl
  · unfold Rhs
    rw [sum_eq_zero, smul_zero]
    intro j hj
    have hj' := mem_Ioo.1 hj
    have : gr S i j = 0 := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact gr_zero_left S j
      · have : i = S := by omega
        rw [this]; exact gr_S_left S j hj'.2.le
    rw [this, zero_smul]

theorem wG_ends (S n : ℕ) (κ : ℝ) (θ : E) (f : F) :
    wG L S n κ θ f 0 = 0 ∧ wG L S n κ θ f S = 0 := by
  cases n with
  | zero => exact ⟨wG_zero L S κ θ f 0, wG_zero L S κ θ f S⟩
  | succ n =>
    rw [wG_succ L S n κ θ f 0 (Nat.zero_le _), wG_succ L S n κ θ f S le_rfl]
    unfold Rhs
    constructor
    · rw [sum_eq_zero, smul_zero]
      intro j _; rw [gr_zero_left, zero_smul]
    · rw [sum_eq_zero, smul_zero]
      intro j hj; rw [gr_S_left S j (mem_Ioo.1 hj).2.le, zero_smul]

theorem gr_diff (S i j : ℕ) (hS : 0 < S) (hi : i + 1 ≤ S) (hj : j ≤ S) :
    |(S : ℝ) * (gr S (i + 1) j - gr S i j)| ≤ 1 / S := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ S → |a / (S : ℝ) ^ 2| ≤ 1 / S := by
    intro a a0 a1
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hSr]
    nlinarith
  rcases le_or_gt j i with h | h
  · have e : (S : ℝ) * (gr S (i + 1) j - gr S i j) = -((j : ℝ) / (S : ℝ) ^ 2) := by
      unfold gr
      rw [min_eq_right (by omega : j ≤ i + 1), min_eq_right h,
        max_eq_left (by omega : j ≤ i + 1), max_eq_left h]
      push_cast; field_simp; ring
    rw [e, abs_neg]
    exact key _ (Nat.cast_nonneg _) (by exact_mod_cast hj)
  · have e : (S : ℝ) * (gr S (i + 1) j - gr S i j) = ((S : ℝ) - j) / (S : ℝ) ^ 2 := by
      unfold gr
      rw [min_eq_left (by omega : i + 1 ≤ j), min_eq_left h.le,
        max_eq_right (by omega : i + 1 ≤ j), max_eq_right h.le]
      push_cast; field_simp; ring
    rw [e]
    have : (j : ℝ) ≤ S := by exact_mod_cast hj
    exact key _ (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])

variable (hL : ∀ y, ‖L y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2) {S : ℕ} (hS : 2 ≤ S) {κ : ℝ} (hκ0 : 0 ≤ κ)
  (hκ1 : κ ≤ 1 / 16) (θ : E) (f : F)

include hL in
theorem L_three (y : E) : ‖L y‖ ≤ 3 * ‖y‖ := by
  have h := hL y
  have : ‖L y‖ ^ 2 ≤ (3 * ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
  exact le_of_sq_le_sq this (by positivity)

include hL in
theorem Ls_three (v : F) : ‖Ls L v‖ ≤ 3 * ‖v‖ := by
  have h := adj_sq L hL v
  have : ‖Ls L v‖ ^ 2 ≤ (3 * ‖v‖) ^ 2 := by nlinarith [norm_nonneg v]
  exact le_of_sq_le_sq this (by positivity)

include hL in
theorem Phi_norm (w : E) (j : ℕ) (hj : j ≤ S) (hw : ‖w‖ ≤ ‖θ‖ + ‖f‖) :
    ‖f + ((j : ℝ) / S) • L θ + L w‖ ≤ 7 * (‖θ‖ + ‖f‖) := by
  have s1 : ‖((j : ℝ) / S) • L θ‖ ≤ 3 * ‖θ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : (j : ℝ) / S ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) (Nat.cast_nonneg _)
    calc (j : ℝ) / S * ‖L θ‖ ≤ 1 * ‖L θ‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ ≤ 3 * ‖θ‖ := by rw [one_mul]; exact L_three L hL θ
  have s2 := L_three L hL w
  have := norm_add₃_le (a := f) (b := ((j : ℝ) / S) • L θ) (c := L w)
  linarith [norm_nonneg θ, norm_nonneg f]

include hL hS hκ0 hκ1 in
theorem wG_norm (n i : ℕ) (hi : i ≤ S) : ‖wG L S n κ θ f i‖ ≤ ‖θ‖ + ‖f‖ := by
  have M0 : 0 ≤ ‖θ‖ + ‖f‖ := by positivity
  induction n generalizing i with
  | zero => rw [wG_zero, norm_zero]; exact M0
  | succ n ih =>
    rw [wG_succ L S n κ θ f i hi]
    unfold Rhs
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have h : ‖∑ j ∈ Ioo 0 S, gr S i j • Ls L (f + ((j : ℝ) / S) • L θ + L (wG L S n κ θ f j))‖
        ≤ (1 / 8) * (21 * (‖θ‖ + ‖f‖)) := by
      refine (norm_sum_le _ _).trans ?_
      have t : ∀ j ∈ Ioo 0 S, ‖gr S i j • Ls L (f + ((j : ℝ) / S) • L θ + L (wG L S n κ θ f j))‖
          ≤ gr S i j * (21 * (‖θ‖ + ‖f‖)) := by
        intro j hj
        have hj' := (mem_Ioo.1 hj).2.le
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (gr_nonneg S i j hi hj')]
        refine mul_le_mul_of_nonneg_left ?_ (gr_nonneg S i j hi hj')
        refine (Ls_three L hL _).trans ?_
        have := Phi_norm L hL θ f (wG L S n κ θ f j) j hj' (ih j hj')
        linarith
      refine (sum_le_sum t).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (gr_sum_Ioo_le S i (by omega) hi) (by positivity)
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    nlinarith

include hL hS hκ0 hκ1 in
theorem wG_diff (n i : ℕ) (hi : i + 1 ≤ S) :
    ‖(S : ℝ) • (wG L S n κ θ f (i + 1) - wG L S n κ θ f i)‖ ≤ 3 * (‖θ‖ + ‖f‖) := by
  have M0 : 0 ≤ ‖θ‖ + ‖f‖ := by positivity
  have hSr : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  cases n with
  | zero => rw [wG_zero, wG_zero, sub_zero, smul_zero, norm_zero]; positivity
  | succ n =>
    rw [wG_succ L S n κ θ f (i + 1) hi, wG_succ L S n κ θ f i (by omega)]
    set v : ℕ → E := fun j => Ls L (f + ((j : ℝ) / S) • L θ + L (wG L S n κ θ f j)) with hv
    have e : (S : ℝ) • (Rhs L S κ θ f (wG L S n κ θ f) (i + 1) - Rhs L S κ θ f (wG L S n κ θ f) i)
        = (-(2 * κ)) • ∑ j ∈ Ioo 0 S, ((S : ℝ) * (gr S (i + 1) j - gr S i j)) • v j := by
      unfold Rhs
      rw [← smul_sub, ← sum_sub_distrib, smul_comm, smul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [← sub_smul, smul_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have h : ‖∑ j ∈ Ioo 0 S, ((S : ℝ) * (gr S (i + 1) j - gr S i j)) • v j‖
        ≤ 21 * (‖θ‖ + ‖f‖) := by
      refine (norm_sum_le _ _).trans ?_
      have t : ∀ j ∈ Ioo 0 S, ‖((S : ℝ) * (gr S (i + 1) j - gr S i j)) • v j‖
          ≤ 1 / S * (21 * (‖θ‖ + ‖f‖)) := by
        intro j hj
        have hj' := (mem_Ioo.1 hj).2.le
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul (gr_diff S i j (by omega) hi hj') ?_ (norm_nonneg _) (by positivity)
        refine (Ls_three L hL _).trans ?_
        have := Phi_norm L hL θ f (wG L S n κ θ f j) j hj' (wG_norm L hL hS hκ0 hκ1 θ f n j hj')
        linarith
      refine (sum_le_sum t).trans ?_
      rw [sum_const, Nat.card_Ioo, nsmul_eq_mul]
      have c : ((S - 0 - 1 : ℕ) : ℝ) ≤ S := by exact_mod_cast (by omega : S - 0 - 1 ≤ S)
      calc ((S - 0 - 1 : ℕ) : ℝ) * (1 / S * (21 * (‖θ‖ + ‖f‖)))
          ≤ S * (1 / S * (21 * (‖θ‖ + ‖f‖))) := mul_le_mul_of_nonneg_right c (by positivity)
        _ = 21 * (‖θ‖ + ‖f‖) := by field_simp
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    nlinarith

include hL hS hκ0 hκ1 in
/-- **upper bound**, uniform in `n` and `S` -/
theorem Qfun_le (n : ℕ) : Qfun L S κ θ f (wG L S n κ θ f) ≤ 24 * (‖θ‖ ^ 2 + ‖f‖ ^ 2) := by
  have M0 : 0 ≤ ‖θ‖ + ‖f‖ := by positivity
  have hSr : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  set M := ‖θ‖ + ‖f‖ with hM
  have t1 : ∑ i ∈ range S, ‖θ + (S : ℝ) • (wG L S n κ θ f (i + 1) - wG L S n κ θ f i)‖ ^ 2
      ≤ S * (16 * M ^ 2) := by
    have : ∀ i ∈ range S, ‖θ + (S : ℝ) • (wG L S n κ θ f (i + 1) - wG L S n κ θ f i)‖ ^ 2
        ≤ 16 * M ^ 2 := by
      intro i hi
      have h := wG_diff L hL hS hκ0 hκ1 θ f n i (by have := mem_range.1 hi; omega)
      have h' : ‖θ + (S : ℝ) • (wG L S n κ θ f (i + 1) - wG L S n κ θ f i)‖ ≤ 4 * M := by
        refine (norm_add_le _ _).trans ?_
        linarith [norm_nonneg f]
      calc _ ≤ (4 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h' 2
        _ = 16 * M ^ 2 := by ring
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have t2 : Sp S (fun i => ‖f + L (((i : ℝ) / S) • θ + wG L S n κ θ f i)‖ ^ 2)
      ≤ S * (49 * M ^ 2) := by
    rw [← sp_const S (by omega) (49 * M ^ 2)]
    refine sp_mono S fun i hi => ?_
    have h := Phi_norm L hL θ f (wG L S n κ θ f i) i hi (wG_norm L hL hS hκ0 hκ1 θ f n i hi)
    rw [map_add, map_smul, ← add_assoc]
    calc _ ≤ (7 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = 49 * M ^ 2 := by ring
  unfold Qfun
  have a := mul_le_mul_of_nonneg_left t1 (by positivity : (0 : ℝ) ≤ 1 / (2 * (S : ℝ)))
  have b := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ κ / S)
  have a' : 1 / (2 * (S : ℝ)) * (S * (16 * M ^ 2)) = 8 * M ^ 2 := by field_simp; ring
  have b' : κ / S * (S * (49 * M ^ 2)) = 49 * κ * M ^ 2 := by field_simp
  have c : 49 * κ * M ^ 2 ≤ 4 * M ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have d : M ^ 2 ≤ 2 * (‖θ‖ ^ 2 + ‖f‖ ^ 2) := by
    rw [hM]; nlinarith [sq_nonneg (‖θ‖ - ‖f‖)]
  linarith

end bounds

/-! ### the two bounds on `ℤ²` -/

theorem Bz_bounds (S n : ℕ) (hS : 2 ≤ S) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (d : Dat) :
    (1 / 4) * ip d.1 d.1 + (κ / 2) * ip d.2 d.2 ≤ Bz S n κ d d ∧
    Bz S n κ d d ≤ 24 * (ip d.1 d.1 + ip d.2 d.2) := by
  obtain ⟨N, hN, h1, h2, hv, hp⟩ := good_torus S n κ d
  haveI : NeZero N := ⟨by omega⟩
  rw [Bz_eq_Qfun S n κ d N hv hp, ← push_norm _ _ h1, ← push_norm _ _ h2]
  have e : wT N S n κ (push (ptl N) d.1) (push (pt N) d.2)
      = wG (LT N) S n κ (push (ptl N) d.1) (push (pt N) d.2) := rfl
  rw [e]
  refine ⟨?_, Qfun_le (LT N) (LT_bound N) hS hκ0 hκ1 _ _ n⟩
  have w := wG_ends (LT N) S n κ (push (ptl N) d.1) (push (pt N) d.2)
  exact quad_lower (LT N) (LT_bound N) hS _ _ _ w.1 w.2 hκ0 hκ1

/-! ### translations -/

def sh (a : Z2) (l : Lk) : Lk := (l.1 + a, l.2)

theorem md_add {α β : Type} (g : α → β) (x y : α →₀ ℝ) :
    Finsupp.mapDomain g (x + y) = Finsupp.mapDomain g x + Finsupp.mapDomain g y :=
  map_add (Finsupp.lmapDomain ℝ ℝ g) x y
theorem md_sub {α β : Type} (g : α → β) (x y : α →₀ ℝ) :
    Finsupp.mapDomain g (x - y) = Finsupp.mapDomain g x - Finsupp.mapDomain g y :=
  map_sub (Finsupp.lmapDomain ℝ ℝ g) x y
theorem md_neg {α β : Type} (g : α → β) (x : α →₀ ℝ) :
    Finsupp.mapDomain g (-x) = -Finsupp.mapDomain g x :=
  map_neg (Finsupp.lmapDomain ℝ ℝ g) x

noncomputable def tr (a : Z2) : Dat →ₗ[ℝ] Dat :=
  (Finsupp.lmapDomain ℝ ℝ (sh a)).prodMap (Finsupp.lmapDomain ℝ ℝ (· + a))

theorem Lz_tr (a : Z2) (y : Lk →₀ ℝ) :
    Lz (Finsupp.mapDomain (sh a) y) = Finsupp.mapDomain (· + a) (Lz y) := by
  have h : Lz ∘ₗ Finsupp.lmapDomain ℝ ℝ (sh a) = Finsupp.lmapDomain ℝ ℝ (· + a) ∘ₗ Lz := by
    refine Finsupp.lhom_ext fun l r => ?_
    have e : Finsupp.single l r = r • Finsupp.single l (1 : ℝ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Lz, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, Finsupp.lmapDomain_apply]
    obtain ⟨x, μ⟩ := l
    unfold colL sh
    split_ifs <;> simp only [md_sub, Finsupp.mapDomain_single, sub_add_eq_add_sub]
  exact congrArg (fun m => m y) h

theorem Az_tr (a : Z2) (f : Z2 →₀ ℝ) :
    Az (Finsupp.mapDomain (· + a) f) = Finsupp.mapDomain (sh a) (Az f) := by
  have h : Az ∘ₗ Finsupp.lmapDomain ℝ ℝ (· + a) = Finsupp.lmapDomain ℝ ℝ (sh a) ∘ₗ Az := by
    refine Finsupp.lhom_ext fun z r => ?_
    have e : Finsupp.single z r = r • Finsupp.single z (1 : ℝ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Az, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul]
    unfold colA
    simp only [Finsupp.lmapDomain_apply, md_sub, md_add, Finsupp.mapDomain_single, sh, add_right_comm]
  exact congrArg (fun m => m f) h

theorem wz_tr (S n : ℕ) (κ : ℝ) (a : Z2) (d : Dat) (i : ℕ) :
    wz S κ n i (tr a d) = Finsupp.mapDomain (sh a) (wz S κ n i d) := by
  induction n generalizing i with
  | zero => simp [wz]
  | succ n ih =>
    rw [wz]
    split_ifs with h
    · simp only [LinearMap.smul_apply, LinearMap.sum_apply, ← Finsupp.lmapDomain_apply ℝ ℝ,
        map_smul, map_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      congr 1
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.snd_apply, LinearMap.fst_apply, ih j]
      simp only [tr, LinearMap.prodMap_apply, Finsupp.lmapDomain_apply, Lz_tr]
      rw [← Finsupp.mapDomain_smul, ← Finsupp.mapDomain_add, ← Finsupp.mapDomain_add, Az_tr]
    · simp

theorem vz_tr (S n : ℕ) (κ : ℝ) (a : Z2) (d : Dat) (i : ℕ) :
    vz S n κ i (tr a d) = Finsupp.mapDomain (sh a) (vz S n κ i d) := by
  simp only [vz, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.fst_apply, wz_tr]
  simp only [tr, LinearMap.prodMap_apply, ← Finsupp.lmapDomain_apply ℝ ℝ, map_add, map_smul,
    map_sub]

theorem pz_tr (S n : ℕ) (κ : ℝ) (a : Z2) (d : Dat) (i : ℕ) :
    pz S n κ i (tr a d) = Finsupp.mapDomain (· + a) (pz S n κ i d) := by
  simp only [pz, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.snd_apply, LinearMap.fst_apply, wz_tr]
  simp only [tr, LinearMap.prodMap_apply, Finsupp.lmapDomain_apply]
  rw [← Finsupp.lmapDomain_apply ℝ ℝ (sh a) d.1, ← map_smul, Finsupp.lmapDomain_apply,
    ← Finsupp.mapDomain_add, Lz_tr, ← Finsupp.mapDomain_add]

theorem ip_map {α β : Type} (g : α → β) (hg : Function.Injective g) (x y : α →₀ ℝ) :
    ip (Finsupp.mapDomain g x) (Finsupp.mapDomain g y) = ip x y := by
  rw [ip_apply, ip_apply, Finsupp.sum_mapDomain_index_inj hg]
  have k : ∀ a, Finsupp.mapDomain g y (g a) = y a := fun a =>
    Finsupp.mapDomain_apply' Set.univ y (Set.subset_univ _) hg.injOn (Set.mem_univ a)
  simp only [k]

theorem Bz_tr (S n : ℕ) (κ : ℝ) (a : Z2) (d d' : Dat) :
    Bz S n κ (tr a d) (tr a d') = Bz S n κ d d' := by
  have i1 : Function.Injective (sh a) := by
    intro x y h
    simp only [sh, Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  have i2 : Function.Injective (fun z : Z2 => z + a) := add_left_injective a
  simp only [Bz, vz_tr, pz_tr, ip_map _ i1, ip_map _ i2]

/-! ### unit data -/

/-- the data of one unit of `φ` at a plaquette of type `I` over `z`: `I = 0` is the spatial field `F`,
`I = 1,2` are the temporal plaquettes, which carry `−θ` -/
noncomputable def δd : Fin 3 → Z2 → Dat
  | 0, z => (0, Finsupp.single z 1)
  | 1, z => (-Finsupp.single (z, 0) 1, 0)
  | 2, z => (-Finsupp.single (z, 1) 1, 0)

noncomputable def IP (d d' : Dat) : ℝ := ip d.1 d'.1 + ip d.2 d'.2

theorem IP_δ (I J : Fin 3) (z z' : Z2) : IP (δd I z) (δd J z') = if I = J ∧ z = z' then 1 else 0 := by
  classical
  unfold IP
  fin_cases I <;> fin_cases J <;> simp [δd, ip_single]

theorem tr_δ (a : Z2) (I : Fin 3) (z : Z2) : tr a (δd I z) = δd I (z + a) := by
  fin_cases I <;>
    simp [δd, tr, sh, LinearMap.prodMap_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      md_neg]

/-! ### locality: doubled coordinates -/

def pos (l : Lk) : Z2 := if l.2 = 0 then (2 * l.1.1 + 1, 2 * l.1.2) else (2 * l.1.1, 2 * l.1.2 + 1)
def posP (z : Z2) : Z2 := (2 * z.1 + 1, 2 * z.2 + 1)
def d1 (a b : Z2) : ℤ := |a.1 - b.1| + |a.2 - b.2|

theorem d1_tri (a b c : Z2) : d1 a c ≤ d1 a b + d1 b c := by
  unfold d1
  have := abs_sub_le a.1 b.1 c.1
  have := abs_sub_le a.2 b.2 c.2
  omega

theorem d1_comm (a b : Z2) : d1 a b = d1 b a := by
  unfold d1; rw [abs_sub_comm a.1, abs_sub_comm a.2]

noncomputable def VL (c : Z2) (r : ℤ) : Submodule ℝ (Lk →₀ ℝ) :=
  Finsupp.supported ℝ ℝ {l | d1 (pos l) c ≤ r}
noncomputable def VP (c : Z2) (r : ℤ) : Submodule ℝ (Z2 →₀ ℝ) :=
  Finsupp.supported ℝ ℝ {z | d1 (posP z) c ≤ r}

theorem VL_mono {c : Z2} {r r' : ℤ} (h : r ≤ r') : VL c r ≤ VL c r' :=
  Finsupp.supported_mono (fun _ hl => le_trans (α := ℤ) hl h)
theorem VP_mono {c : Z2} {r r' : ℤ} (h : r ≤ r') : VP c r ≤ VP c r' :=
  Finsupp.supported_mono (fun _ hl => le_trans (α := ℤ) hl h)

theorem adj_pos (z : Z2) (l : Lk)
    (h : if l.2 = 0 then z = l.1 ∨ z = l.1 - u1 else z = l.1 ∨ z = l.1 - u0) :
    d1 (posP z) (pos l) ≤ 1 := by
  unfold d1 posP pos
  split_ifs at h ⊢ <;> rcases h with rfl | rfl <;>
    simp only [u0, u1, Prod.fst_sub, Prod.snd_sub, Int.abs_eq_natAbs] <;> omega

theorem colL_mem (c : Z2) (r : ℤ) (l : Lk) (h : d1 (pos l) c ≤ r) : colL l ∈ VP c (r + 1) := by
  have m : ∀ z : Z2, (if l.2 = 0 then z = l.1 ∨ z = l.1 - u1 else z = l.1 ∨ z = l.1 - u0) →
      Finsupp.single z (1 : ℝ) ∈ VP c (r + 1) := by
    intro z hz
    refine Finsupp.single_mem_supported ℝ 1 ?_
    have a := d1_tri (posP z) (pos l) c
    have b := adj_pos z l hz
    show d1 (posP z) c ≤ r + 1
    omega
  unfold colL
  split_ifs with h0
  · exact Submodule.sub_mem _ (m _ (by rw [ite_eq_left h0]; exact Or.inl rfl))
      (m _ (by rw [ite_eq_left h0]; exact Or.inr rfl))
  · exact Submodule.sub_mem _ (m _ (by rw [ite_eq_right h0]; exact Or.inr rfl))
      (m _ (by rw [ite_eq_right h0]; exact Or.inl rfl))

theorem colA_mem (c : Z2) (r : ℤ) (z : Z2) (h : d1 (posP z) c ≤ r) : colA z ∈ VL c (r + 1) := by
  have m : ∀ l : Lk, d1 (posP z) (pos l) ≤ 1 → Finsupp.single l (1 : ℝ) ∈ VL c (r + 1) := by
    intro l hl
    refine Finsupp.single_mem_supported ℝ 1 ?_
    have a := d1_tri (pos l) (posP z) c
    rw [d1_comm (pos l) (posP z)] at a
    show d1 (pos l) c ≤ r + 1
    omega
  have k : ∀ l : Lk, l = (z, 0) ∨ l = (z + u0, 1) ∨ l = (z + u1, 0) ∨ l = (z, 1) →
      d1 (posP z) (pos l) ≤ 1 := by
    intro l hl
    rcases hl with rfl | rfl | rfl | rfl <;>
      simp only [d1, posP, pos, u0, u1, Prod.fst_add, Prod.snd_add, Fin.isValue, one_ne_zero,
        ↓reduceIte, Int.abs_eq_natAbs] <;> omega
  unfold colA
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (m _ (k _ ?_))
    (m _ (k _ ?_))) (m _ (k _ ?_))) (m _ (k _ ?_))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem Lz_mem {c : Z2} {r : ℤ} {y : Lk →₀ ℝ} (h : y ∈ VL c r) : Lz y ∈ VP c (r + 1) := by
  rw [Lz, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (colL_mem c r l (h hl))

theorem Az_mem {c : Z2} {r : ℤ} {f : Z2 →₀ ℝ} (h : f ∈ VP c r) : Az f ∈ VL c (r + 1) := by
  rw [Az, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (colA_mem c r z (h hz))

/-- **finite propagation**: `w⁽ᵏ⁾` moves at most `2k` doubled steps -/
theorem wz_mem (S : ℕ) (κ : ℝ) (c : Z2) (d : Dat) (h1 : d.1 ∈ VL c 0) (h2 : d.2 ∈ VP c 1)
    (k i : ℕ) : wz S κ k i d ∈ VL c (2 * k) := by
  induction k generalizing i with
  | zero => simp [wz]
  | succ k ih =>
    rw [wz]
    split_ifs
    · simp only [LinearMap.smul_apply, LinearMap.sum_apply]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.snd_apply, LinearMap.fst_apply]
      have p : d.2 + ((j : ℝ) / S) • Lz d.1 + Lz (wz S κ k j d) ∈ VP c (2 * k + 1) := by
        refine Submodule.add_mem _ (Submodule.add_mem _ (VP_mono (by omega) h2)
          (Submodule.smul_mem _ _ (VP_mono (by omega) (Lz_mem h1)))) (Lz_mem (ih j))
      exact VL_mono (by push_cast; omega) (Az_mem p)
    · simp

theorem ip_disj {α : Type} {s t : Set α} {x y : α →₀ ℝ} (hx : x ∈ Finsupp.supported ℝ ℝ s)
    (hy : y ∈ Finsupp.supported ℝ ℝ t) (h : ∀ a, a ∈ s → a ∈ t → False) : ip x y = 0 := by
  rw [ip_apply]
  refine sum_eq_zero fun a ha => ?_
  have : y a = 0 := by
    by_contra c
    exact h a (hx ha) (hy (Finsupp.mem_support_iff.2 c))
  show x a * y a = 0
  rw [this, mul_zero]

theorem Bz_far (S n : ℕ) (κ : ℝ) (c c' : Z2) (d d' : Dat) (h1 : d.1 ∈ VL c 0) (h2 : d.2 ∈ VP c 1)
    (h1' : d'.1 ∈ VL c' 0) (h2' : d'.2 ∈ VP c' 1) (far : 4 * (n : ℤ) + 2 < d1 c c') :
    Bz S n κ d d' = 0 := by
  have v : ∀ (c : Z2) (d : Dat), d.1 ∈ VL c 0 → d.2 ∈ VP c 1 → ∀ i, vz S n κ i d ∈ VL c (2 * n) := by
    intro c d h1 h2 i
    simp only [vz, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.fst_apply]
    exact Submodule.add_mem _ (VL_mono (by omega) h1) (Submodule.smul_mem _ _
      (Submodule.sub_mem _ (wz_mem S κ c d h1 h2 n _) (wz_mem S κ c d h1 h2 n _)))
  have p : ∀ (c : Z2) (d : Dat), d.1 ∈ VL c 0 → d.2 ∈ VP c 1 → ∀ i,
      pz S n κ i d ∈ VP c (2 * n + 1) := by
    intro c d h1 h2 i
    simp only [pz, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.snd_apply, LinearMap.fst_apply]
    exact Submodule.add_mem _ (VP_mono (by omega) h2) (Lz_mem (Submodule.add_mem _
      (Submodule.smul_mem _ _ (VL_mono (by omega) h1)) (wz_mem S κ c d h1 h2 n _)))
  have zv : ∀ i, ip (vz S n κ i d) (vz S n κ i d') = 0 := by
    intro i
    refine ip_disj (v c d h1 h2 i) (v c' d' h1' h2' i) fun l a b => ?_
    have t := d1_tri c (pos l) c'
    rw [d1_comm c (pos l)] at t
    have a' : d1 (pos l) c ≤ 2 * n := a
    have b' : d1 (pos l) c' ≤ 2 * n := b
    omega
  have zp : ∀ i, ip (pz S n κ i d) (pz S n κ i d') = 0 := by
    intro i
    refine ip_disj (p c d h1 h2 i) (p c' d' h1' h2' i) fun z a b => ?_
    have t := d1_tri c (posP z) c'
    rw [d1_comm c (posP z)] at t
    have a' : d1 (posP z) c ≤ 2 * n + 1 := a
    have b' : d1 (posP z) c' ≤ 2 * n + 1 := b
    omega
  simp [Bz, zv, zp, Sp]

/-- the centre of a unit datum -/
def cen : Fin 3 → Z2 → Z2
  | 0, z => posP z
  | 1, z => pos (z, 0)
  | 2, z => pos (z, 1)

theorem δ_mem (I : Fin 3) (z : Z2) : (δd I z).1 ∈ VL (cen I z) 0 ∧ (δd I z).2 ∈ VP (cen I z) 1 := by
  have zero : ∀ c : Z2, d1 c c = 0 := fun c => by simp [d1]
  fin_cases I
  · refine ⟨Submodule.zero_mem _, Finsupp.single_mem_supported ℝ 1 ?_⟩
    show d1 (posP z) (posP z) ≤ 1
    rw [zero]; norm_num
  · refine ⟨Submodule.neg_mem _ (Finsupp.single_mem_supported ℝ 1 ?_), Submodule.zero_mem _⟩
    show d1 (pos (z, 0)) (pos (z, 0)) ≤ 0
    rw [zero]
  · refine ⟨Submodule.neg_mem _ (Finsupp.single_mem_supported ℝ 1 ?_), Submodule.zero_mem _⟩
    show d1 (pos (z, 1)) (pos (z, 1)) ≤ 0
    rw [zero]

theorem cen_far (I J : Fin 3) (y : Z2) : 2 * (|y.1| + |y.2|) - 2 ≤ d1 (cen I 0) (cen J y) := by
  fin_cases I <;> fin_cases J <;>
    simp only [cen, pos, posP, d1, Fin.isValue, one_ne_zero, ↓reduceIte, Prod.fst_zero,
      Prod.snd_zero, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Int.abs_eq_natAbs] <;> omega

/-! ### the kernel -/

/-- **the kernel `m`**: twice the coefficient matrix of `𝒬¹`; direction `2` is time -/
noncomputable def mK (S n : ℕ) (κ : ℝ) : Fin 3 → Fin 3 → (Fin 3 → ℤ) → ℝ :=
  fun I J d => if d 2 = 0 then 2 * Bz S n κ (δd I 0) (δd J (d 0, d 1)) else 0

theorem mK_range (S n : ℕ) (κ : ℝ) (R : ℕ) (hR : 2 * n + 4 ≤ R) (I J : Fin 3) (d : Fin 3 → ℤ)
    (h : R < supNorm d) : mK S n κ I J d = 0 := by
  unfold mK
  split_ifs with h2
  · have big : (R : ℤ) < |d 0| + |d 1| := by
      unfold supNorm at h
      obtain ⟨i, _, hi⟩ := Finset.lt_sup_iff.1 h
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · have := abs_nonneg (d 1); rw [Int.abs_eq_natAbs (d 0)]; omega
      · have := abs_nonneg (d 0); rw [Int.abs_eq_natAbs (d 1)]; omega
      · rw [h2] at hi; simp at hi
    rw [Bz_far S n κ (cen I 0) (cen J (d 0, d 1)) _ _ (δ_mem I 0).1 (δ_mem I 0).2 (δ_mem J _).1
      (δ_mem J _).2, mul_zero]
    have := cen_far I J (d 0, d 1)
    simp only at this
    omega
  · rfl

theorem mK_shift (S n : ℕ) (κ : ℝ) (I J : Fin 3) (y y' : Z2) :
    Bz S n κ (δd I 0) (δd J (y' - y)) = Bz S n κ (δd I y) (δd J y') := by
  rw [← Bz_tr S n κ y (δd I 0), tr_δ, tr_δ, zero_add, sub_add_cancel]

theorem mK_symm (S n : ℕ) (κ : ℝ) (I J : Fin 3) (d : Fin 3 → ℤ) :
    mK S n κ I J d = mK S n κ J I (-d) := by
  unfold mK
  simp only [Pi.neg_apply, neg_eq_zero]
  split_ifs
  · congr 1
    have e : ((-d 0, -d 1) : Z2) = 0 - (d 0, d 1) := by simp
    rw [e, mK_shift, Bz_comm]
  · rfl

theorem mK_finite (S n : ℕ) (κ : ℝ) :
    (Function.support fun x : Fin 3 × Fin 3 × (Fin 3 → ℤ) => mK S n κ x.1 x.2.1 x.2.2).Finite := by
  set T : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset (fun _ => Finset.Icc (-(2 * n + 4 : ℤ)) (2 * n + 4)) with hT
  refine (Set.finite_univ.prod (Set.finite_univ.prod T.finite_toSet)).subset ?_
  rintro ⟨I, J, d⟩ hx
  refine ⟨Set.mem_univ _, Set.mem_univ _, ?_⟩
  dsimp only
  replace hx : mK S n κ I J d ≠ 0 := hx
  have h : supNorm d ≤ 2 * n + 4 := by
    by_contra c
    exact hx (mK_range S n κ (2 * n + 4) le_rfl I J d (by omega))
  rw [mem_coe, hT, Fintype.mem_piFinset]
  intro i
  have : (d i).natAbs ≤ 2 * n + 4 :=
    le_trans (Finset.le_sup (f := fun i => (d i).natAbs) (mem_univ i)) h
  rw [Finset.mem_Icc]
  rcases Int.natAbs_eq (d i) with e | e <;> omega

/-! ### the form on `ℤ³` -/

abbrev Key := (Fin 3 → ℤ) × Fin 3
def xy (p : Key) : Z2 := (p.1 0, p.1 1)

/-- the fields `(θ, F)` of the time slice `t` -/
noncomputable def slice (t : ℤ) (φ : Key →₀ ℝ) : Dat :=
  ∑ p ∈ φ.support with p.1 2 = t, φ p • δd p.2 (xy p)

def times (φ : Key →₀ ℝ) : Finset ℤ := φ.support.image fun p => p.1 2

theorem kernelForm_sum (m : Fin 3 → Fin 3 → (Fin 3 → ℤ) → ℝ) (φ : Key →₀ ℝ) :
    kernelForm m φ = ∑ p ∈ φ.support, ∑ q ∈ φ.support, φ p * φ q * m p.2 q.2 (q.1 - p.1) := by
  classical
  set s := φ.support with hs
  set Y := s.image Prod.fst with hY
  have out : ∀ (y : Fin 3 → ℤ) (J : Fin 3), y ∉ Y → φ (y, J) = 0 := by
    intro y J hy
    refine Finsupp.notMem_support_iff.1 fun h => hy ?_
    exact mem_image.2 ⟨(y, J), h, rfl⟩
  have inner : ∀ (z : Fin 3 → ℤ) (I J : Fin 3),
      ∑ᶠ d : Fin 3 → ℤ, m I J d * φ (z, I) * φ (z + d, J)
        = ∑ y ∈ Y, m I J (y - z) * φ (z, I) * φ (y, J) := by
    intro z I J
    have e : ∑ᶠ d : Fin 3 → ℤ, m I J d * φ (z, I) * φ (z + d, J)
        = ∑ᶠ y : Fin 3 → ℤ, m I J (y - z) * φ (z, I) * φ (y, J) := by
      refine finsum_eq_of_bijective (fun d => z + d) (Equiv.addLeft z).bijective fun d => ?_
      rw [add_sub_cancel_left]
    rw [e]
    refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
    by_contra c
    exact hy (by simp only [out y J c, mul_zero])
  unfold kernelForm
  simp only [inner]
  have outer : Function.support (fun z : Fin 3 → ℤ => ∑ I : Fin 3, ∑ J : Fin 3,
      ∑ y ∈ Y, m I J (y - z) * φ (z, I) * φ (y, J)) ⊆ (Y : Set _) := by
    intro z hz
    by_contra c
    exact hz (by simp [out z _ c])
  rw [finsum_eq_sum_of_support_subset _ outer]
  have sub : s ⊆ Y ×ˢ (univ : Finset (Fin 3)) := fun p hp =>
    mem_product.2 ⟨mem_image_of_mem _ hp, mem_univ _⟩
  have re : ∀ g : Key → ℝ, (∀ p, p ∉ s → g p = 0) → ∑ p ∈ s, g p = ∑ z ∈ Y, ∑ I, g (z, I) := by
    intro g hg
    rw [sum_subset sub (fun p _ hp => hg p hp), sum_product]
  rw [re (fun p => ∑ q ∈ s, φ p * φ q * m p.2 q.2 (q.1 - p.1))]
  · refine sum_congr rfl fun z _ => sum_congr rfl fun I _ => ?_
    rw [re (fun q => φ (z, I) * φ q * m I q.2 (q.1 - z))]
    · rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun J _ => by ring
    · intro q hq
      rw [Finsupp.notMem_support_iff.1 hq]; ring
  · intro p hp
    rw [Finsupp.notMem_support_iff.1 hp]
    exact sum_eq_zero fun q _ => by ring

theorem by_time (φ : Key →₀ ℝ) (G : Key → Key → ℝ) :
    (∑ p ∈ φ.support, ∑ q ∈ φ.support, if q.1 2 = p.1 2 then G p q else 0)
      = ∑ t ∈ times φ, ∑ p ∈ φ.support with p.1 2 = t, ∑ q ∈ φ.support with q.1 2 = t, G p q := by
  rw [times, ← sum_fiberwise_of_maps_to (g := fun p : Key => p.1 2)
    (t := φ.support.image fun p => p.1 2) (fun p hp => mem_image_of_mem _ hp)]
  refine sum_congr rfl fun t _ => sum_congr rfl fun p hp => ?_
  rw [(mem_filter.1 hp).2, sum_filter]

/-- **`m` is twice the coefficient matrix**: the form on `ℤ³` is `2 Σ_t 𝒬¹(F_t, θ_t)` -/
theorem kernelForm_mK (S n : ℕ) (κ : ℝ) (φ : Key →₀ ℝ) :
    kernelForm (mK S n κ) φ = 2 * ∑ t ∈ times φ, Bz S n κ (slice t φ) (slice t φ) := by
  rw [kernelForm_sum]
  have e : ∀ p q : Key, φ p * φ q * mK S n κ p.2 q.2 (q.1 - p.1)
      = if q.1 2 = p.1 2 then 2 * (φ p * φ q * Bz S n κ (δd p.2 (xy p)) (δd q.2 (xy q))) else 0 := by
    intro p q
    unfold mK
    simp only [Pi.sub_apply, sub_eq_zero]
    have k : ((q.1 0 - p.1 0, q.1 1 - p.1 1) : Z2) = xy q - xy p := rfl
    rw [k, mK_shift]
    split_ifs <;> ring
  simp only [e]
  rw [by_time φ, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← BzL_apply]
  unfold slice
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, BzL_apply,
    mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring

theorem sqNorm_slices (φ : Key →₀ ℝ) :
    Lat3.sqNorm φ = ∑ t ∈ times φ, IP (slice t φ) (slice t φ) := by
  classical
  have h : Lat3.sqNorm φ = ∑ p ∈ φ.support, ∑ q ∈ φ.support,
      if q.1 2 = p.1 2 then φ p * φ q * IP (δd p.2 (xy p)) (δd q.2 (xy q)) else 0 := by
    unfold Lat3.sqNorm Finsupp.sum
    refine sum_congr rfl fun p hp => ?_
    dsimp only
    rw [sum_eq_single_of_mem p hp]
    · rw [ite_eq_left rfl, IP_δ, ite_eq_left ⟨rfl, rfl⟩, mul_one, sq]
    · intro q _ hq
      split_ifs with ht
      · rw [IP_δ, ite_eq_right, mul_zero]
        rintro ⟨a, b⟩
        apply hq
        simp only [xy, Prod.mk.injEq] at b
        refine Prod.ext (funext fun i => ?_) a.symm
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact b.1.symm
        · exact b.2.symm
        · exact ht
      · rfl
  rw [h, by_time φ]
  refine sum_congr rfl fun t _ => ?_
  have bil : ∀ d d' : Dat, IP d d' = (ip.compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _)
      + ip.compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _) : Dat →ₗ[ℝ] Dat →ₗ[ℝ] ℝ) d d' :=
    fun d d' => rfl
  simp only [bil]
  unfold slice
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring

/-- **Eb8b: `KernelOK`** -/
theorem mK_ok (S n R : ℕ) (hS : 2 ≤ S) (κ κ₀ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 16)
    (hR : 2 * n + 4 ≤ R) (h48 : 48 ≤ κ₀) (hinv : 1 / κ ≤ κ₀) : KernelOK κ₀ R (mK S n κ) := by
  have κ0pos : (0 : ℝ) < κ₀ := by linarith
  have low : κ₀⁻¹ ≤ κ := by
    rw [inv_le_comm₀ κ0pos hκ0, ← one_div]; exact hinv
  refine ⟨by linarith, mK_finite S n κ, fun I J d h => mK_range S n κ R hR I J d h,
    mK_symm S n κ, fun φ => ?_⟩
  rw [kernelForm_mK, sqNorm_slices, mul_sum, mul_sum, mul_sum]
  have pos : ∀ {α : Type} (x : α →₀ ℝ), 0 ≤ ip x x := by
    intro α x
    rw [ip_apply]
    exact sum_nonneg fun a _ => mul_self_nonneg _
  constructor
  · refine sum_le_sum fun t _ => ?_
    have b := (Bz_bounds S n hS κ hκ0.le hκ1 (slice t φ)).1
    have p1 := pos (slice t φ).1
    have p2 := pos (slice t φ).2
    have c1 : κ₀⁻¹ * IP (slice t φ) (slice t φ) ≤ κ * IP (slice t φ) (slice t φ) :=
      mul_le_mul_of_nonneg_right low (add_nonneg p1 p2)
    have c2 : κ * ip (slice t φ).1 (slice t φ).1 ≤ (1 / 2) * ip (slice t φ).1 (slice t φ).1 :=
      mul_le_mul_of_nonneg_right (by linarith) p1
    unfold IP at c1 ⊢
    linarith
  · refine sum_le_sum fun t _ => ?_
    have b := (Bz_bounds S n hS κ hκ0.le hκ1 (slice t φ)).2
    have p1 := pos (slice t φ).1
    have p2 := pos (slice t φ).2
    have c1 : 48 * IP (slice t φ) (slice t φ) ≤ κ₀ * IP (slice t φ) (slice t φ) :=
      mul_le_mul_of_nonneg_right h48 (add_nonneg p1 p2)
    unfold IP at c1 ⊢
    linarith

/-- the form of the handoff: `κ = c²β` with `c ∈ [c₀/8, c₀/2]`; `κ₀` does not depend on `c` -/
theorem mK_ok_c (c₀ β : ℝ) (hc₀ : 0 < c₀) (hβ : 0 < β) (S n R : ℕ) (hS : 2 ≤ S)
    (hR : 2 * n + 4 ≤ R) (c : ℝ) (hc : c₀ / 8 ≤ c) (hκ : c ^ 2 * β ≤ 1 / 16) :
    KernelOK (max 48 (1 / ((c₀ / 8) ^ 2 * β))) R (mK S n (c ^ 2 * β)) := by
  have c0 : 0 < c := lt_of_lt_of_le (by linarith) hc
  refine mK_ok S n R hS _ _ (by positivity) hκ hR (le_max_left _ _) (le_trans ?_ (le_max_right _ _))
  refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_ hβ.le)
  exact pow_le_pow_left₀ (by linarith) hc 2

/-- 8b with `κ₀ = max(C, 1/(βc²))`, `C = 48`, for any `c > 0` with `c²β ≤ 1/16`
(`κ₀` may depend on `c`; correction to Section 1 of the handoff). -/
theorem mK_ok_of_c (β : ℝ) (hβ : 0 < β) (S n R : ℕ) (hS : 2 ≤ S) (hR : 2 * n + 4 ≤ R)
    (c : ℝ) (hc : 0 < c) (hκ : c ^ 2 * β ≤ 1 / 16) :
    KernelOK (max 48 (1 / (β * c ^ 2))) R (mK S n (c ^ 2 * β)) := by
  refine mK_ok S n R hS _ _ (by positivity) hκ hR (le_max_left _ _) ?_
  rw [mul_comm β]
  exact le_max_right _ _

/-- the numerical hypotheses hold together -/
theorem mK_ok_sat : KernelOK 48 6 (mK 2 1 (1 / 16)) :=
  mK_ok 2 1 6 le_rfl _ _ (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)

end UVLean.Eb
