/- Reply 22, A7 (second half), part 2: `H_V` and `H_1` differ by `O(t + τ)`. No `sorry`. -/
import LongTable.S10e1

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

theorem seg_one (w : Site n) (μ : Fin 3) (k : ℤ) : seg (1 : Conf n G) w μ k = 1 := by
  unfold seg
  split_ifs
  · simp
  · simp

theorem rawPath_one (z : Site n) (d : Fin 3 → ℤ) : rawPath (1 : Conf n G) z d = 1 := by
  simp [rawPath, seg_one]

theorem Tst_one (z : Site n) (d : Fin 3 → ℤ) : Tst (1 : Conf n G) z d = 1 := by
  unfold Tst
  split_ifs <;> simp [rawPath_one]

/-- `ℓ¹` norm of a link field -/
noncomputable def nx1 (x : Link n → Lg.𝔤) : ℝ := ∑ l : Link n, ‖x l‖

/-- `ℓ¹` norm of a plaquette field -/
noncomputable def S1 (a : Site n → Fin 3 → Lg.𝔤) : ℝ := ∑ z : Site n, ∑ I : Fin 3, ‖a z I‖

theorem sum_shift (μ : Fin 3) (f : Site n → ℝ) : ∑ z : Site n, f (shift μ z) = ∑ z : Site n, f z :=
  Fintype.sum_equiv (Equiv.addRight (ee n μ)) _ _ (fun _ => rfl)

theorem nx1_nonneg (x : Link n → Lg.𝔤) : 0 ≤ nx1 Lg x := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_le_nx1 (x : Link n → Lg.𝔤) (l : Link n) : ‖x l‖ ≤ nx1 Lg x :=
  Finset.single_le_sum (f := fun l => ‖x l‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)

theorem sum_link_le (x : Link n → Lg.𝔤) (ν : Fin 3) : ∑ z : Site n, ‖x (z, ν)‖ ≤ nx1 Lg x := by
  unfold nx1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.single_le_sum (f := fun ν => ∑ z : Site n, ‖x (z, ν)‖)
    (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ ν)

theorem sum_link_shift_le (x : Link n → Lg.𝔤) (μ ν : Fin 3) :
    ∑ z : Site n, ‖x (shift μ z, ν)‖ ≤ nx1 Lg x := by
  rw [sum_shift μ (fun w => ‖x (w, ν)‖)]; exact sum_link_le Lg x ν

theorem ad_sub_loc (E : LieEst Lg) (g : G) (w : Lg.𝔤) (t : ℝ) (ht : 0 ≤ t)
    (h : w ≠ 0 → Lg.dist1 g ≤ t) : ‖Lg.Ad g w - w‖ ≤ E.C * t * ‖w‖ := by
  by_cases hw : w = 0
  · subst hw; simp
  · refine (E.ad_sub g w).trans ?_
    have := h hw
    have hC : 0 ≤ E.C := by linarith [E.C_ge]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC) (norm_nonneg _)

theorem L0_norm_le (v : Conf n G) (x : Link n → Lg.𝔤) (z : Site n) (I : Fin 3) :
    ‖L0 Lg v x z I‖ ≤ ‖x (z, (planeDirs I).1)‖ + ‖x (shift (planeDirs I).1 z, (planeDirs I).2)‖
      + ‖x (shift (planeDirs I).2 z, (planeDirs I).1)‖ + ‖x (z, (planeDirs I).2)‖ := by
  unfold L0
  set μ := (planeDirs I).1
  set ν := (planeDirs I).2
  have e1 := norm_sub_le (x (z, μ) + Lg.Ad (v (z, μ)) (x (shift μ z, ν)) - Lg.Ad (v (z, ν)) (x (shift ν z, μ)))
    (x (z, ν))
  have e2 := norm_sub_le (x (z, μ) + Lg.Ad (v (z, μ)) (x (shift μ z, ν))) (Lg.Ad (v (z, ν)) (x (shift ν z, μ)))
  have e3 := norm_add_le (x (z, μ)) (Lg.Ad (v (z, μ)) (x (shift μ z, ν)))
  rw [LinearIsometryEquiv.norm_map] at e2 e3
  linarith

theorem S1_L0_le (v : Conf n G) (x : Link n → Lg.𝔤) : S1 Lg (L0 Lg v x) ≤ 12 * nx1 Lg x := by
  have key : ∀ I : Fin 3, ∑ z : Site n, ‖L0 Lg v x z I‖ ≤ 4 * nx1 Lg x := by
    intro I
    calc ∑ z : Site n, ‖L0 Lg v x z I‖
        ≤ ∑ z : Site n, (‖x (z, (planeDirs I).1)‖ + ‖x (shift (planeDirs I).1 z, (planeDirs I).2)‖
      + ‖x (shift (planeDirs I).2 z, (planeDirs I).1)‖ + ‖x (z, (planeDirs I).2)‖) :=
          Finset.sum_le_sum fun z _ => L0_norm_le Lg v x z I
      _ ≤ 4 * nx1 Lg x := by
          simp only [Finset.sum_add_distrib]
          have := sum_link_le Lg x (planeDirs I).1
          have := sum_link_le Lg x (planeDirs I).2
          have := sum_link_shift_le Lg x (planeDirs I).1 (planeDirs I).2
          have := sum_link_shift_le Lg x (planeDirs I).2 (planeDirs I).1
          linarith
  have e : S1 Lg (L0 Lg v x) = ∑ I : Fin 3, ∑ z : Site n, ‖L0 Lg v x z I‖ := Finset.sum_comm
  rw [e, Fin.sum_univ_three]
  have := key 0; have := key 1; have := key 2
  linarith

theorem L0_one (x : Link n → Lg.𝔤) (z : Site n) (I : Fin 3) :
    L0 Lg (1 : Conf n G) x z I = x (z, (planeDirs I).1) + x (shift (planeDirs I).1 z, (planeDirs I).2)
      - x (shift (planeDirs I).2 z, (planeDirs I).1) - x (z, (planeDirs I).2) := by
  unfold L0
  have : ∀ w : Lg.𝔤, Lg.Ad ((1 : Conf n G) (z, (planeDirs I).1)) w = w := fun w => by
    show Lg.Ad 1 w = w; rw [map_one]; rfl
  have h2 : ∀ w : Lg.𝔤, Lg.Ad ((1 : Conf n G) (z, (planeDirs I).2)) w = w := fun w => by
    show Lg.Ad 1 w = w; rw [map_one]; rfl
  rw [this, h2]

theorem L0_diff_norm (E : LieEst Lg) (v : Conf n G) (x : Link n → Lg.𝔤) (t : ℝ) (ht : 0 ≤ t)
    (hv : ∀ z μ ν, x (shift μ z, ν) ≠ 0 → Lg.dist1 (v (z, μ)) ≤ t) (z : Site n) (I : Fin 3) :
    ‖L0 Lg v x z I - L0 Lg 1 x z I‖ ≤
      E.C * t * (‖x (shift (planeDirs I).1 z, (planeDirs I).2)‖ + ‖x (shift (planeDirs I).2 z, (planeDirs I).1)‖) := by
  rw [L0_one]
  unfold L0
  set μ := (planeDirs I).1
  set ν := (planeDirs I).2
  have a1 := ad_sub_loc Lg E (v (z, μ)) (x (shift μ z, ν)) t ht (fun h => hv z μ ν h)
  have a2 := ad_sub_loc Lg E (v (z, ν)) (x (shift ν z, μ)) t ht (fun h => hv z ν μ h)
  have e : x (z, μ) + Lg.Ad (v (z, μ)) (x (shift μ z, ν)) - Lg.Ad (v (z, ν)) (x (shift ν z, μ)) - x (z, ν)
      - (x (z, μ) + x (shift μ z, ν) - x (shift ν z, μ) - x (z, ν))
      = (Lg.Ad (v (z, μ)) (x (shift μ z, ν)) - x (shift μ z, ν))
        - (Lg.Ad (v (z, ν)) (x (shift ν z, μ)) - x (shift ν z, μ)) := by abel
  rw [e]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add a1 a2
    _ = _ := by ring

theorem S1_L0_diff (E : LieEst Lg) (v : Conf n G) (x : Link n → Lg.𝔤) (t : ℝ) (ht : 0 ≤ t)
    (hv : ∀ z μ ν, x (shift μ z, ν) ≠ 0 → Lg.dist1 (v (z, μ)) ≤ t) :
    S1 Lg (L0 Lg v x - L0 Lg 1 x) ≤ 6 * E.C * t * nx1 Lg x := by
  have key : ∀ I : Fin 3, ∑ z : Site n, ‖L0 Lg v x z I - L0 Lg 1 x z I‖ ≤ 2 * E.C * t * nx1 Lg x := by
    intro I
    calc ∑ z : Site n, ‖L0 Lg v x z I - L0 Lg 1 x z I‖
        ≤ ∑ z : Site n, E.C * t * (‖x (shift (planeDirs I).1 z, (planeDirs I).2)‖
            + ‖x (shift (planeDirs I).2 z, (planeDirs I).1)‖) :=
          Finset.sum_le_sum fun z _ => L0_diff_norm Lg E v x t ht hv z I
      _ ≤ 2 * E.C * t * nx1 Lg x := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          have h1 := sum_link_shift_le Lg x (planeDirs I).1 (planeDirs I).2
          have h2 := sum_link_shift_le Lg x (planeDirs I).2 (planeDirs I).1
          have hC : 0 ≤ E.C * t := mul_nonneg (by linarith [E.C_ge]) ht
          nlinarith
  have e : S1 Lg (L0 Lg v x - L0 Lg 1 x) = ∑ I : Fin 3, ∑ z : Site n, ‖L0 Lg v x z I - L0 Lg 1 x z I‖ :=
    Finset.sum_comm
  rw [e, Fin.sum_univ_three]
  have := key 0; have := key 1; have := key 2
  linarith

theorem term_close (E : LieEst Lg) (g : G) (α α' β β' : Lg.𝔤) (τ : ℝ) (hτ : 0 ≤ τ)
    (h : α' ≠ 0 → β' ≠ 0 → Lg.dist1 g ≤ τ) :
    |inner ℝ α (Lg.Ad g β) - inner ℝ α' β'| ≤
      ‖α - α'‖ * ‖β‖ + ‖α'‖ * ‖β - β'‖ + ‖α'‖ * (E.C * τ * ‖β'‖) := by
  have e : inner ℝ α (Lg.Ad g β) - inner ℝ α' β' =
      inner ℝ (α - α') (Lg.Ad g β) + inner ℝ α' (Lg.Ad g (β - β')) + inner ℝ α' (Lg.Ad g β' - β') := by
    simp only [inner_sub_left, inner_sub_right, map_sub]; ring
  rw [e]
  have b1 : |inner ℝ (α - α') (Lg.Ad g β)| ≤ ‖α - α'‖ * ‖β‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
  have b2 : |inner ℝ α' (Lg.Ad g (β - β'))| ≤ ‖α'‖ * ‖β - β'‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
  have b3 : |inner ℝ α' (Lg.Ad g β' - β')| ≤ ‖α'‖ * (E.C * τ * ‖β'‖) := by
    by_cases ha : α' = 0
    · subst ha; simp
    · refine (abs_real_inner_le_norm _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact ad_sub_loc Lg E g β' τ hτ (fun hb => h ha hb)
  calc _ ≤ |inner ℝ (α - α') (Lg.Ad g β) + inner ℝ α' (Lg.Ad g (β - β'))| + |inner ℝ α' (Lg.Ad g β' - β')| :=
        abs_add_le _ _
    _ ≤ |inner ℝ (α - α') (Lg.Ad g β)| + |inner ℝ α' (Lg.Ad g (β - β'))| + |inner ℝ α' (Lg.Ad g β' - β')| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem le_S1 (b : Site n → Fin 3 → Lg.𝔤) (w : Site n) (J : Fin 3) : ‖b w J‖ ≤ S1 Lg b := by
  unfold S1
  calc ‖b w J‖ ≤ ∑ I : Fin 3, ‖b w I‖ :=
        Finset.single_le_sum (f := fun I => ‖b w I‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ J)
    _ ≤ _ := Finset.single_le_sum (f := fun w => ∑ I : Fin 3, ‖b w I‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ w)

theorem S1_nonneg (b : Site n → Fin 3 → Lg.𝔤) : 0 ≤ S1 Lg b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem sum_conv_le (R : ℕ) (F : Site n → Fin 3 → ℝ) (hF : ∀ z I, 0 ≤ F z I) (b : Site n → Fin 3 → Lg.𝔤) :
    ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, F z I * ‖b (z + dsp n d) J‖ ≤
      3 * (Bx R).card * (∑ z : Site n, ∑ I : Fin 3, F z I) * S1 Lg b := by
  have h1 : ∀ z I, ∑ J : Fin 3, ∑ d ∈ Bx R, F z I * ‖b (z + dsp n d) J‖ ≤
      3 * (Bx R).card * (F z I * S1 Lg b) := by
    intro z I
    calc ∑ J : Fin 3, ∑ d ∈ Bx R, F z I * ‖b (z + dsp n d) J‖
        ≤ ∑ J : Fin 3, ∑ d ∈ Bx R, F z I * S1 Lg b :=
          Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun d _ =>
            mul_le_mul_of_nonneg_left (le_S1 Lg b _ _) (hF z I)
      _ = 3 * (Bx R).card * (F z I * S1 Lg b) := by
          simp [Finset.sum_const, Finset.card_univ]; ring
  calc _ ≤ ∑ z : Site n, ∑ I : Fin 3, 3 * (Bx R).card * (F z I * S1 Lg b) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun I _ => h1 z I
    _ = _ := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring

theorem T0_one : T0 Lg (1 : Conf n G) = fun _ _ => LinearIsometryEquiv.refl ℝ Lg.𝔤 := by
  funext z d
  unfold T0
  rw [Tst_one, map_one]; rfl

theorem qb_close (E : LieEst Lg) (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (M : ℝ)
    (hm : ∀ I J d, |m I J d| ≤ M) (v : Conf n G) (x y : Link n → Lg.𝔤) (t τ : ℝ) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hvx : ∀ z μ ν, x (shift μ z, ν) ≠ 0 → Lg.dist1 (v (z, μ)) ≤ t)
    (hvy : ∀ z μ ν, y (shift μ z, ν) ≠ 0 → Lg.dist1 (v (z, μ)) ≤ t)
    (hT : ∀ z, ∀ d ∈ Bx R, ∀ I J, L0 Lg 1 x z I ≠ 0 → L0 Lg 1 y (z + dsp n d) J ≠ 0 →
      Lg.dist1 (Tst v z d) ≤ τ) :
    |qb Lg R m (T0 Lg v) (L0 Lg v x) (L0 Lg v y) - qb Lg R m (T0 Lg 1) (L0 Lg 1 x) (L0 Lg 1 y)| ≤
      432 * M * (Bx R).card * E.C * (t + τ) * nx1 Lg x * nx1 Lg y := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 0 0 0)
  have hC : 0 ≤ E.C := by linarith [E.C_ge]
  set a := L0 Lg v x
  set a' := L0 Lg 1 x
  set b := L0 Lg v y
  set b' := L0 Lg 1 y
  have hterm : ∀ z I J, ∀ d ∈ Bx R,
      |m I J d * inner ℝ (a z I) (T0 Lg v z d (b (z + dsp n d) J)) -
        m I J d * inner ℝ (a' z I) (T0 Lg 1 z d (b' (z + dsp n d) J))| ≤
      M * (‖a z I - a' z I‖ * ‖b (z + dsp n d) J‖ + ‖a' z I‖ * ‖b (z + dsp n d) J - b' (z + dsp n d) J‖
        + ‖a' z I‖ * (E.C * τ * ‖b' (z + dsp n d) J‖)) := by
    intro z I J d hd
    rw [← mul_sub, abs_mul]
    refine mul_le_mul (hm I J d) ?_ (abs_nonneg _) hM
    have := term_close Lg E (Tst v z d) (a z I) (a' z I) (b (z + dsp n d) J) (b' (z + dsp n d) J) τ hτ
      (fun h1 h2 => hT z d hd I J h1 h2)
    rw [T0_one]
    exact this
  have e : qb Lg R m (T0 Lg v) a b - qb Lg R m (T0 Lg 1) a' b' =
      ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
        (m I J d * inner ℝ (a z I) (T0 Lg v z d (b (z + dsp n d) J)) -
          m I J d * inner ℝ (a' z I) (T0 Lg 1 z d (b' (z + dsp n d) J))) := by
    unfold qb; simp only [← Finset.sum_sub_distrib]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun z _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun I _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun J _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun d hd => hterm z I J d hd)))).trans ?_
  -- split the three sums
  have s1 := sum_conv_le Lg R (fun z I => ‖a z I - a' z I‖) (fun _ _ => norm_nonneg _) b
  have s2 := sum_conv_le Lg R (fun z I => ‖a' z I‖) (fun _ _ => norm_nonneg _) (b - b')
  have s3 := sum_conv_le Lg R (fun z I => ‖a' z I‖ * (E.C * τ)) (fun _ _ => mul_nonneg (norm_nonneg _)
    (mul_nonneg hC hτ)) b'
  have eq : ∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
      M * (‖a z I - a' z I‖ * ‖b (z + dsp n d) J‖ + ‖a' z I‖ * ‖b (z + dsp n d) J - b' (z + dsp n d) J‖
        + ‖a' z I‖ * (E.C * τ * ‖b' (z + dsp n d) J‖)) =
      M * ((∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, ‖a z I - a' z I‖ * ‖b (z + dsp n d) J‖)
        + (∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
            ‖a' z I‖ * ‖(b - b') (z + dsp n d) J‖)
        + (∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R,
            ‖a' z I‖ * (E.C * τ) * ‖b' (z + dsp n d) J‖)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
      Finset.sum_congr rfl fun d _ => ?_
    simp only [Pi.sub_apply]; ring
  rw [eq]
  have hS1 : S1 Lg (a - a') ≤ 6 * E.C * t * nx1 Lg x := S1_L0_diff Lg E v x t ht hvx
  have hS2 : S1 Lg (b - b') ≤ 6 * E.C * t * nx1 Lg y := S1_L0_diff Lg E v y t ht hvy
  have hSb : S1 Lg b ≤ 12 * nx1 Lg y := S1_L0_le Lg v y
  have hSa' : S1 Lg a' ≤ 12 * nx1 Lg x := S1_L0_le Lg 1 x
  have hSb' : S1 Lg b' ≤ 12 * nx1 Lg y := S1_L0_le Lg 1 y
  have hF3 : ∑ z : Site n, ∑ I : Fin 3, ‖a' z I‖ * (E.C * τ) = S1 Lg a' * (E.C * τ) := by
    unfold S1; rw [Finset.sum_mul]; simp only [Finset.sum_mul]
  have hF1 : ∑ z : Site n, ∑ I : Fin 3, ‖a z I - a' z I‖ = S1 Lg (a - a') := rfl
  have hF2 : ∑ z : Site n, ∑ I : Fin 3, ‖a' z I‖ = S1 Lg a' := rfl
  rw [hF1] at s1; rw [hF2] at s2; rw [hF3] at s3
  have nx := nx1_nonneg Lg x
  have ny := nx1_nonneg Lg y
  have Sa := S1_nonneg Lg a'
  have Sb := S1_nonneg Lg b
  have Sb' := S1_nonneg Lg b'
  have Sd := S1_nonneg Lg (a - a')
  have Sd' := S1_nonneg Lg (b - b')
  have hB : (0 : ℝ) ≤ (Bx R).card := Nat.cast_nonneg _
  have c1 : S1 Lg (a - a') * S1 Lg b ≤ (6 * E.C * t * nx1 Lg x) * (12 * nx1 Lg y) :=
    mul_le_mul hS1 hSb Sb (by positivity)
  have c2 : S1 Lg a' * S1 Lg (b - b') ≤ (12 * nx1 Lg x) * (6 * E.C * t * nx1 Lg y) :=
    mul_le_mul hSa' hS2 Sd' (by positivity)
  have c3 : S1 Lg a' * (E.C * τ) * S1 Lg b' ≤ (12 * nx1 Lg x * (E.C * τ)) * (12 * nx1 Lg y) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hSa' (mul_nonneg hC hτ)) hSb' Sb' (by positivity)
  have h3B : (0 : ℝ) ≤ 3 * (Bx R).card := by positivity
  have m1 := mul_le_mul_of_nonneg_left c1 h3B
  have m2 := mul_le_mul_of_nonneg_left c2 h3B
  have m3 := mul_le_mul_of_nonneg_left c3 h3B
  have tot : (∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, ‖a z I - a' z I‖ * ‖b (z + dsp n d) J‖)
        + (∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, ‖a' z I‖ * ‖(b - b') (z + dsp n d) J‖)
        + (∑ z : Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Bx R, ‖a' z I‖ * (E.C * τ) * ‖b' (z + dsp n d) J‖)
      ≤ 432 * (Bx R).card * E.C * (t + τ) * nx1 Lg x * nx1 Lg y := by
    nlinarith [s1, s2, s3, m1, m2, m3]
  calc M * _ ≤ M * (432 * (Bx R).card * E.C * (t + τ) * nx1 Lg x * nx1 Lg y) :=
        mul_le_mul_of_nonneg_left tot hM
    _ = _ := by ring

/-- A7 (second half), the matrix entries: `H_V` and `H_1` differ by at most `K (t+τ)` in `ℓ¹` form. -/
theorem Hb_close (E : LieEst Lg) (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (M : ℝ)
    (hm : ∀ I J d, |m I J d| ≤ M) (v : Conf n G) (x y : Link n → Lg.𝔤) (t τ : ℝ) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (hvx : ∀ z μ ν, x (shift μ z, ν) ≠ 0 → Lg.dist1 (v (z, μ)) ≤ t)
    (hvy : ∀ z μ ν, y (shift μ z, ν) ≠ 0 → Lg.dist1 (v (z, μ)) ≤ t)
    (hT : ∀ z, ∀ d ∈ Bx R, ∀ I J, L0 Lg 1 x z I ≠ 0 → L0 Lg 1 y (z + dsp n d) J ≠ 0 →
      Lg.dist1 (Tst v z d) ≤ τ)
    (hT' : ∀ z, ∀ d ∈ Bx R, ∀ I J, L0 Lg 1 y z I ≠ 0 → L0 Lg 1 x (z + dsp n d) J ≠ 0 →
      Lg.dist1 (Tst v z d) ≤ τ) :
    |Hb Lg R m v x y - Hb Lg R m 1 x y| ≤
      432 * M * (Bx R).card * E.C * (t + τ) * nx1 Lg x * nx1 Lg y := by
  have c1 := qb_close Lg E R m M hm v x y t τ ht hτ hvx hvy hT
  have c2 := qb_close Lg E R m M hm v y x t τ ht hτ hvy hvx hT'
  have e : Hb Lg R m v x y - Hb Lg R m 1 x y =
      ((qb Lg R m (T0 Lg v) (L0 Lg v x) (L0 Lg v y) - qb Lg R m (T0 Lg 1) (L0 Lg 1 x) (L0 Lg 1 y))
      + (qb Lg R m (T0 Lg v) (L0 Lg v y) (L0 Lg v x) - qb Lg R m (T0 Lg 1) (L0 Lg 1 y) (L0 Lg 1 x))) / 2 := by
    unfold Hb; ring
  rw [e, abs_div, abs_two]
  have : nx1 Lg y * nx1 Lg x = nx1 Lg x * nx1 Lg y := mul_comm _ _
  have h3 := abs_add_le (qb Lg R m (T0 Lg v) (L0 Lg v x) (L0 Lg v y) - qb Lg R m (T0 Lg 1) (L0 Lg 1 x) (L0 Lg 1 y))
    (qb Lg R m (T0 Lg v) (L0 Lg v y) (L0 Lg v x) - qb Lg R m (T0 Lg 1) (L0 Lg 1 y) (L0 Lg 1 x))
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  nlinarith

end Ext
end Lat3
end UVLean
