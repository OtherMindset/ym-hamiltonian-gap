/- Job Eb8c, part 1: the density of `𝒬¹` at a site of `ℤ²`.  No `sorry`. -/
import LongTable.Eb8b

open Finset UVLean.QuadBound UVLean.QuadMin UVLean.Curl2

namespace UVLean.Eb
set_option linter.unusedSectionVars false

/-- the window of radius `R` in `ℤ²` -/
def Win (R : ℕ) : Finset Z2 := Icc (-(R : ℤ)) R ×ˢ Icc (-(R : ℤ)) R

theorem mem_Win {R : ℕ} {u : Z2} : u ∈ Win R ↔ |u.1| ≤ R ∧ |u.2| ≤ R := by
  simp [Win, abs_le]

/-- **the density of `𝒬¹` at the site `x`**: the two links at `x` and the plaquette at `x` -/
noncomputable def qz (S n : ℕ) (κ : ℝ) (x : Z2) (d d' : Dat) : ℝ :=
  (1 / (2 * (S : ℝ))) * ∑ i ∈ range S, ∑ μ : Fin 2, vz S n κ i d (x, μ) * vz S n κ i d' (x, μ)
    + (κ / S) * Sp S (fun i => pz S n κ i d x * pz S n κ i d' x)

theorem vz_mem (S n : ℕ) (κ : ℝ) (c : Z2) (d : Dat) (h1 : d.1 ∈ VL c 0) (h2 : d.2 ∈ VP c 1)
    (i : ℕ) : vz S n κ i d ∈ VL c (2 * n) := by
  have e : vz S n κ i d = d.1 + (S : ℝ) • (wz S κ n (i + 1) d - wz S κ n i d) := rfl
  rw [e]
  exact Submodule.add_mem _ (VL_mono (by omega) h1) (Submodule.smul_mem _ _
    (Submodule.sub_mem _ (wz_mem S κ c d h1 h2 n _) (wz_mem S κ c d h1 h2 n _)))

theorem pz_mem (S n : ℕ) (κ : ℝ) (c : Z2) (d : Dat) (h1 : d.1 ∈ VL c 0) (h2 : d.2 ∈ VP c 1)
    (i : ℕ) : pz S n κ i d ∈ VP c (2 * n + 1) := by
  have e : pz S n κ i d = d.2 + Lz (((i : ℝ) / S) • d.1 + wz S κ n i d) := rfl
  rw [e]
  exact Submodule.add_mem _ (VP_mono (by omega) h2) (Lz_mem (Submodule.add_mem _
    (Submodule.smul_mem _ _ (VL_mono (by omega) h1)) (wz_mem S κ c d h1 h2 n _)))

/-- a link in the support of `θ + w′` of a basic datum at `u` is within `n+1` of `u` -/
theorem vz_near (S n : ℕ) (κ : ℝ) (I : Fin 3) (u : Z2) (i : ℕ) (l : Lk)
    (h : vz S n κ i (δd I u) l ≠ 0) :
    |l.1.1 - u.1| ≤ (n : ℤ) + 1 ∧ |l.1.2 - u.2| ≤ (n : ℤ) + 1 := by
  have m := vz_mem S n κ (cen I u) (δd I u) (δ_mem I u).1 (δ_mem I u).2 i
  have s : l ∈ (vz S n κ i (δd I u)).support := Finsupp.mem_support_iff.2 h
  have d := (Finsupp.mem_supported ℝ _).1 m (mem_coe.2 s)
  obtain ⟨x, μ⟩ := l
  change d1 (pos (x, μ)) (cen I u) ≤ 2 * (n : ℤ) at d
  unfold d1 at d
  have a := le_abs_self ((pos (x, μ)).1 - (cen I u).1)
  have b := neg_abs_le ((pos (x, μ)).1 - (cen I u).1)
  have a' := le_abs_self ((pos (x, μ)).2 - (cen I u).2)
  have b' := neg_abs_le ((pos (x, μ)).2 - (cen I u).2)
  rw [abs_le, abs_le]
  fin_cases I <;> fin_cases μ <;>
    simp [pos, posP, cen] at d a b a' b' ⊢ <;> omega

theorem pz_near (S n : ℕ) (κ : ℝ) (I : Fin 3) (u : Z2) (i : ℕ) (z : Z2)
    (h : pz S n κ i (δd I u) z ≠ 0) :
    |z.1 - u.1| ≤ (n : ℤ) + 1 ∧ |z.2 - u.2| ≤ (n : ℤ) + 1 := by
  have m := pz_mem S n κ (cen I u) (δd I u) (δ_mem I u).1 (δ_mem I u).2 i
  have s : z ∈ (pz S n κ i (δd I u)).support := Finsupp.mem_support_iff.2 h
  have d := (Finsupp.mem_supported ℝ _).1 m (mem_coe.2 s)
  change d1 (posP z) (cen I u) ≤ 2 * (n : ℤ) + 1 at d
  unfold d1 at d
  have a := le_abs_self ((posP z).1 - (cen I u).1)
  have b := neg_abs_le ((posP z).1 - (cen I u).1)
  have a' := le_abs_self ((posP z).2 - (cen I u).2)
  have b' := neg_abs_le ((posP z).2 - (cen I u).2)
  rw [abs_le, abs_le]
  fin_cases I <;> simp [pos, posP, cen] at d a b a' b' ⊢ <;> omega

/-! ### translation and the sum over sites -/

theorem md_shift_link (a : Z2) (y : Lk →₀ ℝ) (l : Lk) :
    Finsupp.mapDomain (sh a) y (sh a l) = y l := by
  have inj : Function.Injective (sh a) := by
    intro p q h
    simp only [sh, Prod.mk.injEq] at h
    exact Prod.ext (add_right_cancel h.1) h.2
  exact Finsupp.mapDomain_apply' Set.univ y (Set.subset_univ _) inj.injOn (Set.mem_univ _)

theorem md_shift_site (a : Z2) (f : Z2 →₀ ℝ) (z : Z2) :
    Finsupp.mapDomain (· + a) f (z + a) = f z := by
  have inj : Function.Injective (· + a : Z2 → Z2) := fun _ _ h => add_right_cancel h
  exact Finsupp.mapDomain_apply' Set.univ f (Set.subset_univ _) inj.injOn (Set.mem_univ _)

theorem qz_tr (S n : ℕ) (κ : ℝ) (a x : Z2) (d d' : Dat) :
    qz S n κ (x + a) (tr a d) (tr a d') = qz S n κ x d d' := by
  have v : ∀ (i : ℕ) (e : Dat) (μ : Fin 2),
      vz S n κ i (tr a e) (x + a, μ) = vz S n κ i e (x, μ) := by
    intro i e μ
    rw [vz_tr]
    exact md_shift_link a _ (x, μ)
  have p : ∀ (i : ℕ) (e : Dat), pz S n κ i (tr a e) (x + a) = pz S n κ i e x := by
    intro i e
    rw [pz_tr]
    exact md_shift_site a _ x
  unfold qz
  simp only [v, p]

/-- the densities add up to `𝒬¹` -/
theorem sum_qz (S n : ℕ) (κ : ℝ) (d d' : Dat) (T : Finset Z2)
    (hv : ∀ i ∈ range S, ∀ l : Lk, vz S n κ i d l ≠ 0 → l.1 ∈ T)
    (hp : ∀ i ∈ range (S + 1), ∀ z, pz S n κ i d z ≠ 0 → z ∈ T) :
    ∑ x ∈ T, qz S n κ x d d' = Bz S n κ d d' := by
  classical
  have E1 : ∀ i ∈ range S, ∑ x ∈ T, ∑ μ : Fin 2, vz S n κ i d (x, μ) * vz S n κ i d' (x, μ)
      = ip (vz S n κ i d) (vz S n κ i d') := by
    intro i hi
    rw [ip_apply, Finsupp.sum, ← sum_product' T univ
      (fun x μ => vz S n κ i d (x, μ) * vz S n κ i d' (x, μ))]
    refine (sum_subset (fun l hl => ?_) fun l _ hl => ?_).symm
    · rw [mem_product]
      exact ⟨hv i hi l (Finsupp.mem_support_iff.1 hl), mem_univ _⟩
    · rw [Finsupp.notMem_support_iff.1 hl, zero_mul]
  have E2 : ∀ i ∈ range (S + 1), ∑ x ∈ T, pz S n κ i d x * pz S n κ i d' x
      = ip (pz S n κ i d) (pz S n κ i d') := by
    intro i hi
    rw [ip_apply, Finsupp.sum]
    refine (sum_subset (fun z hz => ?_) fun z _ hz => ?_).symm
    · exact hp i hi z (Finsupp.mem_support_iff.1 hz)
    · rw [Finsupp.notMem_support_iff.1 hz, zero_mul]
  unfold qz Bz Sp
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  congr 1
  · exact congrArg _ (sum_congr rfl E1)
  · congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i hi => by rw [← mul_sum, E2 i hi]

theorem qz_nonneg (S n : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) (x : Z2) (d : Dat) : 0 ≤ qz S n κ x d d := by
  unfold qz Sp
  refine add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun μ _ =>
    mul_self_nonneg _)) (mul_nonneg (div_nonneg hκ (Nat.cast_nonneg _))
      (sum_nonneg fun i _ => mul_nonneg ?_ (mul_self_nonneg _)))
  unfold wt; split_ifs <;> norm_num

/-- Cauchy–Schwarz in the weak form -/
theorem qz_abs (S n : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) (x : Z2) (d d' : Dat) :
    |qz S n κ x d d'| ≤ (qz S n κ x d d + qz S n κ x d' d') / 2 := by
  have key : ∀ a b : ℝ, |a * b| ≤ (a * a + b * b) / 2 := by
    intro a b
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
  have W : ∀ i, 0 ≤ wt S i := fun i => by unfold wt; split_ifs <;> norm_num
  unfold qz Sp
  have h1 : |(1 / (2 * (S : ℝ))) * ∑ i ∈ range S,
        ∑ μ : Fin 2, vz S n κ i d (x, μ) * vz S n κ i d' (x, μ)|
      ≤ ((1 / (2 * (S : ℝ))) * (∑ i ∈ range S,
          ∑ μ : Fin 2, vz S n κ i d (x, μ) * vz S n κ i d (x, μ))
        + (1 / (2 * (S : ℝ))) * ∑ i ∈ range S,
          ∑ μ : Fin 2, vz S n κ i d' (x, μ) * vz S n κ i d' (x, μ)) / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (S : ℝ))), ← mul_add,
      mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_add_distrib, sum_div]
    exact sum_le_sum fun μ _ => key _ _
  have h2 : |(κ / S) * ∑ i ∈ range (S + 1), wt S i * (pz S n κ i d x * pz S n κ i d' x)|
      ≤ ((κ / S) * (∑ i ∈ range (S + 1), wt S i * (pz S n κ i d x * pz S n κ i d x))
        + (κ / S) * ∑ i ∈ range (S + 1), wt S i * (pz S n κ i d' x * pz S n κ i d' x)) / 2 := by
    have c0 : 0 ≤ κ / (S : ℝ) := div_nonneg hκ (Nat.cast_nonneg _)
    rw [abs_mul, abs_of_nonneg c0, ← mul_add, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c0
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (W i), ← mul_add, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (key _ _) (W i)
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

theorem IP_δ_self (I : Fin 3) (u : Z2) :
    ip (δd I u).1 (δd I u).1 + ip (δd I u).2 (δd I u).2 = 1 := by
  have h := IP_δ I I u u
  unfold IP at h
  rw [h]; simp

/-- the density of a basic datum is bounded by an absolute constant -/
theorem qz_basic (S n : ℕ) (hS : 2 ≤ S) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (x u : Z2)
    (I : Fin 3) : qz S n κ x (δd I u) (δd I u) ≤ 24 := by
  classical
  set d := δd I u
  set T : Finset Z2 := insert x ((range S).biUnion (fun i => (vz S n κ i d).support.image Prod.fst)
    ∪ (range (S + 1)).biUnion (fun i => (pz S n κ i d).support)) with hT
  have s := sum_qz S n κ d d T (fun i hi l hl => ?_) (fun i hi z hz => ?_)
  · have h1 : qz S n κ x d d ≤ Bz S n κ d d := by
      rw [← s]
      exact single_le_sum (fun y _ => qz_nonneg S n κ hκ0 y d) (mem_insert_self _ _)
    have h2 := (Bz_bounds S n hS κ hκ0 hκ1 d).2
    rw [IP_δ_self, mul_one] at h2
    exact h1.trans h2
  · rw [hT]
    refine mem_insert_of_mem (mem_union_left _ (mem_biUnion.2 ⟨i, hi, ?_⟩))
    exact mem_image_of_mem _ (Finsupp.mem_support_iff.2 hl)
  · rw [hT]
    exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.2
      ⟨i, hi, Finsupp.mem_support_iff.2 hz⟩))

theorem qz_basic_abs (S n : ℕ) (hS : 2 ≤ S) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (x u v : Z2)
    (I J : Fin 3) : |qz S n κ x (δd I u) (δd J v)| ≤ 24 := by
  refine (qz_abs S n κ hκ0 x _ _).trans ?_
  have a := qz_basic S n hS κ hκ0 hκ1 x u I
  have b := qz_basic S n hS κ hκ0 hκ1 x v J
  linarith

/-- the density vanishes unless both data are within `n+1` of the site -/
theorem qz_zero_left (S n : ℕ) (κ : ℝ) (I : Fin 3) (u x : Z2) (d' : Dat)
    (h : ¬ (|x.1 - u.1| ≤ (n : ℤ) + 1 ∧ |x.2 - u.2| ≤ (n : ℤ) + 1)) :
    qz S n κ x (δd I u) d' = 0 := by
  have v : ∀ i (μ : Fin 2), vz S n κ i (δd I u) (x, μ) = 0 := fun i μ => by
    by_contra c
    exact h (vz_near S n κ I u i (x, μ) c)
  have p : ∀ i, pz S n κ i (δd I u) x = 0 := fun i => by
    by_contra c
    exact h (pz_near S n κ I u i x c)
  unfold qz Sp
  simp [v, p]

theorem qz_comm (S n : ℕ) (κ : ℝ) (x : Z2) (d d' : Dat) : qz S n κ x d d' = qz S n κ x d' d := by
  unfold qz
  congr 1
  · exact congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun μ _ => mul_comm _ _)
  · exact congrArg _ (congrArg _ (funext fun i => mul_comm _ _))

/-- **the coefficients at all sites add up to the kernel** -/
theorem sum_coeff (S n : ℕ) (κ : ℝ) (I J : Fin 3) (d : Z2) :
    ∑ u ∈ Win (n + 1), (if u + d ∈ Win (n + 1)
        then qz S n κ 0 (δd I u) (δd J (u + d)) else 0)
      = Bz S n κ (δd I 0) (δd J d) := by
  have shift : ∀ u : Z2, qz S n κ 0 (δd I u) (δd J (u + d))
      = qz S n κ (-u) (δd I 0) (δd J d) := by
    intro u
    have h := qz_tr S n κ u (-u) (δd I 0) (δd J d)
    rw [neg_add_cancel, tr_δ, tr_δ, zero_add, add_comm d u] at h
    exact h
  have drop : ∀ u ∈ Win (n + 1), (if u + d ∈ Win (n + 1)
        then qz S n κ 0 (δd I u) (δd J (u + d)) else 0)
      = qz S n κ (-u) (δd I 0) (δd J d) := by
    intro u _
    split_ifs with h
    · exact shift u
    · symm
      rw [← shift u, qz_comm, qz_zero_left]
      intro c
      refine h (mem_Win.2 ?_)
      simpa only [Prod.fst_zero, Prod.snd_zero, zero_sub, abs_neg, Nat.cast_add,
        Nat.cast_one] using c
  rw [sum_congr rfl drop]
  have neg : ∑ u ∈ Win (n + 1), qz S n κ (-u) (δd I 0) (δd J d)
      = ∑ x ∈ Win (n + 1), qz S n κ x (δd I 0) (δd J d) := by
    refine sum_nbij' (fun u => -u) (fun u => -u) (fun u hu => ?_) (fun u hu => ?_)
      (fun u _ => neg_neg u) (fun u _ => neg_neg u) (fun u _ => rfl)
    all_goals
      rw [mem_Win] at hu ⊢
      simpa only [Prod.fst_neg, Prod.snd_neg, abs_neg] using hu
  rw [neg]
  refine sum_qz S n κ _ _ _ (fun i _ l hl => ?_) (fun i _ z hz => ?_)
  · have h := vz_near S n κ I 0 i l hl
    rw [mem_Win]
    simpa using h
  · have h := pz_near S n κ I 0 i z hz
    rw [mem_Win]
    simpa using h

end UVLean.Eb
