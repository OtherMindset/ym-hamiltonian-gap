/- Job Eb8a: the truncated field and the quadratic part at `U = 1`, on `ℤ²`. -/
import LongTable.QuadMin
import LongTable.Curl2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported

open Finset UVLean.QuadBound UVLean.QuadMin UVLean.Curl2

namespace UVLean.Eb

abbrev Z2 := ℤ × ℤ
abbrev Lk := Z2 × Fin 2
/-- real data: a link field and a plaquette field with finite support -/
abbrev Dat := (Lk →₀ ℝ) × (Z2 →₀ ℝ)

def u0 : Z2 := (1, 0)
def u1 : Z2 := (0, 1)

/-- column of the scalar curl at a link -/
noncomputable def colL (l : Lk) : Z2 →₀ ℝ :=
  if l.2 = 0 then Finsupp.single l.1 1 - Finsupp.single (l.1 - u1) 1
  else Finsupp.single (l.1 - u0) 1 - Finsupp.single l.1 1

/-- column of the adjoint curl at a plaquette -/
noncomputable def colA (z : Z2) : Lk →₀ ℝ :=
  Finsupp.single (z, 0) 1 + Finsupp.single (z + u0, 1) 1 - Finsupp.single (z + u1, 0) 1
    - Finsupp.single (z, 1) 1

/-- the scalar curl -/
noncomputable def Lz : (Lk →₀ ℝ) →ₗ[ℝ] (Z2 →₀ ℝ) := Finsupp.linearCombination ℝ colL
/-- its adjoint -/
noncomputable def Az : (Z2 →₀ ℝ) →ₗ[ℝ] (Lk →₀ ℝ) := Finsupp.linearCombination ℝ colA

/-- `w⁽ⁿ⁾`, linear in the data -/
noncomputable def wz (S : ℕ) (κ : ℝ) : ℕ → ℕ → Dat →ₗ[ℝ] (Lk →₀ ℝ)
  | 0, _ => 0
  | n + 1, i =>
      if 1 ≤ i ∧ i < S then
        (-(2 * κ)) • ∑ j ∈ Ioo 0 S, gr S i j •
          (Az ∘ₗ (LinearMap.snd ℝ _ _ + ((j : ℝ) / S) • (Lz ∘ₗ LinearMap.fst ℝ _ _)
            + Lz ∘ₗ wz S κ n j))
      else 0

/-- `θ + w′_i` -/
noncomputable def vz (S n : ℕ) (κ : ℝ) (i : ℕ) : Dat →ₗ[ℝ] (Lk →₀ ℝ) :=
  LinearMap.fst ℝ _ _ + (S : ℝ) • (wz S κ n (i + 1) - wz S κ n i)

/-- `Φ_i = F + L(s_iθ + w_i)` -/
noncomputable def pz (S n : ℕ) (κ : ℝ) (i : ℕ) : Dat →ₗ[ℝ] (Z2 →₀ ℝ) :=
  LinearMap.snd ℝ _ _ + Lz ∘ₗ (((i : ℝ) / S) • LinearMap.fst ℝ _ _ + wz S κ n i)

/-- the `ℓ²` pairing of finitely supported functions -/
noncomputable def ip {α : Type} : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun a => Finsupp.lapply a)

theorem ip_apply {α : Type} (x y : α →₀ ℝ) : ip x y = x.sum fun a r => r * y a := by
  simp [ip, Finsupp.linearCombination_apply, Finsupp.sum]

theorem ip_single {α : Type} [DecidableEq α] (a b : α) (r s : ℝ) :
    ip (Finsupp.single a r) (Finsupp.single b s) = if a = b then r * s else 0 := by
  rw [ip_apply, Finsupp.sum_single_index (zero_mul _), Finsupp.single_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

theorem ip_comm {α : Type} (x y : α →₀ ℝ) : ip x y = ip y x := by
  classical
  have h : (ip : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ) →ₗ[ℝ] ℝ) = ip.flip := by
    refine Finsupp.lhom_ext fun a r => Finsupp.lhom_ext fun b s => ?_
    rw [LinearMap.flip_apply, ip_single, ip_single]
    by_cases h : a = b
    · subst h; simp [mul_comm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  exact congrArg (fun m => m x y) h

/-- the bilinear form of `𝒬¹` -/
noncomputable def Bz (S n : ℕ) (κ : ℝ) (d d' : Dat) : ℝ :=
  (1 / (2 * (S : ℝ))) * ∑ i ∈ range S, ip (vz S n κ i d) (vz S n κ i d')
    + (κ / S) * Sp S (fun i => ip (pz S n κ i d) (pz S n κ i d'))

theorem Bz_comm (S n : ℕ) (κ : ℝ) (d d' : Dat) : Bz S n κ d d' = Bz S n κ d' d := by
  unfold Bz
  congr 1
  · exact congrArg _ (sum_congr rfl fun i _ => ip_comm _ _)
  · exact congrArg _ (congrArg _ (funext fun i => ip_comm _ _))

/-- `Bz` as a bilinear map -/
noncomputable def BzL (S n : ℕ) (κ : ℝ) : Dat →ₗ[ℝ] Dat →ₗ[ℝ] ℝ :=
  (1 / (2 * (S : ℝ))) • ∑ i ∈ range S, (ip.compl₁₂ (vz S n κ i) (vz S n κ i))
    + (κ / S) • ∑ i ∈ range (S + 1), wt S i • (ip.compl₁₂ (pz S n κ i) (pz S n κ i))

theorem BzL_apply (S n : ℕ) (κ : ℝ) (d d' : Dat) : BzL S n κ d d' = Bz S n κ d d' := by
  simp [BzL, Bz, Sp, LinearMap.sum_apply]

/-! ### the large torus -/

section torus
variable (N : ℕ) [NeZero N]

def pt (z : Z2) : UVLean.Curl2.P N N := ((z.1 : ZMod N), (z.2 : ZMod N))
def ptl (l : Lk) : LinkS N N := (pt N l.1, l.2)

/-- periodisation of a finitely supported function -/
noncomputable def push {α β : Type} [Fintype β] (p : α → β) :
    (α →₀ ℝ) →ₗ[ℝ] PiLp 2 (fun _ : β => ℝ) :=
  (WithLp.linearEquiv 2 ℝ (β → ℝ)).symm.toLinearMap ∘ₗ
    (Finsupp.linearEquivFunOnFinite ℝ ℝ β).toLinearMap ∘ₗ Finsupp.lmapDomain ℝ ℝ p

theorem push_apply {α β : Type} [Fintype β] (p : α → β) (x : α →₀ ℝ) (b : β) :
    push p x b = Finsupp.mapDomain p x b := rfl

theorem push_single {α β : Type} [Fintype β] [DecidableEq β] (p : α → β) (a : α) (r : ℝ) :
    push p (Finsupp.single a r) = PiLp.single 2 (p a) r := by
  ext b
  rw [push_apply, Finsupp.mapDomain_single, PiLp.single_apply, Finsupp.single_apply]
  by_cases h : b = p a
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

/-- the norm is kept when the support embeds -/
theorem push_norm {α β : Type} [Fintype β] (p : α → β) (x : α →₀ ℝ)
    (h : Set.InjOn p x.support) : ‖push p x‖ ^ 2 = ip x x := by
  classical
  rw [PiLp.norm_sq_eq_of_L2, ip_apply]
  have e : ∀ a ∈ x.support, push p x (p a) = x a := by
    intro a ha
    rw [push_apply]
    exact Finsupp.mapDomain_apply' _ x subset_rfl h ha
  rw [← sum_subset (subset_univ (x.support.image p))]
  · rw [sum_image h]
    refine sum_congr rfl fun a ha => ?_
    rw [e a ha, Real.norm_eq_abs, sq_abs, sq]
  · intro b _ hb
    have : push p x b = 0 := by
      rw [push_apply]
      refine Finsupp.notMem_support_iff.1 fun hm => hb ?_
      exact Finsupp.mapDomain_support hm
    rw [this, norm_zero, zero_pow two_ne_zero]

/-- the curl of the torus with trivial transports -/
noncomputable def LT : EE N N ℝ →ₗ[ℝ] FF N N ℝ :=
  curlL (fun _ => LinearIsometryEquiv.refl ℝ ℝ) (fun _ => LinearIsometryEquiv.refl ℝ ℝ)
    (fun _ => LinearIsometryEquiv.refl ℝ ℝ) (fun _ => LinearIsometryEquiv.refl ℝ ℝ)

theorem LT_apply (y : EE N N ℝ) (z : UVLean.Curl2.P N N) :
    LT N y z = y (z, 0) + y (z + e0, 1) - y (z + e1, 0) - y (z, 1) := rfl

theorem LT_bound (y : EE N N ℝ) : ‖LT N y‖ ^ 2 ≤ 8 * ‖y‖ ^ 2 := curlL_bound _ _ _ _ y

theorem pt_add (z z' : Z2) : pt N (z + z') = pt N z + pt N z' := by
  simp [pt, Prod.ext_iff]
theorem pt_sub (z z' : Z2) : pt N (z - z') = pt N z - pt N z' := by
  simp [pt, Prod.ext_iff]
theorem pt_u0 : pt N u0 = e0 := by simp [pt, u0, e0]
theorem pt_u1 : pt N u1 = e1 := by simp [pt, u1, e1]

theorem single_link (a : LinkS N N) (r : ℝ) (l : LinkS N N) :
    (PiLp.single 2 a r : EE N N ℝ) l = if l = a then r else 0 := by
  rw [PiLp.single_apply]

theorem inter_L (y : Lk →₀ ℝ) : LT N (push (ptl N) y) = push (pt N) (Lz y) := by
  have h : LT N ∘ₗ push (ptl N) = push (pt N) ∘ₗ Lz := by
    refine Finsupp.lhom_ext fun l r => ?_
    have e : Finsupp.single l r = r • Finsupp.single l (1 : ℝ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Lz, Finsupp.linearCombination_single, one_smul,
      push_single]
    obtain ⟨x, μ⟩ := l
    ext z
    rw [LT_apply]
    simp only [single_link, ptl, Prod.mk.injEq]
    fin_cases μ
    · have a : (z + e1 = pt N x) ↔ (z = pt N x - e1) := eq_sub_iff_add_eq.symm
      simp [colL, push_single, PiLp.single_apply, pt_sub, pt_u1, a]
    · have a : (z + e0 = pt N x) ↔ (z = pt N x - e0) := eq_sub_iff_add_eq.symm
      simp [colL, push_single, PiLp.single_apply, pt_sub, pt_u0, a]
  exact congrArg (fun m => m y) h

theorem inter_A (f : Z2 →₀ ℝ) : Ls (LT N) (push (pt N) f) = push (ptl N) (Az f) := by
  have h : Ls (LT N) ∘ₗ push (pt N) = push (ptl N) ∘ₗ Az := by
    refine Finsupp.lhom_ext fun z r => ?_
    have e : Finsupp.single z r = r • Finsupp.single z (1 : ℝ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul]
    congr 1
    refine ext_inner_right ℝ fun y => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Az, Finsupp.linearCombination_single, one_smul,
      Ls, LinearMap.adjoint_inner_left]
    simp only [colA, map_add, map_sub, push_single, inner_add_left, inner_sub_left,
      EuclideanSpace.inner_single_left, map_one, one_mul, ptl, pt_add, pt_u0, pt_u1]
    rw [LT_apply]
  exact congrArg (fun m => m f) h

/-- `w⁽ⁿ⁾` on the torus: `n` steps of the fixed-point map from `0` -/
noncomputable def wT (S n : ℕ) (κ : ℝ) (θ : EE N N ℝ) (f : FF N N ℝ) : ℕ → EE N N ℝ :=
  extN ((UVLean.QuadMin.Phi (LT N) S κ θ f)^[n] (fun _ => 0))

theorem wT_zero (S : ℕ) (κ : ℝ) (θ : EE N N ℝ) (f : FF N N ℝ) (i : ℕ) :
    wT N S 0 κ θ f i = 0 := by
  unfold wT extN
  split_ifs <;> rfl

theorem wT_succ (S n : ℕ) (κ : ℝ) (θ : EE N N ℝ) (f : FF N N ℝ) (i : ℕ) :
    wT N S (n + 1) κ θ f i
      = if 1 ≤ i ∧ i < S then Rhs (LT N) S κ θ f (wT N S n κ θ f) i else 0 := by
  unfold wT
  rw [Function.iterate_succ_apply']
  set x := (UVLean.QuadMin.Phi (LT N) S κ θ f)^[n] (fun _ => 0)
  by_cases h : i < S + 1
  · simp only [extN, dite_eq_left h, UVLean.QuadMin.Phi]
    try rfl
  · have : ¬ (1 ≤ i ∧ i < S) := by omega
    simp only [extN, dite_eq_right h, ite_eq_right this]

theorem wT_push (S n : ℕ) (κ : ℝ) (d : Dat) (i : ℕ) :
    wT N S n κ (push (ptl N) d.1) (push (pt N) d.2) i = push (ptl N) (wz S κ n i d) := by
  induction n generalizing i with
  | zero => rw [wT_zero, wz, LinearMap.zero_apply, map_zero]
  | succ n ih =>
    rw [wT_succ, wz]
    split_ifs with h
    · unfold Rhs
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      congr 1
      rw [ih j, inter_L, inter_L, ← map_smul, ← map_add, ← map_add, inter_A]
      rfl
    · rw [LinearMap.zero_apply, map_zero]

theorem v_push (S n : ℕ) (κ : ℝ) (d : Dat) (i : ℕ) :
    push (ptl N) d.1 + (S : ℝ) • (wT N S n κ (push (ptl N) d.1) (push (pt N) d.2) (i + 1)
        - wT N S n κ (push (ptl N) d.1) (push (pt N) d.2) i)
      = push (ptl N) (vz S n κ i d) := by
  rw [wT_push, wT_push]
  simp only [vz, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.fst_apply, map_add, map_smul, map_sub]

theorem p_push (S n : ℕ) (κ : ℝ) (d : Dat) (i : ℕ) :
    push (pt N) d.2 + LT N (((i : ℝ) / S) • push (ptl N) d.1
        + wT N S n κ (push (ptl N) d.1) (push (pt N) d.2) i)
      = push (pt N) (pz S n κ i d) := by
  rw [wT_push, ← map_smul, ← map_add, inter_L, ← map_add]
  rfl

end torus

/-! ### a torus on which given finite sets embed -/

theorem cast_inj {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = (b : ZMod N)) (hs : |a| + |b| < N) :
    a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have h2 : |b - a| < (N : ℤ) := lt_of_le_of_lt (abs_sub _ _) (by omega)
  have := Int.eq_zero_of_abs_lt_dvd h h2
  omega

theorem exists_torus (T : Finset Z2) : ∃ N : ℕ, 0 < N ∧ Set.InjOn (pt N) (T : Set Z2) := by
  set B : ℕ := ∑ z ∈ T, (z.1.natAbs + z.2.natAbs) with hB
  refine ⟨2 * B + 1, by omega, fun a ha b hb h => ?_⟩
  have ka : a.1.natAbs + a.2.natAbs ≤ B :=
    single_le_sum (f := fun z : Z2 => z.1.natAbs + z.2.natAbs) (fun _ _ => Nat.zero_le _) ha
  have kb : b.1.natAbs + b.2.natAbs ≤ B :=
    single_le_sum (f := fun z : Z2 => z.1.natAbs + z.2.natAbs) (fun _ _ => Nat.zero_le _) hb
  simp only [pt, Prod.mk.injEq] at h
  refine Prod.ext (cast_inj h.1 ?_) (cast_inj h.2 ?_)
  · rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; omega
  · rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; omega

/-- one torus that embeds `θ`, `F`, all `θ + w′_i` and all `Φ_i` -/
theorem good_torus (S n : ℕ) (κ : ℝ) (d : Dat) : ∃ N : ℕ, 0 < N ∧
    Set.InjOn (ptl N) d.1.support ∧ Set.InjOn (pt N) d.2.support ∧
    (∀ i ∈ range (S + 1), Set.InjOn (ptl N) (vz S n κ i d).support) ∧
    (∀ i ∈ range (S + 1), Set.InjOn (pt N) (pz S n κ i d).support) := by
  classical
  set T : Finset Z2 := d.1.support.image Prod.fst ∪ d.2.support ∪
    (range (S + 1)).biUnion (fun i => (vz S n κ i d).support.image Prod.fst
      ∪ (pz S n κ i d).support) with hT
  obtain ⟨N, hN, inj⟩ := exists_torus T
  have links : ∀ x : Lk →₀ ℝ, x.support.image Prod.fst ⊆ T → Set.InjOn (ptl N) x.support := by
    intro x hx a ha b hb h
    simp only [ptl, Prod.mk.injEq] at h
    refine Prod.ext (inj ?_ ?_ h.1) h.2
    · exact mem_coe.2 (hx (mem_image_of_mem _ ha))
    · exact mem_coe.2 (hx (mem_image_of_mem _ hb))
  refine ⟨N, hN, links _ ?_, inj.mono (coe_subset.2 ?_), fun i hi => links _ ?_,
    fun i hi => inj.mono (coe_subset.2 ?_)⟩
  · intro z hz; rw [hT]; exact mem_union_left _ (mem_union_left _ hz)
  · intro z hz; rw [hT]; exact mem_union_left _ (mem_union_right _ hz)
  · intro z hz; rw [hT]
    exact mem_union_right _ (mem_biUnion.2 ⟨i, hi, mem_union_left _ hz⟩)
  · intro z hz; rw [hT]
    exact mem_union_right _ (mem_biUnion.2 ⟨i, hi, mem_union_right _ hz⟩)

/-- **`𝒬¹` is `Qfun` of the scalar curl with `w = w⁽ⁿ⁾`**, on every torus that embeds the fields -/
theorem Bz_eq_Qfun (S n : ℕ) (κ : ℝ) (d : Dat) (N : ℕ) [NeZero N]
    (hv : ∀ i ∈ range (S + 1), Set.InjOn (ptl N) (vz S n κ i d).support)
    (hp : ∀ i ∈ range (S + 1), Set.InjOn (pt N) (pz S n κ i d).support) :
    Bz S n κ d d = Qfun (LT N) S κ (push (ptl N) d.1) (push (pt N) d.2)
      (wT N S n κ (push (ptl N) d.1) (push (pt N) d.2)) := by
  unfold Bz Qfun
  congr 1
  · congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [v_push, push_norm _ _ (hv i (mem_range.2 (by have := mem_range.1 hi; omega)))]
  · congr 1
    unfold Sp
    refine sum_congr rfl fun i hi => ?_
    dsimp only
    rw [p_push, push_norm _ _ (hp i hi)]

end UVLean.Eb
