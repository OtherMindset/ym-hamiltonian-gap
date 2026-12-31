/- Job Eb8c, part 4: the local price `ε_p`, the identity `𝒬 = kernel form + Σ_p ε_p`, gauge
   invariance, locality and the bound.  No `sorry`. -/
import LongTable.Eb8c3

open Finset UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3
open scoped RealInnerProductSpace

namespace UVLean.Eb
set_option linter.unusedSectionVars false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {L : ℕ} [NeZero L]

/-! ### standard paths in two dimensions -/

/-- `k` steps from `w` in direction `μ`, as `Lat3.seg` -/
def seg2 (U : Link L → G) (w : Sites L) (μ : Fin 2) (k : ℤ) : G :=
  if 0 ≤ k then ((List.range k.toNat).map fun j : ℕ => U (w + j • eμ μ, μ)).prod
  else ((List.range (-k).toNat).map fun j : ℕ => (U (w - (j + 1) • eμ μ, μ))⁻¹).prod

/-- first direction 1, then direction 2 -/
def raw2 (U : Link L → G) (x : Sites L) (d : Z2) : G :=
  seg2 U x 0 d.1 * seg2 U (x + pt L (d.1, 0)) 1 d.2

/-- `d` is lexicographically positive -/
def lex2 (d : Z2) : Prop := 0 < d.1 ∨ (d.1 = 0 ∧ 0 < d.2)

open Classical in
/-- the standard path from `x` to `x + d` -/
noncomputable def T2 (U : Link L → G) (x : Sites L) (d : Z2) : G :=
  if lex2 d then raw2 U x d else (raw2 U (x + pt L d) (-d))⁻¹

theorem prod_tele (X h : ℕ → G) (g : ℕ → G) (n : ℕ)
    (e : ∀ j < n, g j = h j * X j * (h (j + 1))⁻¹) :
    ((List.range n).map g).prod = h 0 * ((List.range n).map X).prod * (h n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.prod_range_succ, List.prod_range_succ, ih (fun j hj => e j (by omega)),
      e n (by omega)]
    group

theorem eμ_pt (μ : Fin 2) : (eμ μ : Sites L) = pt L (if μ = 0 then (1, 0) else (0, 1)) := by
  fin_cases μ <;> simp [eμ, pt, e0, e1]

theorem seg2_cov (h : Sites L → G) (U : Link L → G) (w : Sites L) (μ : Fin 2) (k : ℤ) :
    seg2 (gactS h U) w μ k = h w * seg2 U w μ k * (h (w + k • eμ μ))⁻¹ := by
  unfold seg2
  split_ifs with hk
  · rw [prod_tele (fun j => U (w + j • eμ μ, μ)) (fun j => h (w + j • eμ μ))]
    · have e : (k.toNat : ℕ) • (eμ μ : Sites L) = k • eμ μ := by
        rw [← natCast_zsmul, Int.toNat_of_nonneg hk]
      simp only [zero_smul, add_zero, e]
    · intro j _
      unfold gactS
      simp only [add_smul, one_smul, add_assoc]
  · have hk' : 0 ≤ -k := by omega
    rw [prod_tele (fun j => (U (w - (j + 1) • eμ μ, μ))⁻¹) (fun j => h (w - j • eμ μ))]
    · have e : w - ((-k).toNat : ℕ) • (eμ μ : Sites L) = w + k • eμ μ := by
        rw [← natCast_zsmul, Int.toNat_of_nonneg hk', neg_smul, sub_neg_eq_add]
      simp only [zero_smul, sub_zero, e]
    · intro j _
      unfold gactS
      have e : w - (j + 1) • (eμ μ : Sites L) + eμ μ = w - j • eμ μ := by
        rw [add_smul, one_smul]; abel
      simp only [e]
      group

theorem smul_eμ0 (k : ℤ) : k • (eμ 0 : Sites L) = pt L (k, 0) := by
  simp [eμ, e0, pt, Prod.ext_iff]

theorem smul_eμ1 (k : ℤ) : k • (eμ 1 : Sites L) = pt L (0, k) := by
  simp [eμ, e1, pt, Prod.ext_iff]

theorem raw2_cov (h : Sites L → G) (U : Link L → G) (x : Sites L) (d : Z2) :
    raw2 (gactS h U) x d = h x * raw2 U x d * (h (x + pt L d))⁻¹ := by
  unfold raw2
  rw [seg2_cov, seg2_cov, smul_eμ0, smul_eμ1]
  have e : x + pt L (d.1, 0) + pt L (0, d.2) = x + pt L d := by
    rw [add_assoc, ← pt_add]
    simp
  rw [e]
  group

theorem T2_cov (h : Sites L → G) (U : Link L → G) (x : Sites L) (d : Z2) :
    T2 (gactS h U) x d = h x * T2 U x d * (h (x + pt L d))⁻¹ := by
  unfold T2
  split_ifs
  · exact raw2_cov h U x d
  · rw [raw2_cov]
    have e : x + pt L d + pt L (-d) = x := by
      rw [add_assoc, ← pt_add, add_neg_cancel]
      simp [pt, Prod.ext_iff]
    rw [e]
    group

/-- all links whose base is within `K` of `p` satisfy `P` -/
def AllW (p : Sites L) (K : ℕ) (P : Link L → Prop) : Prop :=
  ∀ z : Z2, |z.1| ≤ K → |z.2| ≤ K → ∀ μ : Fin 2, P (p + pt L z, μ)

/-- the links read by a segment: their bases -/
theorem seg2_mem (p : Sites L) (R : ℕ) (z : Z2) (μ : Fin 2) (k : ℤ)
    (h1 : |z.1| ≤ R ∧ |z.2| ≤ R)
    (h2 : |z.1 + (if μ = 0 then k else 0)| ≤ R ∧ |z.2 + (if μ = 0 then 0 else k)| ≤ R) :
    (0 ≤ k → ∀ j < k.toNat, ∃ y : Z2, |y.1| ≤ R ∧ |y.2| ≤ R
        ∧ p + pt L z + j • eμ μ = p + pt L y)
      ∧ (¬ 0 ≤ k → ∀ j < (-k).toNat, ∃ y : Z2, |y.1| ≤ R ∧ |y.2| ≤ R
        ∧ p + pt L z - (j + 1) • eμ μ = p + pt L y) := by
  simp only [abs_le] at h1 h2
  constructor
  · intro hk j hj
    have hj' : (j : ℤ) < k := by omega
    refine ⟨(z.1 + (if μ = 0 then (j : ℤ) else 0), z.2 + (if μ = 0 then 0 else (j : ℤ))),
      ?_, ?_, ?_⟩
    · rw [abs_le]; dsimp only; split_ifs at h2 ⊢ <;> omega
    · rw [abs_le]; dsimp only; split_ifs at h2 ⊢ <;> omega
    · fin_cases μ <;> simp [eμ, e0, e1, pt, Prod.ext_iff] <;> ring
  · intro hk j hj
    have hj' : (j : ℤ) < -k := by omega
    refine ⟨(z.1 - (if μ = 0 then (j : ℤ) + 1 else 0), z.2 - (if μ = 0 then 0 else (j : ℤ) + 1)),
      ?_, ?_, ?_⟩
    · rw [abs_le]; dsimp only; split_ifs at h2 ⊢ <;> omega
    · rw [abs_le]; dsimp only; split_ifs at h2 ⊢ <;> omega
    · fin_cases μ <;> simp [eμ, e0, e1, pt, Prod.ext_iff] <;> ring

theorem seg2_congr (U U' : Link L → G) (p : Sites L) (R : ℕ)
    (h : AllW p R (fun l => U l = U' l)) (z : Z2) (μ : Fin 2) (k : ℤ)
    (h1 : |z.1| ≤ R ∧ |z.2| ≤ R)
    (h2 : |z.1 + (if μ = 0 then k else 0)| ≤ R ∧ |z.2 + (if μ = 0 then 0 else k)| ≤ R) :
    seg2 U (p + pt L z) μ k = seg2 U' (p + pt L z) μ k := by
  have m := seg2_mem (L := L) p R z μ k h1 h2
  unfold seg2
  split_ifs with hk
  · refine congrArg _ (List.map_congr_left fun j hj => ?_)
    obtain ⟨y, y1, y2, e⟩ := m.1 hk j (List.mem_range.1 hj)
    rw [e]; exact h y y1 y2 μ
  · refine congrArg _ (List.map_congr_left fun j hj => ?_)
    obtain ⟨y, y1, y2, e⟩ := m.2 hk j (List.mem_range.1 hj)
    rw [e]; exact congrArg _ (h y y1 y2 μ)

theorem seg2_le (H : GrpOK Lg) (U : Link L → G) (p : Sites L) (R : ℕ) {s : ℝ}
    (h : AllW p R (fun l => Lg.dist1 (U l) ≤ s)) (z : Z2) (μ : Fin 2) (k : ℤ)
    (h1 : |z.1| ≤ R ∧ |z.2| ≤ R)
    (h2 : |z.1 + (if μ = 0 then k else 0)| ≤ R ∧ |z.2 + (if μ = 0 then 0 else k)| ≤ R) :
    Lg.dist1 (seg2 U (p + pt L z) μ k) ≤ (k.natAbs : ℝ) * s := by
  have m := seg2_mem (L := L) p R z μ k h1 h2
  have prod : ∀ (n : ℕ) (g : ℕ → G), (∀ j < n, Lg.dist1 (g j) ≤ s) →
      Lg.dist1 ((List.range n).map g).prod ≤ n * s := by
    intro n g
    induction n with
    | zero => intro _; simp [Lg.dist1_one]
    | succ n ih =>
      intro hg
      rw [List.prod_range_succ]
      refine (H.mul _ _).trans ?_
      push_cast
      have a := ih (fun j hj => hg j (by omega))
      have b := hg n (by omega)
      linarith
  unfold seg2
  split_ifs with hk
  · have e : k.natAbs = k.toNat := by omega
    rw [e]
    refine prod _ _ (fun j hj => ?_)
    obtain ⟨y, y1, y2, e'⟩ := m.1 hk j hj
    rw [e']; exact h y y1 y2 μ
  · have e : k.natAbs = (-k).toNat := by omega
    rw [e]
    refine prod _ _ (fun j hj => ?_)
    obtain ⟨y, y1, y2, e'⟩ := m.2 hk j hj
    rw [e', Lg.dist1_inv]; exact h y y1 y2 μ

/-- `T` between two points of the window reads links of the window only -/
theorem T2_congr (U U' : Link L → G) (p : Sites L) (R : ℕ) (h : AllW p R (fun l => U l = U' l))
    (u v : Z2) (hu : |u.1| ≤ R ∧ |u.2| ≤ R) (hv : |v.1| ≤ R ∧ |v.2| ≤ R) :
    T2 U (p + pt L u) (v - u) = T2 U' (p + pt L u) (v - u) := by
  have raw : ∀ a b : Z2, (|a.1| ≤ R ∧ |a.2| ≤ R) → (|b.1| ≤ R ∧ |b.2| ≤ R) →
      raw2 U (p + pt L a) (b - a) = raw2 U' (p + pt L a) (b - a) := by
    intro a b ha hb
    unfold raw2
    have e : p + pt L a + pt L ((b - a).1, 0) = p + pt L (b.1, a.2) := by
      rw [add_assoc, ← pt_add]
      congr 2
      ext <;> simp
    rw [e]
    have i1 : |(b.1, a.2).1| ≤ (R : ℤ) ∧ |(b.1, a.2).2| ≤ (R : ℤ) := ⟨hb.1, ha.2⟩
    rw [seg2_congr U U' p R h a 0 _ ha, seg2_congr U U' p R h (b.1, a.2) 1 _ i1]
    · simp only [Fin.reduceEq, ite_false, add_zero, Prod.snd_sub, add_sub_cancel]
      exact hb
    · simp only [ite_true, add_zero, Prod.fst_sub, add_sub_cancel]
      exact ⟨hb.1, ha.2⟩
  unfold T2
  have e : p + pt L u + pt L (v - u) = p + pt L v := by rw [add_assoc, ← pt_add, add_sub_cancel]
  split_ifs
  · exact raw u v hu hv
  · rw [e, neg_sub, raw v u hv hu]

theorem T2_le (H : GrpOK Lg) (U : Link L → G) (p : Sites L) (R : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (h : AllW p R (fun l => Lg.dist1 (U l) ≤ s))
    (u v : Z2) (hu : |u.1| ≤ R ∧ |u.2| ≤ R) (hv : |v.1| ≤ R ∧ |v.2| ≤ R) :
    Lg.dist1 (T2 U (p + pt L u) (v - u)) ≤ 4 * R * s := by
  have raw : ∀ a b : Z2, (|a.1| ≤ R ∧ |a.2| ≤ R) → (|b.1| ≤ R ∧ |b.2| ≤ R) →
      Lg.dist1 (raw2 U (p + pt L a) (b - a)) ≤ 4 * R * s := by
    intro a b ha hb
    unfold raw2
    have e : p + pt L a + pt L ((b - a).1, 0) = p + pt L (b.1, a.2) := by
      rw [add_assoc, ← pt_add]
      congr 2
      ext <;> simp
    rw [e]
    have i1 : |(b.1, a.2).1| ≤ (R : ℤ) ∧ |(b.1, a.2).2| ≤ (R : ℤ) := ⟨hb.1, ha.2⟩
    have x := seg2_le Lg H U p R h a 0 (b - a).1 ha (by
      simp only [ite_true, add_zero, Prod.fst_sub, add_sub_cancel]; exact ⟨hb.1, ha.2⟩)
    have y := seg2_le Lg H U p R h (b.1, a.2) 1 (b - a).2 i1 (by
      simp only [Fin.reduceEq, ite_false, add_zero, Prod.snd_sub, add_sub_cancel]; exact hb)
    refine (H.mul _ _).trans ((add_le_add x y).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hs
    have c : (b - a).1.natAbs + (b - a).2.natAbs ≤ 4 * R := by
      simp only [abs_le] at ha hb
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega
    exact_mod_cast c
  unfold T2
  have e : p + pt L u + pt L (v - u) = p + pt L v := by rw [add_assoc, ← pt_add, add_sub_cancel]
  split_ifs
  · exact raw u v hu hv
  · rw [e, neg_sub, Lg.dist1_inv]
    exact raw v u hv hu

/-! ### the price -/

/-- the three components: the magnetic field and the two electric fields, carried to the site -/
noncomputable def fI (U : Link L → G) (θ : EE L L Lg.𝔤) (F : FF L L Lg.𝔤) (x : Sites L) :
    Fin 3 → Lg.𝔤 :=
  ![F x, -Lg.Ad (U (x, 0)) (θ (x, 0)), -Lg.Ad (U (x, 1)) (θ (x, 1))]

/-- the transported bracket between the sites `x` and `x + d` -/
noncomputable def br (U : Link L → G) (θ : EE L L Lg.𝔤) (F : FF L L Lg.𝔤) (I J : Fin 3)
    (x : Sites L) (d : Z2) : ℝ :=
  ⟪fI Lg U θ F x I, Lg.Ad (T2 U x d) (fI Lg U θ F (x + pt L d) J)⟫

/-- the part of the kernel form assigned to the site `p` -/
noncomputable def kp (U : Link L → G) (S n : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤) (F : FF L L Lg.𝔤)
    (p : Sites L) : ℝ :=
  ∑ k ∈ (univ : Finset (Fin 3)) ×ˢ Win (n + 1),
    ∑ k' ∈ (univ : Finset (Fin 3)) ×ˢ Win (n + 1),
      qz S n κ 0 (δd k.1 k.2) (δd k'.1 k'.2)
        * br Lg U θ F k.1 k'.1 (p + pt L k.2) (k'.2 - k.2)

/-- **the local price** `ε_p` -/
noncomputable def eps (U : Link L → G) (S n : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤) (F : FF L L Lg.𝔤)
    (p : Sites L) : ℝ :=
  qd Lg U S n κ θ F p - kp Lg U S n κ θ F p

/-- **the kernel form**: `Σ_x Σ_{I,J} Σ_d Bz_{IJ}(d) ⟨f_I(x), Ad T f_J(x+d)⟩` -/
noncomputable def KF (U : Link L → G) (S n : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤) (F : FF L L Lg.𝔤) : ℝ :=
  ∑ x : Sites L, ∑ I : Fin 3, ∑ J : Fin 3, ∑ d ∈ Win (2 * n + 2),
    Bz S n κ (δd I 0) (δd J d) * br Lg U θ F I J x d

theorem sum_kp (U : Link L → G) (S n : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤) (F : FF L L Lg.𝔤) :
    ∑ p, kp Lg U S n κ θ F p = KF Lg U S n κ θ F := by
  classical
  have inner : ∀ I J : Fin 3,
      ∑ p : Sites L, ∑ u ∈ Win (n + 1), ∑ v ∈ Win (n + 1),
          qz S n κ 0 (δd I u) (δd J v) * br Lg U θ F I J (p + pt L u) (v - u)
        = ∑ x : Sites L, ∑ d ∈ Win (2 * n + 2),
            Bz S n κ (δd I 0) (δd J d) * br Lg U θ F I J x d := by
    intro I J
    have shift : ∀ u ∈ Win (n + 1),
        ∑ p : Sites L, ∑ v ∈ Win (n + 1),
            qz S n κ 0 (δd I u) (δd J v) * br Lg U θ F I J (p + pt L u) (v - u)
          = ∑ x : Sites L, ∑ d ∈ Win (2 * n + 2),
              (if u + d ∈ Win (n + 1) then qz S n κ 0 (δd I u) (δd J (u + d)) else 0)
                * br Lg U θ F I J x d := by
      intro u hu
      refine Fintype.sum_equiv (Equiv.addRight (pt L u)) _ _ fun p => ?_
      simp only [Equiv.coe_addRight, ite_mul, zero_mul]
      rw [← sum_filter]
      refine sum_nbij' (fun v => v - u) (fun d => u + d) (fun v hv => ?_) (fun d hd => ?_)
        (fun v _ => by simp) (fun d _ => by simp) (fun v _ => by simp)
      · rw [mem_filter, add_sub_cancel]
        refine ⟨?_, hv⟩
        rw [mem_Win, abs_le, abs_le] at hu hv ⊢
        simp only [Prod.fst_sub, Prod.snd_sub]
        omega
      · exact (mem_filter.1 hd).2
    rw [sum_comm, sum_congr rfl shift, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_mul, sum_coeff]
  unfold kp KF
  simp only [sum_product]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  have swap : ∀ p : Sites L,
      ∑ u ∈ Win (n + 1), ∑ J : Fin 3, ∑ v ∈ Win (n + 1),
          qz S n κ 0 (δd I u) (δd J v) * br Lg U θ F I J (p + pt L u) (v - u)
        = ∑ J : Fin 3, ∑ u ∈ Win (n + 1), ∑ v ∈ Win (n + 1),
          qz S n κ 0 (δd I u) (δd J v) * br Lg U θ F I J (p + pt L u) (v - u) := fun p => sum_comm
  rw [sum_congr rfl fun p _ => swap p, sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun J _ => inner I J

/-- **the identity**: `𝒬 = kernel form + Σ_p ε_p` -/
theorem Q_split (U : Link L → G) (S n : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤) (F : FF L L Lg.𝔤) :
    Qfun (curlU Lg U) S κ θ F (wU Lg U S n κ θ F)
      = KF Lg U S n κ θ F + ∑ p, eps Lg U S n κ θ F p := by
  unfold eps
  rw [sum_sub_distrib, sum_qd, sum_kp]
  ring

/-! ### gauge invariance -/

theorem qd_gauge (h : Sites L → G) (U : Link L → G) (S n : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤)
    (F : FF L L Lg.𝔤) (p : Sites L) :
    qd Lg (gactS h U) S n κ (gaugeY Lg h θ) (gaugeF Lg h F) p = qd Lg U S n κ θ F p := by
  have v : ∀ i ∈ range S, ∀ μ : Fin 2,
      ‖vT Lg (gactS h U) S n κ (gaugeY Lg h θ) (gaugeF Lg h F) i (p, μ)‖
        = ‖vT Lg U S n κ θ F i (p, μ)‖ := by
    intro i hi μ
    have hi' := mem_range.1 hi
    have e : vT Lg (gactS h U) S n κ (gaugeY Lg h θ) (gaugeF Lg h F) i (p, μ)
        = Lg.Ad (h (p + eμ μ)) (vT Lg U S n κ θ F i (p, μ)) := by
      unfold vT
      rw [w_cov Lg h U S κ θ F n (i + 1) (by omega), w_cov Lg h U S κ θ F n i (by omega),
        map_add, map_smul, map_sub]
      rfl
    rw [e, LinearIsometryEquiv.norm_map]
  have q : ∀ i ∈ range (S + 1),
      ‖pT Lg (gactS h U) S n κ (gaugeY Lg h θ) (gaugeF Lg h F) i p‖
        = ‖pT Lg U S n κ θ F i p‖ := by
    intro i hi
    have hi' := mem_range.1 hi
    have e : pT Lg (gactS h U) S n κ (gaugeY Lg h θ) (gaugeF Lg h F) i p
        = Lg.Ad (h p) (pT Lg U S n κ θ F i p) := by
      unfold pT
      have s : ((i : ℝ) / S) • gaugeY Lg h θ
            + wU Lg (gactS h U) S n κ (gaugeY Lg h θ) (gaugeF Lg h F) i
          = gaugeY Lg h (((i : ℝ) / S) • θ + wU Lg U S n κ θ F i) := by
        rw [w_cov Lg h U S κ θ F n i (by omega)]
        ext l
        show ((i : ℝ) / S) • Lg.Ad (h (l.1 + eμ l.2)) (θ l)
              + Lg.Ad (h (l.1 + eμ l.2)) (wU Lg U S n κ θ F i l)
            = Lg.Ad (h (l.1 + eμ l.2)) (((i : ℝ) / S) • θ l + wU Lg U S n κ θ F i l)
        rw [map_add, map_smul]
      rw [s, curlU_covariant]
      show Lg.Ad (h p) (F p) + _ = _
      rw [← map_add]
    rw [e, LinearIsometryEquiv.norm_map]
  unfold qd Sp
  congr 1
  · congr 1
    exact sum_congr rfl fun i hi => sum_congr rfl fun μ _ => by rw [v i hi μ]
  · congr 1
    exact sum_congr rfl fun i hi => by simp only [q i hi]

theorem fI_gauge (h : Sites L → G) (U : Link L → G) (θ : EE L L Lg.𝔤) (F : FF L L Lg.𝔤)
    (x : Sites L) (I : Fin 3) :
    fI Lg (gactS h U) (gaugeY Lg h θ) (gaugeF Lg h F) x I = Lg.Ad (h x) (fI Lg U θ F x I) := by
  have el : ∀ μ : Fin 2, -Lg.Ad (gactS h U (x, μ)) ((gaugeY Lg h θ) (x, μ))
      = Lg.Ad (h x) (-Lg.Ad (U (x, μ)) (θ (x, μ))) := by
    intro μ
    have e : (gaugeY Lg h θ) (x, μ) = Lg.Ad (h (x + eμ μ)) (θ (x, μ)) := rfl
    rw [map_neg, e]
    refine congrArg _ ?_
    have m : ∀ a b : G, ∀ y : Lg.𝔤, Lg.Ad a (Lg.Ad b y) = Lg.Ad (a * b) y := fun a b y => by
      rw [map_mul]; rfl
    rw [m, m]
    refine congrArg (fun g => Lg.Ad g (θ (x, μ))) ?_
    show h x * U (x, μ) * (h (x + eμ μ))⁻¹ * h (x + eμ μ) = h x * U (x, μ)
    group
  fin_cases I
  · rfl
  · exact el 0
  · exact el 1

theorem br_gauge (h : Sites L → G) (U : Link L → G) (θ : EE L L Lg.𝔤) (F : FF L L Lg.𝔤)
    (I J : Fin 3) (x : Sites L) (d : Z2) :
    br Lg (gactS h U) (gaugeY Lg h θ) (gaugeF Lg h F) I J x d = br Lg U θ F I J x d := by
  unfold br
  rw [fI_gauge, fI_gauge, T2_cov]
  have m : ∀ a b : G, ∀ y : Lg.𝔤, Lg.Ad a (Lg.Ad b y) = Lg.Ad (a * b) y := fun a b y => by
    rw [map_mul]; rfl
  rw [m, show h x * T2 U x d * (h (x + pt L d))⁻¹ * h (x + pt L d) = h x * T2 U x d by group,
    ← m, LinearIsometryEquiv.inner_map_map]

/-- **`ε_p` is gauge invariant** -/
theorem eps_gauge (h : Sites L → G) (U : Link L → G) (S n : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤)
    (F : FF L L Lg.𝔤) (p : Sites L) :
    eps Lg (gactS h U) S n κ (gaugeY Lg h θ) (gaugeF Lg h F) p = eps Lg U S n κ θ F p := by
  unfold eps kp
  rw [qd_gauge]
  simp only [br_gauge]

/-! ### the window and the balls -/

theorem pt0 : pt L (0 : Z2) = 0 := by simp [pt, Prod.ext_iff]

theorem eμ_sub (p : Sites L) : p - e1 = p + pt L (0, -1) ∧ p - e0 = p + pt L (-1, 0) := by
  constructor <;> simp [e0, e1, pt, Prod.ext_iff, sub_eq_add_neg]

/-- one step of a ball moves the base of a link by at most one in each coordinate -/
theorem step_pt (p : Sites L) (z : Z2) (μ : Fin 2) (q : Sites L) (l : Link L)
    (hq : q ∈ plaqOf (a := L) (b := L) (p + pt L z, μ)) (hl : l ∈ linksOf (a := L) (b := L) q) :
    ∃ y : Z2, l.1 = p + pt L y ∧ |y.1 - z.1| ≤ 1 ∧ |y.2 - z.2| ≤ 1 := by
  have h0 : (e0 : Sites L) = pt L (1, 0) := by simp [e0, pt]
  have h1 : (e1 : Sites L) = pt L (0, 1) := by simp [e1, pt]
  have n0 : -(e0 : Sites L) = pt L (-1, 0) := by simp [e0, pt, Prod.ext_iff]
  have n1 : -(e1 : Sites L) = pt L (0, -1) := by simp [e1, pt, Prod.ext_iff]
  have o : (0 : Sites L) = pt L (0, 0) := by simp [pt, Prod.ext_iff]
  have qs : ∃ a : Z2, q = p + pt L z + pt L a ∧ ((a = (0, 0)) ∨ (a = (0, -1)) ∨ (a = (-1, 0))) := by
    unfold plaqOf at hq
    split_ifs at hq <;> simp only [mem_insert, mem_singleton] at hq <;> rcases hq with rfl | rfl
    · exact ⟨(0, 0), by rw [← o, add_zero], Or.inl rfl⟩
    · exact ⟨(0, -1), by rw [sub_eq_add_neg, n1], Or.inr (Or.inl rfl)⟩
    · exact ⟨(-1, 0), by rw [sub_eq_add_neg, n0], Or.inr (Or.inr rfl)⟩
    · exact ⟨(0, 0), by rw [← o, add_zero], Or.inl rfl⟩
  have ls : ∃ b : Z2, l.1 = q + pt L b ∧ ((b = (0, 0)) ∨ (b = (1, 0)) ∨ (b = (0, 1))) := by
    simp only [linksOf, mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by rw [← o, add_zero], Or.inl rfl⟩
    · exact ⟨(1, 0), by rw [← h0], Or.inr (Or.inl rfl)⟩
    · exact ⟨(0, 1), by rw [← h1], Or.inr (Or.inr rfl)⟩
    · exact ⟨(0, 0), by rw [← o, add_zero], Or.inl rfl⟩
  obtain ⟨a, ea, ca⟩ := qs
  obtain ⟨b, eb, cb⟩ := ls
  rw [ea] at eb
  refine ⟨z + (a + b), by rw [eb, pt_add, pt_add, add_assoc, add_assoc], ?_, ?_⟩
  all_goals rcases ca with rfl | rfl | rfl <;> rcases cb with rfl | rfl | rfl <;> simp

theorem ball_pt (p : Sites L) (z : Z2) (μ : Fin 2) (r : ℕ) :
    ∀ l ∈ Ball (a := L) (b := L) (p + pt L z, μ) r,
      ∃ y : Z2, l.1 = p + pt L y ∧ |y.1 - z.1| ≤ r ∧ |y.2 - z.2| ≤ r := by
  induction r with
  | zero =>
    intro l hl
    have e : l = (p + pt L z, μ) := mem_singleton.1 hl
    exact ⟨z, by rw [e], by simp, by simp⟩
  | succ r ih =>
    intro l hl
    simp only [Ball, mem_biUnion] at hl
    obtain ⟨l1, hl1, q, hq, hlq⟩ := hl
    obtain ⟨y, e, y1, y2⟩ := ih l1 hl1
    have el : l1 = (p + pt L y, l1.2) := Prod.ext e rfl
    rw [el] at hq
    obtain ⟨y', e', a1, a2⟩ := step_pt p y l1.2 q l hq hlq
    refine ⟨y', e', ?_, ?_⟩
    · have t := abs_sub_le y'.1 y.1 z.1
      push_cast
      omega
    · have t := abs_sub_le y'.2 y.2 z.2
      push_cast
      omega

/-- the links of the plaquette `p` sit within one step of `p` -/
theorem self_links (p : Sites L) (e : Link L) (he : e ∈ linksOf (a := L) (b := L) p) :
    ∃ z : Z2, e = (p + pt L z, e.2) ∧ |z.1| ≤ 1 ∧ |z.2| ≤ 1 := by
  have h0 : (e0 : Sites L) = pt L (1, 0) := by simp [e0, pt]
  have h1 : (e1 : Sites L) = pt L (0, 1) := by simp [e1, pt]
  simp only [linksOf, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨(0, 0), by simp [pt, Prod.ext_iff], by simp, by simp⟩
  · exact ⟨(1, 0), by rw [← h0], by simp, by simp⟩
  · exact ⟨(0, 1), by rw [← h1], by simp, by simp⟩
  · exact ⟨(0, 0), by simp [pt, Prod.ext_iff], by simp, by simp⟩

/-- every link of the ball of radius `N` around a link of `p` lies within `N + 1` of `p` -/
theorem ball_win (p : Sites L) (e : Link L) (he : e ∈ linksOf (a := L) (b := L) p) (N : ℕ)
    (l : Link L) (hl : l ∈ Ball (a := L) (b := L) e N) :
    ∃ y : Z2, l.1 = p + pt L y ∧ |y.1| ≤ (N : ℤ) + 1 ∧ |y.2| ≤ (N : ℤ) + 1 := by
  obtain ⟨z, ez, z1, z2⟩ := self_links p e he
  rw [ez] at hl
  obtain ⟨y, ey, y1, y2⟩ := ball_pt p z e.2 N l hl
  have t1 := abs_sub_le y.1 z.1 0
  have t2 := abs_sub_le y.2 z.2 0
  simp only [sub_zero] at t1 t2
  exact ⟨y, ey, by omega, by omega⟩

/-- the plaquettes next to a link within `N + 1` of `p` are within `N + 2` -/
theorem plaq_win (p : Sites L) (y : Z2) (μ : Fin 2) (N : ℕ) (y1 : |y.1| ≤ (N : ℤ) + 1)
    (y2 : |y.2| ≤ (N : ℤ) + 1) (q : Sites L)
    (hq : q ∈ plaqOf (a := L) (b := L) (p + pt L y, μ)) :
    ∃ y' : Z2, q = p + pt L y' ∧ |y'.1| ≤ (N : ℤ) + 2 ∧ |y'.2| ≤ (N : ℤ) + 2 := by
  have hql : (q, (0 : Fin 2)) ∈ linksOf (a := L) (b := L) q := by simp [linksOf]
  obtain ⟨y', e', b1, b2⟩ := step_pt p y μ q (q, 0) hq hql
  have t1 := abs_sub_le y'.1 y.1 0
  have t2 := abs_sub_le y'.2 y.2 0
  simp only [sub_zero] at t1 t2
  exact ⟨y', e', by omega, by omega⟩

/-! ### locality -/

theorem eps_local (U U' : Link L → G) (S n : ℕ) (κ : ℝ) (θ θ' : EE L L Lg.𝔤)
    (F F' : FF L L Lg.𝔤) (p : Sites L) (K : ℕ) (hK : n + 3 ≤ K)
    (h : AllW p K (fun l => U l = U' l ∧ θ l = θ' l ∧ F l.1 = F' l.1)) :
    eps Lg U S n κ θ F p = eps Lg U' S n κ θ' F' p := by
  have plq : ∀ e ∈ linksOf (a := L) (b := L) p, ∀ l ∈ Ball (a := L) (b := L) e n,
      (θ l = θ' l ∧ U l = U' l ∧ ∀ q ∈ plaqOf (a := L) (b := L) l, F q = F' q) := by
    intro e he l hl
    obtain ⟨y, ey, y1, y2⟩ := ball_win p e he n l hl
    have el : l = (p + pt L y, l.2) := Prod.ext ey rfl
    have a := h y (by omega) (by omega) l.2
    rw [← el] at a
    refine ⟨a.2.1, a.1, fun q hq => ?_⟩
    have hq' : q ∈ plaqOf (a := L) (b := L) (p + pt L y, l.2) := by rw [← el]; exact hq
    obtain ⟨y', e', b1, b2⟩ := plaq_win p y l.2 n y1 y2 q hq'
    have c := (h y' (by omega) (by omega) 0).2.2
    have e'' : q = p + pt L y' := e'
    rw [e'']; exact c
  have self : ∀ l : Link L, l ∈ Ball (a := L) (b := L) l 0 := fun l => mem_singleton_self l
  have w : ∀ i ≤ S, ∀ e ∈ linksOf (a := L) (b := L) p,
      wU Lg U S n κ θ F i e = wU Lg U' S n κ θ' F' i e := by
    intro i hi e he
    exact w_local Lg U U' S κ θ θ' F F' e n (plq e he) n 0 (by omega) e (self e) i hi
  have pl : ∀ l ∈ linksOf (a := L) (b := L) p, U l = U' l ∧ θ l = θ' l := by
    intro l hl
    have a := plq l hl l (ball_mono l (Nat.zero_le _) (self l))
    exact ⟨a.2.1, a.1⟩
  have Fp : F p = F' p := by
    have a := (h (0, 0) (by simp) (by simp) 0).2.2
    have o : p + pt L (0, 0) = p := by simp [pt, Prod.ext_iff]
    simpa only [o] using a
  have qe : qd Lg U S n κ θ F p = qd Lg U' S n κ θ' F' p := by
    have v : ∀ i ∈ range S, ∀ μ : Fin 2,
        vT Lg U S n κ θ F i (p, μ) = vT Lg U' S n κ θ' F' i (p, μ) := by
      intro i hi μ
      have hi' := mem_range.1 hi
      have m : (p, μ) ∈ linksOf (a := L) (b := L) p := by fin_cases μ <;> simp [linksOf]
      unfold vT
      rw [(pl _ m).2, w (i + 1) (by omega) _ m, w i (by omega) _ m]
    have q : ∀ i ∈ range (S + 1), pT Lg U S n κ θ F i p = pT Lg U' S n κ θ' F' i p := by
      intro i hi
      have hi' := mem_range.1 hi
      unfold pT
      rw [Fp]
      refine congrArg _ (curl_congr Lg U U' _ _ p (fun l hl => (pl l hl).1) (fun l hl => ?_))
      simp only [PiLp.add_apply, PiLp.smul_apply]
      rw [(pl l hl).2, w i (by omega) l hl]
    unfold qd Sp
    congr 1
    · congr 1
      exact sum_congr rfl fun i hi => sum_congr rfl fun μ _ => by rw [v i hi μ]
    · congr 1
      exact sum_congr rfl fun i hi => by simp only [q i hi]
  have ke : kp Lg U S n κ θ F p = kp Lg U' S n κ θ' F' p := by
    unfold kp
    refine sum_congr rfl fun k hk => sum_congr rfl fun k' hk' => ?_
    have a := mem_Win.1 (mem_product.1 hk).2
    have b := mem_Win.1 (mem_product.1 hk').2
    push_cast at a b
    have f : ∀ (I : Fin 3) (u : Z2), |u.1| ≤ (n : ℤ) + 1 → |u.2| ≤ (n : ℤ) + 1 →
        fI Lg U θ F (p + pt L u) I = fI Lg U' θ' F' (p + pt L u) I := by
      intro I u u1 u2
      have c := fun μ => h u (by omega) (by omega) μ
      have c0 := (c 0).2.2
      simp only at c0
      unfold fI
      rw [(c 0).1, (c 0).2.1, (c 1).1, (c 1).2.1, c0]
    have T : T2 U (p + pt L k.2) (k'.2 - k.2) = T2 U' (p + pt L k.2) (k'.2 - k.2) :=
      T2_congr U U' p K (fun z z1 z2 μ => (h z z1 z2 μ).1) _ _
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have e : p + pt L k.2 + pt L (k'.2 - k.2) = p + pt L k'.2 := by
      rw [add_assoc, ← pt_add, add_sub_cancel]
    unfold br
    rw [e, f k.1 k.2 a.1 a.2, f k'.1 k'.2 b.1 b.2, T]
  unfold eps
  rw [qe, ke]

/-! ### the bound -/

theorem card_Win (R : ℕ) : (Win R).card = (2 * R + 1) ^ 2 := by
  unfold Win
  rw [card_product, Int.card_Icc, sq]
  have e : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [e]

/-- the price when the links are within `s` of `1` -/
theorem eps_bound_near (H : GrpOK Lg) (V : Link L → G) (S n : ℕ) (hS : 2 ≤ S) (κ : ℝ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (θ : EE L L Lg.𝔤) (F : FF L L Lg.𝔤) (p : Sites L)
    (K : ℕ) (hK : n + 3 ≤ K) (hL : 2 * n + 4 ≤ L) {M s : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s)
    (h : AllW p K (fun l => Lg.dist1 (V l) ≤ s ∧ ‖θ l‖ ≤ M ∧ ‖F l.1‖ ≤ M)) :
    |eps Lg V S n κ θ F p| ≤ 1064 * (2 * (n : ℝ) + 3) ^ 5 * s * M ^ 2 := by
  have hS0 : 0 < S := by omega
  have sM : 0 ≤ s * M := mul_nonneg hs hM
  have inb : ∀ e ∈ linksOf (a := L) (b := L) p, ∀ l ∈ Ball (a := L) (b := L) e (n + 1),
      Lg.dist1 (V l) ≤ s ∧ ‖θ l‖ ≤ M ∧ ∀ q ∈ plaqOf (a := L) (b := L) l, ‖F q‖ ≤ M := by
    intro e he l hl
    obtain ⟨y, ey, y1, y2⟩ := ball_win p e he (n + 1) l hl
    push_cast at y1 y2
    have el : l = (p + pt L y, l.2) := Prod.ext ey rfl
    have a := h y (by omega) (by omega) l.2
    rw [← el] at a
    refine ⟨a.1, a.2.1, fun q hq => ?_⟩
    have hq' : q ∈ plaqOf (a := L) (b := L) (p + pt L y, l.2) := by rw [← el]; exact hq
    obtain ⟨y', e', b1, b2⟩ := plaq_win p y l.2 (n + 1) (by push_cast; omega)
      (by push_cast; omega) q hq'
    push_cast at b1 b2
    have c := (h y' (by omega) (by omega) 0).2.2
    have e'' : q = p + pt L y' := e'
    rw [e'']; exact c
  have cmp := qd_cmp Lg H V S n hS0 κ hκ0 hκ1 θ F p (n + 1) le_rfl hM hs
    (fun e he l hl => ⟨(inb e he l hl).2.1, (inb e he l hl).2.2⟩)
    (fun e he l hl => (inb e he l hl).1)
  set φ : Fin 3 → Sites L → Lg.𝔤 :=
    ![fun x => F x, fun x => -θ (x, 0), fun x => -θ (x, 1)] with hφ
  have eθ : thF Lg φ = θ := by
    ext l
    obtain ⟨x, μ⟩ := l
    fin_cases μ <;> simp [thF, hφ]
  have eF : ffF Lg φ = F := by
    ext x
    rfl
  have flat := qd_one Lg S n κ hL φ p
  rw [eθ, eF] at flat
  have win : ∀ u ∈ Win (n + 1), |u.1| ≤ ((n + 1 : ℕ) : ℤ) ∧ |u.2| ≤ ((n + 1 : ℕ) : ℤ) :=
    fun u hu => mem_Win.1 hu
  have data : ∀ (I : Fin 3), ∀ u ∈ Win (n + 1),
      ‖φ I (p + pt L u)‖ ≤ M ∧ ‖fI Lg V θ F (p + pt L u) I‖ ≤ M
        ∧ ‖fI Lg V θ F (p + pt L u) I - φ I (p + pt L u)‖ ≤ 2 * s * M := by
    intro I u hu
    have w := win u hu
    push_cast at w
    have c := fun μ => h u (by omega) (by omega) μ
    have E : ∀ μ : Fin 2, ‖-θ (p + pt L u, μ)‖ ≤ M
        ∧ ‖-Lg.Ad (V (p + pt L u, μ)) (θ (p + pt L u, μ))‖ ≤ M
        ∧ ‖-Lg.Ad (V (p + pt L u, μ)) (θ (p + pt L u, μ)) - -θ (p + pt L u, μ)‖ ≤ 2 * s * M := by
      intro μ
      refine ⟨by rw [norm_neg]; exact (c μ).2.1,
        by rw [norm_neg, LinearIsometryEquiv.norm_map]; exact (c μ).2.1, ?_⟩
      rw [neg_sub_neg, norm_sub_rev]
      refine (H.ad _ _).trans ?_
      exact mul_le_mul (by linarith [(c μ).1]) (c μ).2.1 (norm_nonneg _) (by linarith)
    have c0 := (c 0).2.2
    simp only at c0
    fin_cases I
    · refine ⟨c0, c0, ?_⟩
      show ‖F (p + pt L u) - F (p + pt L u)‖ ≤ 2 * s * M
      rw [sub_self, norm_zero]; linarith
    · exact E 0
    · exact E 1
  have term : ∀ (I J : Fin 3), ∀ u ∈ Win (n + 1), ∀ v ∈ Win (n + 1),
      |br Lg V θ F I J (p + pt L u) (v - u) - ⟪φ I (p + pt L u), φ J (p + pt L v)⟫|
        ≤ (8 * (n : ℝ) + 12) * s * M ^ 2 := by
    intro I J u hu v hv
    have e : p + pt L u + pt L (v - u) = p + pt L v := by rw [add_assoc, ← pt_add, add_sub_cancel]
    unfold br
    rw [e]
    set T := T2 V (p + pt L u) (v - u) with hT
    have dT : Lg.dist1 T ≤ 4 * ((n + 1 : ℕ) : ℝ) * s :=
      T2_le Lg H V p (n + 1) hs (fun z z1 z2 μ => (h z (by push_cast at z1; omega)
        (by push_cast at z2; omega) μ).1) u v (win u hu) (win v hv)
    obtain ⟨a1, a2, a3⟩ := data I u hu
    obtain ⟨b1, b2, b3⟩ := data J v hv
    set f := fI Lg V θ F (p + pt L u) I
    set g := fI Lg V θ F (p + pt L v) J
    set x := φ I (p + pt L u)
    set y := φ J (p + pt L v)
    have split : ⟪f, Lg.Ad T g⟫ - ⟪x, y⟫
        = ⟪f, Lg.Ad T g - g⟫ + ⟪f - x, g⟫ + ⟪x, g - y⟫ := by
      simp only [inner_sub_left, inner_sub_right]; ring
    rw [split]
    have m1 : |⟪f, Lg.Ad T g - g⟫| ≤ M * (2 * (4 * ((n + 1 : ℕ) : ℝ) * s) * M) := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul a2 ?_ (norm_nonneg _) hM)
      refine (H.ad _ _).trans (mul_le_mul (by linarith) b2 (norm_nonneg _) (by positivity))
    have m2 : |⟪f - x, g⟫| ≤ (2 * s * M) * M :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul a3 b2 (norm_nonneg _) (by linarith))
    have m3 : |⟪x, g - y⟫| ≤ M * (2 * s * M) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul a1 b3 (norm_nonneg _) hM)
    refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add m1 m2) m3).trans (le_of_eq ?_))
    push_cast
    ring
  have tr : |kp Lg V S n κ θ F p - qd Lg (fun _ => 1) S n κ θ F p|
      ≤ 864 * (2 * (n : ℝ) + 3) ^ 5 * s * M ^ 2 := by
    rw [flat]
    unfold kp
    rw [← sum_sub_distrib]
    set I3 := (univ : Finset (Fin 3)) ×ˢ Win (n + 1) with hI3
    have cI : (I3.card : ℝ) = 3 * (2 * (n : ℝ) + 3) ^ 2 := by
      rw [hI3, card_product, card_Win, card_univ, Fintype.card_fin]
      push_cast; ring
    have one : ∀ k ∈ I3,
        |(∑ k' ∈ I3, qz S n κ 0 (δd k.1 k.2) (δd k'.1 k'.2)
              * br Lg V θ F k.1 k'.1 (p + pt L k.2) (k'.2 - k.2))
          - ∑ k' ∈ I3, qz S n κ 0 (δd k.1 k.2) (δd k'.1 k'.2)
              * ⟪φ k.1 (p + pt L k.2), φ k'.1 (p + pt L k'.2)⟫|
        ≤ (I3.card : ℝ) * (24 * ((8 * (n : ℝ) + 12) * s * M ^ 2)) := by
      intro k hk
      rw [← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k' hk' => ?_)
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (qz_basic_abs S n hS κ hκ0 hκ1 0 _ _ _ _)
        (term _ _ _ (mem_product.1 hk).2 _ (mem_product.1 hk').2) (abs_nonneg _) (by norm_num)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum one).trans ?_)
    rw [sum_const, nsmul_eq_mul, cI]
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have nn : 0 ≤ s * M ^ 2 := mul_nonneg hs (sq_nonneg _)
    have a : 8 * (n : ℝ) + 12 ≤ 4 * (2 * (n : ℝ) + 3) := by linarith
    calc 3 * (2 * (n : ℝ) + 3) ^ 2
          * (3 * (2 * (n : ℝ) + 3) ^ 2 * (24 * ((8 * (n : ℝ) + 12) * s * M ^ 2)))
        = 216 * (2 * (n : ℝ) + 3) ^ 4 * (8 * (n : ℝ) + 12) * (s * M ^ 2) := by ring
      _ ≤ 216 * (2 * (n : ℝ) + 3) ^ 4 * (4 * (2 * (n : ℝ) + 3)) * (s * M ^ 2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by positivity)) nn
      _ = 864 * (2 * (n : ℝ) + 3) ^ 5 * s * M ^ 2 := by ring
  have dec : eps Lg V S n κ θ F p
      = (qd Lg V S n κ θ F p - qd Lg (fun _ => 1) S n κ θ F p)
        - (kp Lg V S n κ θ F p - qd Lg (fun _ => 1) S n κ θ F p) := by
    unfold eps; ring
  rw [dec]
  refine (abs_sub _ _).trans ((add_le_add cmp tr).trans ?_)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have nn : 0 ≤ s * M ^ 2 := mul_nonneg hs (sq_nonneg _)
  have one : (1 : ℝ) ≤ (2 * (n : ℝ) + 3) ^ 5 := one_le_pow₀ (by linarith)
  have : s * M ^ 2 ≤ (2 * (n : ℝ) + 3) ^ 5 * (s * M ^ 2) := le_mul_of_one_le_left nn one
  nlinarith

/-- **the price**: holonomies and data within `M` on the window of radius `K` give
`|ε_p| ≤ 1064 (2n+3)^5 (2K+1) M³` -/
theorem eps_bound (H : GrpOK Lg) (U : Link L → G) (S n : ℕ) (hS : 2 ≤ S) (κ : ℝ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 16) (θ : EE L L Lg.𝔤) (F : FF L L Lg.𝔤) (p : Sites L)
    (K : ℕ) (hK : n + 3 ≤ K) (hL : 2 * K + 1 < L) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z : Z2, |z.1| ≤ K → |z.2| ≤ K → Lg.dist1 (holS U (p + pt L z)) ≤ M
      ∧ (∀ μ : Fin 2, ‖θ (p + pt L z, μ)‖ ≤ M) ∧ ‖F (p + pt L z)‖ ≤ M) :
    |eps Lg U S n κ θ F p| ≤ 1064 * (2 * (n : ℝ) + 3) ^ 5 * (2 * (K : ℝ) + 1) * M ^ 3 := by
  have inbox : ∀ z : Z2, |z.1| ≤ K → |z.2| ≤ K → p + pt L z ∈ boxP p K := by
    intro z z1 z2
    rw [abs_le] at z1 z2
    have c : ∀ t : ℤ, -(K : ℤ) ≤ t → (((t + K).toNat : ℕ) : ZMod L) - (K : ZMod L) = (t : ZMod L) := by
      intro t t0
      have e : (((t + K).toNat : ℕ) : ℤ) = t + K := Int.toNat_of_nonneg (by omega)
      have e' := congrArg (fun a : ℤ => (a : ZMod L)) e
      simp only [Int.cast_natCast, Int.cast_add] at e'
      rw [e', add_sub_cancel_right]
    refine (mem_boxP _ _ _).2 ⟨(z.1 + K).toNat, (z.2 + K).toNat, by omega, by omega, ?_⟩
    refine Prod.ext ?_ ?_
    · show p.1 + (z.1 : ZMod L) = p.1 + (((z.1 + K).toNat : ℕ) : ZMod L) - (K : ZMod L)
      rw [add_sub_assoc, c _ z1.1]
    · show p.2 + (z.2 : ZMod L) = p.2 + (((z.2 + K).toNat : ℕ) : ZMod L) - (K : ZMod L)
      rw [add_sub_assoc, c _ z2.1]
  have offs : ∀ q ∈ boxP p K, ∃ z : Z2, |z.1| ≤ K ∧ |z.2| ≤ K ∧ q = p + pt L z := by
    intro q hq
    obtain ⟨m, m', hm, hm', e⟩ := (mem_boxP _ _ _).1 hq
    refine ⟨((m : ℤ) - K, (m' : ℤ) - K), by rw [abs_le]; dsimp only; omega,
      by rw [abs_le]; dsimp only; omega, ?_⟩
    rw [e]
    refine Prod.ext ?_ ?_
    · show p.1 + (m : ZMod L) - (K : ZMod L) = p.1 + (((m : ℤ) - K : ℤ) : ZMod L)
      push_cast; ring
    · show p.2 + (m' : ZMod L) - (K : ZMod L) = p.2 + (((m' : ℤ) - K : ℤ) : ZMod L)
      push_cast; ring
  have hol : ∀ q ∈ boxP p K, Lg.dist1 (holS U q) ≤ M := by
    intro q hq
    obtain ⟨z, z1, z2, e⟩ := offs q hq
    rw [e]; exact (h z z1 z2).1
  have ax := box_axial (Lg := Lg) U p K H hL hM hol
  set g := axg U p K with hg
  rw [← eps_gauge Lg g U S n κ θ F p]
  have s0 : 0 ≤ (2 * (K : ℝ) + 1) * M := by positivity
  have res := eps_bound_near Lg H (gactS g U) S n hS κ hκ0 hκ1 (gaugeY Lg g θ) (gaugeF Lg g F) p
    K hK (by omega) hM s0 (fun z z1 z2 μ => ?_)
  · exact res.trans (le_of_eq (by ring))
  refine ⟨?_, ?_, ?_⟩
  · have m : (p + pt L z, μ) ∈ linksOf (a := L) (b := L) (p + pt L z) := by
      fin_cases μ <;> simp [linksOf]
    exact ax _ (inbox z z1 z2) _ m
  · show ‖Lg.Ad _ (θ (p + pt L z, μ))‖ ≤ M
    rw [LinearIsometryEquiv.norm_map]; exact (h z z1 z2).2.1 μ
  · show ‖Lg.Ad _ (F (p + pt L z))‖ ≤ M
    rw [LinearIsometryEquiv.norm_map]; exact (h z z1 z2).2.2

end UVLean.Eb
