/- Job Eb8c, part 5: the statements for `U(1)` and `SU(2)`, and the two translations used by the
   assembly: the kernel `mK` and the paths `Tst` of the three-dimensional lattice.  No `sorry`. -/
import LongTable.Eb8c4
import LongTable.Chain1

open Finset UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3 UVLean.Chain UVLean.Rp
open scoped RealInnerProductSpace

namespace UVLean.Eb
set_option linter.unusedSectionVars false

/-- `Bz` vanishes beyond the range `2n+2` -/
theorem Bz_range (S n : ℕ) (κ : ℝ) (I J : Fin 3) (d : Z2) (hd : d ∉ Win (2 * n + 2)) :
    Bz S n κ (δd I 0) (δd J d) = 0 := by
  rw [← sum_coeff]
  refine sum_eq_zero fun u hu => if_neg fun h => hd ?_
  rw [mem_Win, abs_le, abs_le] at hu h ⊢
  simp only [Prod.fst_add, Prod.snd_add] at h
  omega

/-- a displacement of the plane read in `ℤ³` -/
def d3 (d : Z2) : Fin 3 → ℤ := ![d.1, d.2, 0]

/-- **the sum over `ℤ³` against `mK`** is twice the sum in `KF` -/
theorem finsum_mK (S n : ℕ) (κ : ℝ) (I J : Fin 3) (g : (Fin 3 → ℤ) → ℝ) :
    ∑ᶠ d, mK S n κ I J d * g d
      = 2 * ∑ d ∈ Win (2 * n + 2), Bz S n κ (δd I 0) (δd J d) * g (d3 d) := by
  have inj : Set.InjOn d3 (Win (2 * n + 2) : Set Z2) := by
    intro a _ b _ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    exact Prod.ext h0 h1
  have eta : ∀ d : Fin 3 → ℤ, d 2 = 0 → d3 (d 0, d 1) = d := by
    intro d h
    funext i
    fin_cases i <;> simp [d3, h]
  rw [finsum_eq_sum_of_support_subset (s := (Win (2 * n + 2)).image d3), sum_image inj, mul_sum]
  · refine sum_congr rfl fun d _ => ?_
    have e : mK S n κ I J (d3 d) = 2 * Bz S n κ (δd I 0) (δd J d) := by
      unfold mK
      rw [if_pos (by simp [d3])]
      rfl
    rw [e, mul_assoc]
  · intro d hd
    have m : mK S n κ I J d ≠ 0 := left_ne_zero_of_mul hd
    unfold mK at m
    split_ifs at m with h2
    · have w : (d 0, d 1) ∈ Win (2 * n + 2) := by
        by_contra c
        exact m (by rw [Bz_range S n κ I J _ c, mul_zero])
      rw [coe_image]
      exact ⟨_, w, eta d h2⟩
    · exact absurd rfl m

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {L : ℕ} [NeZero L]

/-- `KF` written with the kernel `mK` of the class datum -/
theorem KF_mK (U : Link L → G) (S n : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤) (F : FF L L Lg.𝔤) :
    KF Lg U S n κ θ F
      = (1 / 2) * ∑ x : Sites L, ∑ I : Fin 3, ∑ J : Fin 3,
          ∑ᶠ d, mK S n κ I J d * br Lg U θ F I J x (d 0, d 1) := by
  unfold KF
  simp only [finsum_mK, ← mul_sum]
  rw [← mul_assoc]
  norm_num [d3]

/-! ### the paths of the three-dimensional lattice -/

variable {Nt : ℕ} [NeZero Nt]

theorem shift3 (x : Sites L) (t : ZMod Nt) (μ : Fin 2) (k : ℤ) :
    mk3 L Nt x.1 x.2 t + k • ee (n3 L Nt) μ.castSucc
      = mk3 L Nt (x + k • eμ μ).1 (x + k • eμ μ).2 t := by
  have add : ∀ (a b : Site (n3 L Nt)) (i : Fin 3), (a + b) i = a i + b i := fun _ _ _ => rfl
  have smul : ∀ (a : Site (n3 L Nt)) (i : Fin 3), (k • a) i = k • a i := fun _ _ => rfl
  have same : ∀ i : Fin 3, ee (n3 L Nt) i i = 1 := fun i => Pi.single_eq_same i _
  have other : ∀ i j : Fin 3, j ≠ i → ee (n3 L Nt) i j = 0 := fun i j h => Pi.single_eq_of_ne h _
  have m0 : ∀ (a : ZMod L) (b : ZMod L) (c : ZMod Nt), mk3 L Nt a b c 0 = a := fun _ _ _ => rfl
  have m1 : ∀ (a : ZMod L) (b : ZMod L) (c : ZMod Nt), mk3 L Nt a b c 1 = b := fun _ _ _ => rfl
  have m2 : ∀ (a : ZMod L) (b : ZMod L) (c : ZMod Nt), mk3 L Nt a b c 2 = c := fun _ _ _ => rfl
  funext i
  fin_cases μ
  all_goals
    have h0 : (Fin.castSucc (0 : Fin 2)) = (0 : Fin 3) := rfl
    have h1 : (Fin.castSucc (1 : Fin 2)) = (1 : Fin 3) := rfl
    fin_cases i
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1]
      rw [add, smul]
      first
        | rw [same]
        | rw [other _ _ (by decide)]
      simp only [m0, m1, m2, eμ, e0, e1, Fin.isValue, ite_true, ite_false, Fin.reduceEq,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero,
        zsmul_eq_mul]
      try simp
      try exact add_zero _
      try rfl

theorem seg_spat (V : Conf (n3 L Nt) G) (t : ZMod Nt) (x : Sites L) (μ : Fin 2) (k : ℤ) :
    seg V (mk3 L Nt x.1 x.2 t) μ.castSucc k = seg2 (spat V t) x μ k := by
  unfold seg seg2 spat
  split_ifs
  · refine congrArg _ (List.map_congr_left fun j _ => ?_)
    have h := shift3 x t μ (j : ℤ)
    simp only [natCast_zsmul] at h
    rw [h]
  · refine congrArg _ (List.map_congr_left fun j _ => ?_)
    have h := shift3 x t μ (-((j : ℤ) + 1))
    have c : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [c] at h
    simp only [neg_smul, natCast_zsmul, ← sub_eq_add_neg] at h
    rw [h]

theorem seg_zero {m : Tor} (U : Conf m G) (w : Site m) (μ : Fin 3) : seg U w μ 0 = 1 := by
  simp [seg]

theorem rawPath_spat (V : Conf (n3 L Nt) G) (t : ZMod Nt) (x : Sites L) (d : Z2) :
    rawPath V (mk3 L Nt x.1 x.2 t) (d3 d) = raw2 (spat V t) x d := by
  unfold rawPath raw2
  have a : (d3 d) 0 = d.1 := rfl
  have b : (d3 d) 1 = d.2 := rfl
  have c : (d3 d) 2 = 0 := rfl
  rw [a, b, c, seg_zero, mul_one]
  have z : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have o : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  rw [z, o, seg_spat, shift3, seg_spat, smul_eμ0]

theorem lex3 (d : Z2) : lexPos (d3 d) ↔ lex2 d := by
  unfold lexPos lex2 d3
  constructor
  · rintro ⟨i, h, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr ⟨h 0 (by decide), hi⟩
    · exact absurd hi (lt_irrefl 0)
  · rintro (h | ⟨h0, h1⟩)
    · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩
    · refine ⟨1, fun j hj => ?_, h1⟩
      fin_cases j
      · exact h0
      · exact absurd hj (lt_irrefl _)
      · exact absurd hj (by decide)

/-- **the path of the lattice at a spatial displacement is `T2`** -/
theorem Tst_spat (V : Conf (n3 L Nt) G) (t : ZMod Nt) (x : Sites L) (d : Z2) :
    Tst V (mk3 L Nt x.1 x.2 t) (d3 d) = T2 (spat V t) x d := by
  have e : mk3 L Nt x.1 x.2 t + dsp (n3 L Nt) (d3 d)
      = mk3 L Nt (x + pt L d).1 (x + pt L d).2 t := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · show t + ((0 : ℤ) : ZMod Nt) = t
      rw [Int.cast_zero, add_zero]
  have neg : -(d3 d) = d3 (-d) := by
    funext i; fin_cases i <;> simp [d3]
  unfold Tst T2
  by_cases h : lex2 d
  · rw [if_pos ((lex3 d).2 h), if_pos h, rawPath_spat]
  · rw [if_neg (fun c => h ((lex3 d).1 c)), if_neg h, e, neg, rawPath_spat]

end

/-! ### the statements for the two groups, and that their hypotheses can hold -/

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- **8c**: the split of `𝒬`, gauge invariance, locality and size of the price -/
def S8c (Lg : LieData G) : Prop :=
  ∀ (L : ℕ) [NeZero L] (U : Link L → G) (S n : ℕ) (κ : ℝ) (θ : EE L L Lg.𝔤) (F : FF L L Lg.𝔤),
    Qfun (curlU Lg U) S κ θ F (wU Lg U S n κ θ F)
        = KF Lg U S n κ θ F + ∑ p, eps Lg U S n κ θ F p
    ∧ (∀ (h : Sites L → G) (p : Sites L),
        eps Lg (gactS h U) S n κ (gaugeY Lg h θ) (gaugeF Lg h F) p = eps Lg U S n κ θ F p)
    ∧ (∀ (p : Sites L) (K : ℕ), n + 3 ≤ K →
        ∀ (U' : Link L → G) (θ' : EE L L Lg.𝔤) (F' : FF L L Lg.𝔤),
          AllW p K (fun l => U l = U' l ∧ θ l = θ' l ∧ F l.1 = F' l.1) →
          eps Lg U S n κ θ F p = eps Lg U' S n κ θ' F' p)
    ∧ (2 ≤ S → 0 ≤ κ → κ ≤ 1 / 16 → ∀ (p : Sites L) (K : ℕ), n + 3 ≤ K → 2 * K + 1 < L →
        ∀ M : ℝ, 0 ≤ M →
          (∀ z : Z2, |z.1| ≤ K → |z.2| ≤ K → Lg.dist1 (holS U (p + pt L z)) ≤ M
            ∧ (∀ μ : Fin 2, ‖θ (p + pt L z, μ)‖ ≤ M) ∧ ‖F (p + pt L z)‖ ≤ M) →
          |eps Lg U S n κ θ F p| ≤ 1064 * (2 * (n : ℝ) + 3) ^ 5 * (2 * (K : ℝ) + 1) * M ^ 3)

theorem s8c (Lg : LieData G) (H : GrpOK Lg) : S8c Lg := by
  intro L _ U S n κ θ F
  refine ⟨Q_split Lg U S n κ θ F, fun h p => eps_gauge Lg h U S n κ θ F p,
    fun p K hK U' θ' F' h => eps_local Lg U U' S n κ θ θ' F F' p K hK h, ?_⟩
  intro hS hκ0 hκ1 p K hK hL M hM h
  exact eps_bound Lg H U S n hS κ hκ0 hκ1 θ F p K hK hL hM h

theorem eb8c_U1 : S8c lieU1 := s8c lieU1 grp_U1
theorem eb8c_SU2 : S8c lieSU2 := s8c lieSU2 grp_SU2

/-- the hypotheses of the bound can all hold (flat fields, `M = 0`, `S = 2`, `κ = 1/16`, `n = 0`,
`K = 3`, `L = 8`) -/
theorem eb8c_sat (Lg : LieData G) :
    (2 : ℕ) ≤ 2 ∧ (0 : ℝ) ≤ 1 / 16 ∧ (1 : ℝ) / 16 ≤ 1 / 16 ∧ 0 + 3 ≤ 3 ∧ 2 * 3 + 1 < 8
      ∧ ∀ z : Z2, |z.1| ≤ 3 → |z.2| ≤ 3 →
          Lg.dist1 (holS (fun _ : Link 8 => (1 : G)) (0 + pt 8 z)) ≤ 0
          ∧ (∀ μ : Fin 2, ‖(0 : EE 8 8 Lg.𝔤) (0 + pt 8 z, μ)‖ ≤ 0)
          ∧ ‖(0 : FF 8 8 Lg.𝔤) (0 + pt 8 z)‖ ≤ 0 := by
  refine ⟨le_rfl, by norm_num, le_rfl, le_rfl, by norm_num, fun z _ _ => ⟨?_, fun μ => ?_, ?_⟩⟩
  · have e : holS (fun _ : Link 8 => (1 : G)) (0 + pt 8 z) = 1 := by simp [holS]
    rw [e, Lg.dist1_one]
  · simp
  · simp

end
end UVLean.Eb
