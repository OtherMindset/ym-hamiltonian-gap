/- Reply 14, theorem 8a, step 4: on good fields, the actions of two close data differ by a constant
   times the number of cells, up to `((9/2)(2R+1)³p² + 1) ζ · cells`. -/
import LongTable.Abs8a

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section M
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

/-- the box `{d : supNorm d ≤ R}` -/
def box (R : ℕ) : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R

theorem supNorm_le_of_mem_box {R : ℕ} {d : Fin 3 → ℤ} (h : d ∈ box R) : Lat3.supNorm d ≤ R := by
  unfold Lat3.supNorm
  refine Finset.sup_le fun i _ => ?_
  have := Finset.mem_Icc.1 ((Fintype.mem_piFinset.1 h) i)
  omega

theorem mem_box_of_supNorm_le {R : ℕ} {d : Fin 3 → ℤ} (h : Lat3.supNorm d ≤ R) : d ∈ box R := by
  unfold box
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have : (d i).natAbs ≤ R := le_trans (Finset.le_sup (f := fun i => (d i).natAbs) (Finset.mem_univ i)) h
  omega

theorem card_box (R : ℕ) : (box R).card = (2 * R + 1) ^ 3 := by
  unfold box
  rw [Fintype.card_piFinset]
  simp [Finset.prod_const]
  omega

variable {n : Lat3.Tor} [∀ i, NeZero (n i)]

theorem card_site : (Fintype.card (Lat3.Site n) : ℝ) = cells n := by
  have : Fintype.card (Lat3.Site n) = cells n := by
    simp [cells, Lat3.Site, Fintype.card_pi, ZMod.card, Fin.prod_univ_three]
  exact_mod_cast this

theorem phi_diff {R : ℕ} (g p ζ : ℝ) (hg : g ≠ 0) (hζ : 0 ≤ ζ) (hpg : 0 ≤ p * g)
    (mx my : Fin 3 → Fin 3 → (Fin 3 → ℤ) → ℝ) (ωx ωy : (Lat3.CubeLink R → G) → ℝ)
    (hmx : ∀ I J d, R < Lat3.supNorm d → mx I J d = 0) (hmy : ∀ I J d, R < Lat3.supNorm d → my I J d = 0)
    (hm : ∀ I J d, |mx I J d - my I J d| ≤ ζ)
    (hω : ∀ c : Lat3.CubeLink R → G, |(ωx c - ωx fun _ => 1) - (ωy c - ωy fun _ => 1)| ≤ ζ)
    (U : Lat3.Conf n G) (hU : U ∈ Lat3.Dgood Lg n p g) :
    |Lat3.Phi Lg g mx ωx U - Lat3.Phi Lg g my ωy U - (ωx (fun _ => 1) - ωy fun _ => 1) * cells n| ≤
      ((9 / 2) * (2 * R + 1) ^ 3 * p ^ 2 + 1) * ζ * cells n := by
  set ip : Lat3.Site n → Fin 3 → Fin 3 → (Fin 3 → ℤ) → ℝ := fun z I J d =>
    inner ℝ (Lat3.Fch Lg U z I) (Lg.Ad (Lat3.Tst U z d) (Lat3.Fch Lg U (z + Lat3.dsp n d) J)) with hip
  have hB : ∀ z I J d, |ip z I J d| ≤ (p * g) ^ 2 := by
    intro z I J d
    have h1 : ‖Lat3.Fch Lg U z I‖ ≤ p * g := (hU z I).2
    have h2 : ‖Lat3.Fch Lg U (z + Lat3.dsp n d) J‖ ≤ p * g := (hU _ J).2
    calc |ip z I J d| ≤ ‖Lat3.Fch Lg U z I‖ * ‖Lg.Ad (Lat3.Tst U z d) (Lat3.Fch Lg U (z + Lat3.dsp n d) J)‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖Lat3.Fch Lg U z I‖ * ‖Lat3.Fch Lg U (z + Lat3.dsp n d) J‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ (p * g) * (p * g) := mul_le_mul h1 h2 (norm_nonneg _) hpg
      _ = (p * g) ^ 2 := by ring
  have hfs : ∀ (m : Fin 3 → Fin 3 → (Fin 3 → ℤ) → ℝ), (∀ I J d, R < Lat3.supNorm d → m I J d = 0) →
      ∀ z I J, ∑ᶠ d, m I J d * ip z I J d = ∑ d ∈ box R, m I J d * ip z I J d := by
    intro m hm z I J
    refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
    rw [Function.mem_support] at hd
    have : m I J d ≠ 0 := left_ne_zero_of_mul hd
    refine Finset.mem_coe.2 (mem_box_of_supNorm_le ?_)
    by_contra hc
    exact this (hm I J d (not_le.1 hc))
  have hK : ∀ z I J, |(∑ᶠ d, mx I J d * ip z I J d) - ∑ᶠ d, my I J d * ip z I J d| ≤
      (2 * R + 1) ^ 3 * (ζ * (p * g) ^ 2) := by
    intro z I J
    rw [hfs mx hmx, hfs my hmy, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ box R, (mx I J d * ip z I J d - my I J d * ip z I J d)|
        ≤ ∑ d ∈ box R, |mx I J d * ip z I J d - my I J d * ip z I J d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ box R, ζ * (p * g) ^ 2 := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← sub_mul, abs_mul]
          exact mul_le_mul (hm I J d) (hB z I J d) (abs_nonneg _) hζ
      _ = (2 * R + 1) ^ 3 * (ζ * (p * g) ^ 2) := by
          rw [Finset.sum_const, card_box]; simp
  have hcell := card_site (n := n)
  -- the kernel part
  have hS : |(∑ z : Lat3.Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d, mx I J d * ip z I J d) -
      ∑ z : Lat3.Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d, my I J d * ip z I J d| ≤
      cells n * (9 * ((2 * R + 1) ^ 3 * (ζ * (p * g) ^ 2))) := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ z : Lat3.Site n, |∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d, mx I J d * ip z I J d -
          ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d, my I J d * ip z I J d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z : Lat3.Site n, 9 * ((2 * R + 1) ^ 3 * (ζ * (p * g) ^ 2)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [← Finset.sum_sub_distrib]
          calc _ ≤ ∑ I : Fin 3, |∑ J : Fin 3, ∑ᶠ d, mx I J d * ip z I J d -
                ∑ J : Fin 3, ∑ᶠ d, my I J d * ip z I J d| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ I : Fin 3, 3 * ((2 * R + 1) ^ 3 * (ζ * (p * g) ^ 2)) := by
                refine Finset.sum_le_sum fun I _ => ?_
                rw [← Finset.sum_sub_distrib]
                calc _ ≤ ∑ J : Fin 3, |(∑ᶠ d, mx I J d * ip z I J d) - ∑ᶠ d, my I J d * ip z I J d| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ J : Fin 3, (2 * R + 1) ^ 3 * (ζ * (p * g) ^ 2) :=
                      Finset.sum_le_sum fun J _ => hK z I J
                  _ = 3 * ((2 * R + 1) ^ 3 * (ζ * (p * g) ^ 2)) := by simp
            _ = 9 * ((2 * R + 1) ^ 3 * (ζ * (p * g) ^ 2)) := by simp; ring
      _ = cells n * (9 * ((2 * R + 1) ^ 3 * (ζ * (p * g) ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← hcell]; simp
  -- the local part
  have hW : |(∑ x : Lat3.Site n, Lat3.omegaAt ωx U x) - ∑ x : Lat3.Site n, Lat3.omegaAt ωy U x -
      (ωx (fun _ => 1) - ωy fun _ => 1) * cells n| ≤ ζ * cells n := by
    have : (∑ x : Lat3.Site n, Lat3.omegaAt ωx U x) - ∑ x : Lat3.Site n, Lat3.omegaAt ωy U x -
        (ωx (fun _ => 1) - ωy fun _ => 1) * cells n =
        ∑ x : Lat3.Site n, ((ωx (fun l : Lat3.CubeLink R => U (x + (fun i => (((l.1.1 i : ℕ) : ZMod (n i)))), l.1.2)) -
          ωx fun _ => 1) - (ωy (fun l : Lat3.CubeLink R => U (x + (fun i => (((l.1.1 i : ℕ) : ZMod (n i)))), l.1.2)) -
          ωy fun _ => 1)) := by
      rw [← hcell, ← Finset.sum_sub_distrib]
      simp only [Lat3.omegaAt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [this]
    calc _ ≤ ∑ x : Lat3.Site n, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Lat3.Site n, ζ := Finset.sum_le_sum fun x _ => hω _
      _ = ζ * cells n := by rw [Finset.sum_const, nsmul_eq_mul, ← hcell]; simp [mul_comm]
  have hg2 : 0 < g ^ 2 := by positivity
  unfold Lat3.Phi
  have e1 : (1 / (2 * g ^ 2)) * (∑ z : Lat3.Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d, mx I J d * ip z I J d) +
      ∑ x : Lat3.Site n, Lat3.omegaAt ωx U x -
      ((1 / (2 * g ^ 2)) * (∑ z : Lat3.Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d, my I J d * ip z I J d) +
        ∑ x : Lat3.Site n, Lat3.omegaAt ωy U x) -
      (ωx (fun _ => 1) - ωy fun _ => 1) * cells n =
      (1 / (2 * g ^ 2)) * ((∑ z : Lat3.Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d, mx I J d * ip z I J d) -
        ∑ z : Lat3.Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d, my I J d * ip z I J d) +
      ((∑ x : Lat3.Site n, Lat3.omegaAt ωx U x) - ∑ x : Lat3.Site n, Lat3.omegaAt ωy U x -
        (ωx (fun _ => 1) - ωy fun _ => 1) * cells n) := by ring
  show |_ - _ - _| ≤ _
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  have h1 : |(1 / (2 * g ^ 2)) * ((∑ z : Lat3.Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d, mx I J d * ip z I J d) -
        ∑ z : Lat3.Site n, ∑ I : Fin 3, ∑ J : Fin 3, ∑ᶠ d, my I J d * ip z I J d)| ≤
      (9 / 2) * (2 * R + 1) ^ 3 * p ^ 2 * ζ * cells n := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * g ^ 2))]
    calc 1 / (2 * g ^ 2) * _ ≤ 1 / (2 * g ^ 2) * (cells n * (9 * ((2 * R + 1) ^ 3 * (ζ * (p * g) ^ 2)))) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = (9 / 2) * (2 * R + 1) ^ 3 * p ^ 2 * ζ * cells n := by field_simp
  nlinarith [h1, hW]

theorem phi_diff' {R R' : ℕ} (h : R = R') (g gy p ζ : ℝ) (hgy : gy = g) (hg : g ≠ 0) (hζ : 0 ≤ ζ) (hpg : 0 ≤ p * g)
    (mx my : Fin 3 → Fin 3 → (Fin 3 → ℤ) → ℝ) (ωx : (Lat3.CubeLink R → G) → ℝ)
    (ωy : (Lat3.CubeLink R' → G) → ℝ)
    (hmx : ∀ I J d, R < Lat3.supNorm d → mx I J d = 0) (hmy : ∀ I J d, R < Lat3.supNorm d → my I J d = 0)
    (hm : ∀ I J d, |mx I J d - my I J d| ≤ ζ)
    (hω : ∀ c : Lat3.CubeLink R' → G, |(ωx (h ▸ c) - ωx fun _ => 1) - (ωy c - ωy fun _ => 1)| ≤ ζ)
    (U : Lat3.Conf n G) (hU : U ∈ Lat3.Dgood Lg n p g) :
    |Lat3.Phi Lg g mx ωx U - Lat3.Phi Lg gy my ωy U - (ωx (fun _ => 1) - ωy fun _ => 1) * cells n| ≤
      ((9 / 2) * (2 * R + 1) ^ 3 * p ^ 2 + 1) * ζ * cells n := by
  subst h
  rw [hgy]
  exact phi_diff Lg g p ζ hg hζ hpg mx my ωx ωy hmx hmy hm hω U hU

/-- Datum version: on `𝒟(p, g)` the actions of two close data of the same level differ by
`(ω^x(1) - ω^y(1))·cells`, up to `((9/2)(2R+1)³p² + 1) ζ · cells`. -/
theorem act_diff (x y : Datum Lg) (ζ p : ℝ) (hζ : 0 ≤ ζ) (hnear : x.near Lg y ζ) (hg : y.g = x.g)
    (hg0 : x.g ≠ 0) (hpg : 0 ≤ p * x.g) (U : Lat3.Conf n G) (hU : U ∈ Lat3.Dgood Lg n p x.g) :
    |x.act Lg n U - y.act Lg n U - (x.d.ω (fun _ => 1) - y.d.ω fun _ => 1) * cells n| ≤
      ((9 / 2) * (2 * x.R + 1) ^ 3 * p ^ 2 + 1) * ζ * cells n := by
  obtain ⟨h, hm, hω⟩ := hnear
  have := phi_diff' Lg h x.g y.g p ζ hg hg0 hζ hpg x.d.m y.d.m x.d.ω y.d.ω
    (fun I J d hd => x.d.m_ok.range I J d hd)
    (fun I J d hd => y.d.m_ok.range I J d (by rw [← h]; exact hd)) hm
    (fun c => by simpa using hω c) U hU
  exact this

end M
end Stmt2
end UVLean
