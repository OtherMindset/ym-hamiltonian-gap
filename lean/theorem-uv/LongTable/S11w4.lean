/- Reply 27 §3, fact 1 (part 1): congruence lemmas. `seg`, `rawPath`, `Tst` depend only on the links in the box. No `sorry`. -/
import LongTable.S10e3
import LongTable.S10h3
import LongTable.S10a4

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {n : Tor} [∀ i, NeZero (n i)]

theorem seg_congr (R : ℕ) (U U' : Conf n G) (z : Site n) (e0 : Fin 3 → ℤ) (μ : Fin 3) (k : ℤ)
    (he : ∀ i, -(R : ℤ) ≤ e0 i ∧ e0 i ≤ R) (hk : -(R : ℤ) ≤ e0 μ + k ∧ e0 μ + k ≤ R)
    (hU : ∀ e ∈ Bx R, ∀ ν, U (z + dsp n e, ν) = U' (z + dsp n e, ν)) :
    seg U (z + dsp n e0) μ k = seg U' (z + dsp n e0) μ k := by
  unfold seg
  split_ifs with h
  · congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.1 hj
    have e1 : z + dsp n e0 + j • ee n μ = z + dsp n (e0 + Pi.single μ (j : ℤ)) := by
      rw [natsmul_ee, dsp_add, add_assoc]
    rw [e1]
    refine hU _ ?_ μ
    rw [mem_Bx]
    intro i
    by_cases hi : i = μ
    · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; have := he i; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi]; have := he i; omega
  · congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.1 hj
    have e1 : z + dsp n e0 - (j + 1) • ee n μ = z + dsp n (e0 - Pi.single μ ((j : ℤ) + 1)) := by
      have h2 : dsp n (e0 - Pi.single μ ((j : ℤ) + 1)) = dsp n e0 - dsp n (Pi.single μ ((j : ℤ) + 1)) := by
        funext i; simp [dsp]
      rw [h2, sub_eq_add_neg, sub_eq_add_neg, add_assoc]
      congr 2
      have h3 : dsp n (Pi.single μ ((j : ℤ) + 1)) = (j + 1) • ee n μ := by
        rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, ← natsmul_ee]
      rw [h3]
    rw [e1]
    have : U (z + dsp n (e0 - Pi.single μ ((j : ℤ) + 1)), μ) = U' (z + dsp n (e0 - Pi.single μ ((j : ℤ) + 1)), μ) := by
      refine hU _ ?_ μ
      rw [mem_Bx]
      intro i
      by_cases hi : i = μ
      · subst hi; simp only [Pi.sub_apply, Pi.single_eq_same]; have := he i; omega
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne hi]; have := he i; omega
    rw [this]

theorem rawPath_congr (R : ℕ) (U U' : Conf n G) (z : Site n) (b c : Fin 3 → ℤ)
    (hb : ∀ i, -(R : ℤ) ≤ b i ∧ b i ≤ R) (hbc : ∀ i, -(R : ℤ) ≤ b i + c i ∧ b i + c i ≤ R)
    (hU : ∀ e ∈ Bx R, ∀ ν, U (z + dsp n e, ν) = U' (z + dsp n e, ν)) :
    rawPath U (z + dsp n b) c = rawPath U' (z + dsp n b) c := by
  unfold rawPath
  have s1 := seg_congr R U U' z b 0 (c 0) hb (by have := hbc 0; omega) hU
  have b1 : ∀ i, -(R : ℤ) ≤ (b + Pi.single 0 (c 0) : Fin 3 → ℤ) i ∧ (b + Pi.single 0 (c 0) : Fin 3 → ℤ) i ≤ R := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; exact hbc 0
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi]; simpa using hb i
  have s2 := seg_congr R U U' z (b + Pi.single 0 (c 0)) 1 (c 1) b1
    (by simp only [Pi.add_apply, Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide)]; simpa using hbc 1) hU
  have b2 : ∀ i, -(R : ℤ) ≤ (b + Pi.single 0 (c 0) + Pi.single 1 (c 1) : Fin 3 → ℤ) i ∧
      (b + Pi.single 0 (c 0) + Pi.single 1 (c 1) : Fin 3 → ℤ) i ≤ R := by
    intro i
    fin_cases i
    · simp only [Pi.add_apply, Fin.zero_eta, Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
      simpa using hbc 0
    · simp only [Pi.add_apply, Fin.mk_one, Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide)]
      simpa using hbc 1
    · simp only [Pi.add_apply, Fin.reduceFinMk, Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide),
        Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
      simpa using hb 2
  have s3 := seg_congr R U U' z (b + Pi.single 0 (c 0) + Pi.single 1 (c 1)) 2 (c 2) b2
    (by simp only [Pi.add_apply, Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide),
        Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by decide)]; simpa using hbc 2) hU
  have e2 : z + dsp n b + (c 0) • ee n 0 = z + dsp n (b + Pi.single 0 (c 0)) := by
    rw [zsmul_ee, dsp_add, add_assoc]
  have e3 : z + dsp n b + (c 0) • ee n 0 + (c 1) • ee n 1 = z + dsp n (b + Pi.single 0 (c 0) + Pi.single 1 (c 1)) := by
    rw [zsmul_ee, zsmul_ee, dsp_add, dsp_add]; abel
  rw [e3, e2, s1, s2, s3]

theorem Tst_congr (R : ℕ) (U U' : Conf n G) (z : Site n) (d : Fin 3 → ℤ) (hd : d ∈ Bx R)
    (hU : ∀ e ∈ Bx R, ∀ ν, U (z + dsp n e, ν) = U' (z + dsp n e, ν)) :
    Tst U z d = Tst U' z d := by
  have hd' := (mem_Bx R d).1 hd
  unfold Tst
  split_ifs with h
  · have z0 : dsp n (0 : Fin 3 → ℤ) = 0 := by funext i; simp [dsp]
    have := rawPath_congr R U U' z 0 d (fun i => by simp) (fun i => by simpa using hd' i) hU
    rwa [z0, add_zero] at this
  · rw [rawPath_congr R U U' z d (-d) hd' (fun i => by simp) hU]


variable (Lg : LieData G)

theorem hol_congr (U U' : Conf n G) (z : Site n) (I : Fin 3)
    (h1 : U (z, (planeDirs I).1) = U' (z, (planeDirs I).1))
    (h2 : U (shift (planeDirs I).1 z, (planeDirs I).2) = U' (shift (planeDirs I).1 z, (planeDirs I).2))
    (h3 : U (shift (planeDirs I).2 z, (planeDirs I).1) = U' (shift (planeDirs I).2 z, (planeDirs I).1))
    (h4 : U (z, (planeDirs I).2) = U' (z, (planeDirs I).2)) : hol U z I = hol U' z I := by
  unfold hol; simp only [h1, h2, h3, h4]

theorem plaq_mem (R : ℕ) (e : ZP) (he : e ∈ Bx R) (μ : Fin 3) : e + Pi.single μ 1 ∈ Bx (R + 1) := by
  rw [mem_Bx] at he ⊢
  intro k
  have hk0 := he k
  by_cases hk : k = μ
  · subst hk; simp only [Pi.add_apply, Pi.single_eq_same]; push_cast; omega
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hk]; push_cast; omega

theorem Fch_congr (R : ℕ) (U U' : Conf n G) (z : Site n) (e : ZP) (he : e ∈ Bx R) (I : Fin 3)
    (hU : ∀ e ∈ Bx (R + 1), ∀ ν, U (z + dsp n e, ν) = U' (z + dsp n e, ν)) :
    Fch Lg U (z + dsp n e) I = Fch Lg U' (z + dsp n e) I := by
  unfold Fch
  rw [hol_congr U U' (z + dsp n e) I (hU e (Bx_mono (Nat.le_succ R) he) _)
    (by rw [shift_dsp]; exact hU _ (plaq_mem R e he _) _)
    (by rw [shift_dsp]; exact hU _ (plaq_mem R e he _) _)
    (hU e (Bx_mono (Nat.le_succ R) he) _)]

theorem L0_congr (R : ℕ) (v : Conf n G) (x x' : Link n → Lg.𝔤) (z : Site n) (e : ZP) (he : e ∈ Bx R) (I : Fin 3)
    (hx : ∀ e ∈ Bx (R + 1), ∀ ν, x (z + dsp n e, ν) = x' (z + dsp n e, ν)) :
    L0 Lg v x (z + dsp n e) I = L0 Lg v x' (z + dsp n e) I := by
  unfold L0
  rw [hx e (Bx_mono (Nat.le_succ R) he) _, hx e (Bx_mono (Nat.le_succ R) he) _]
  rw [show shift (planeDirs I).1 (z + dsp n e) = z + dsp n (e + Pi.single (planeDirs I).1 1) from shift_dsp _ _ _,
    show shift (planeDirs I).2 (z + dsp n e) = z + dsp n (e + Pi.single (planeDirs I).2 1) from shift_dsp _ _ _,
    hx _ (plaq_mem R e he _) _, hx _ (plaq_mem R e he _) _]

end Ext
end Lat3
end UVLean
