/- Reply 22, A7 (second half), part 3: standard paths in a good region. No `sorry`. -/
import LongTable.S10e2

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

theorem dsp_add (e e' : Fin 3 → ℤ) : dsp n (e + e') = dsp n e + dsp n e' := by
  funext i; simp [dsp]

theorem zsmul_ee (k : ℤ) (μ : Fin 3) : k • ee n μ = dsp n (Pi.single μ k) := by
  funext i
  by_cases h : i = μ
  · subst h; simp [dsp, ee]
  · simp [dsp, ee, Pi.single_apply, h]

theorem natsmul_ee (j : ℕ) (μ : Fin 3) : j • ee n μ = dsp n (Pi.single μ (j : ℤ)) := by
  rw [← zsmul_ee]; simp

theorem dist_prod_le (E : LieEst Lg) (t : ℝ) : ∀ l : List G, (∀ g ∈ l, Lg.dist1 g ≤ t) →
    Lg.dist1 l.prod ≤ l.length * t := by
  intro l
  induction l with
  | nil => intro _; simp [Lg.dist1_one]
  | cons a l ih =>
    intro h
    simp only [List.prod_cons, List.length_cons]
    calc Lg.dist1 (a * l.prod) ≤ Lg.dist1 a + Lg.dist1 l.prod := E.dist_mul _ _
      _ ≤ t + l.length * t := add_le_add (h a (by simp)) (ih fun g hg => h g (by simp [hg]))
      _ = ((l.length + 1 : ℕ) : ℝ) * t := by push_cast; ring

theorem seg_dist (E : LieEst Lg) (R : ℕ) (U : Conf n G) (z : Site n) (e0 : Fin 3 → ℤ) (μ : Fin 3) (k : ℤ)
    (t : ℝ) (he : ∀ i, -(R : ℤ) ≤ e0 i ∧ e0 i ≤ R) (hk : -(R : ℤ) ≤ e0 μ + k ∧ e0 μ + k ≤ R)
    (hU : ∀ e ∈ Bx R, ∀ ν, Lg.dist1 (U (z + dsp n e, ν)) ≤ t) :
    Lg.dist1 (seg U (z + dsp n e0) μ k) ≤ |k| * t := by
  unfold seg
  split_ifs with h
  · have := dist_prod_le Lg E t ((List.range k.toNat).map fun j : ℕ => U (z + dsp n e0 + j • ee n μ, μ)) (by
      intro g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
      have hj' := List.mem_range.1 hj
      have e1 : z + dsp n e0 + j • ee n μ = z + dsp n (e0 + Pi.single μ (j : ℤ)) := by
        rw [natsmul_ee, dsp_add, add_assoc]
      rw [e1]
      refine hU _ ?_ μ
      rw [mem_Bx]
      intro i
      by_cases hi : i = μ
      · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; have := he i; omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hi]; have := he i; omega)
    simp only [List.length_map, List.length_range] at this
    rw [abs_of_nonneg h]
    have e : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg h
    rwa [e] at this
  · have := dist_prod_le Lg E t ((List.range (-k).toNat).map fun j : ℕ => (U (z + dsp n e0 - (j + 1) • ee n μ, μ))⁻¹) (by
      intro g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
      have hj' := List.mem_range.1 hj
      rw [Lg.dist1_inv]
      have e1 : z + dsp n e0 - (j + 1) • ee n μ = z + dsp n (e0 - Pi.single μ ((j : ℤ) + 1)) := by
        have : ((j + 1 : ℕ) • ee n μ) = dsp n (Pi.single μ (((j + 1 : ℕ)) : ℤ)) := natsmul_ee _ _
        have h2 : dsp n (e0 - Pi.single μ ((j : ℤ) + 1)) = dsp n e0 - dsp n (Pi.single μ ((j : ℤ) + 1)) := by
          funext i; simp [dsp]
        rw [h2, sub_eq_add_neg, sub_eq_add_neg, add_assoc]
        congr 2
        have h3 : dsp n (Pi.single μ ((j : ℤ) + 1)) = (j + 1) • ee n μ := by
          rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, ← natsmul_ee]
        rw [h3]
      rw [e1]
      refine hU _ ?_ μ
      rw [mem_Bx]
      intro i
      by_cases hi : i = μ
      · subst hi; simp only [Pi.sub_apply, Pi.single_eq_same]; have := he i; omega
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne hi]; have := he i; omega)
    simp only [List.length_map, List.length_range] at this
    have h' : 0 ≤ -k := by omega
    rw [abs_of_neg (by omega)]
    have e : ((-k).toNat : ℝ) = -k := by exact_mod_cast Int.toNat_of_nonneg h'
    rw [e] at this
    push_cast
    exact this

theorem rawPath_dist (E : LieEst Lg) (R : ℕ) (U : Conf n G) (z : Site n) (b c : Fin 3 → ℤ) (t : ℝ)
    (hb : ∀ i, -(R : ℤ) ≤ b i ∧ b i ≤ R) (hbc : ∀ i, -(R : ℤ) ≤ b i + c i ∧ b i + c i ≤ R)
    (hU : ∀ e ∈ Bx R, ∀ ν, Lg.dist1 (U (z + dsp n e, ν)) ≤ t) :
    Lg.dist1 (rawPath U (z + dsp n b) c) ≤ (|c 0| + |c 1| + |c 2|) * t := by
  unfold rawPath
  have s1 := seg_dist Lg E R U z b 0 (c 0) t hb (by have := hbc 0; omega) hU
  have b1 : ∀ i, -(R : ℤ) ≤ (b + Pi.single 0 (c 0) : Fin 3 → ℤ) i ∧ (b + Pi.single 0 (c 0) : Fin 3 → ℤ) i ≤ R := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; exact hbc 0
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi]; simpa using hb i
  have s2 := seg_dist Lg E R U z (b + Pi.single 0 (c 0)) 1 (c 1) t b1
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
  have s3 := seg_dist Lg E R U z (b + Pi.single 0 (c 0) + Pi.single 1 (c 1)) 2 (c 2) t b2
    (by simp only [Pi.add_apply, Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide),
        Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 1 by decide)]; simpa using hbc 2) hU
  have e2 : z + dsp n b + (c 0) • ee n 0 = z + dsp n (b + Pi.single 0 (c 0)) := by
    rw [zsmul_ee, dsp_add, add_assoc]
  have e3 : z + dsp n b + (c 0) • ee n 0 + (c 1) • ee n 1 = z + dsp n (b + Pi.single 0 (c 0) + Pi.single 1 (c 1)) := by
    rw [zsmul_ee, zsmul_ee, dsp_add, dsp_add]; abel
  rw [e3, e2]
  generalize seg U (z + dsp n b) 0 (c 0) = A at s1 ⊢
  generalize seg U (z + dsp n (b + Pi.single 0 (c 0))) 1 (c 1) = B at s2 ⊢
  generalize seg U (z + dsp n (b + Pi.single 0 (c 0) + Pi.single 1 (c 1))) 2 (c 2) = C at s3 ⊢
  have h1 := E.dist_mul (A * B) C
  have h2 := E.dist_mul A B
  have h4 : ((|c 0| : ℤ) : ℝ) * t + ((|c 1| : ℤ) : ℝ) * t + ((|c 2| : ℤ) : ℝ) * t =
    (((|c 0| : ℤ) : ℝ) + ((|c 1| : ℤ) : ℝ) + ((|c 2| : ℤ) : ℝ)) * t := by ring
  linarith

theorem Tst_dist (E : LieEst Lg) (R : ℕ) (U : Conf n G) (z : Site n) (d : Fin 3 → ℤ) (hd : d ∈ Bx R)
    (t : ℝ) (ht : 0 ≤ t) (hU : ∀ e ∈ Bx R, ∀ ν, Lg.dist1 (U (z + dsp n e, ν)) ≤ t) :
    Lg.dist1 (Tst U z d) ≤ 3 * R * t := by
  have hd' := (mem_Bx R d).1 hd
  have hbd : ∀ i, |d i| ≤ R := fun i => abs_le.2 (hd' i)
  unfold Tst
  split_ifs with h
  · have z0 : dsp n (0 : Fin 3 → ℤ) = 0 := by funext i; simp [dsp]
    have := rawPath_dist Lg E R U z 0 d t (fun i => by simp) (fun i => by simpa using hd' i) hU
    rw [z0, add_zero] at this
    refine this.trans ?_
    have := hbd 0; have := hbd 1; have := hbd 2
    have h3 : ((|d 0| : ℤ) : ℝ) + ((|d 1| : ℤ) : ℝ) + ((|d 2| : ℤ) : ℝ) ≤ 3 * R := by
      exact_mod_cast (by omega : |d 0| + |d 1| + |d 2| ≤ 3 * (R : ℤ))
    exact mul_le_mul_of_nonneg_right h3 ht
  · rw [Lg.dist1_inv]
    have := rawPath_dist Lg E R U z d (-d) t hd' (fun i => by simp) hU
    refine this.trans ?_
    have := hbd 0; have := hbd 1; have := hbd 2
    simp only [Pi.neg_apply, abs_neg]
    have h3 : ((|d 0| : ℤ) : ℝ) + ((|d 1| : ℤ) : ℝ) + ((|d 2| : ℤ) : ℝ) ≤ 3 * R := by
      exact_mod_cast (by omega : |d 0| + |d 1| + |d 2| ≤ 3 * (R : ℤ))
    exact mul_le_mul_of_nonneg_right h3 ht

end Ext
end Lat3
end UVLean
