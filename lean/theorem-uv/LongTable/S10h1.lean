/- Reply 22, A4, part 1: standard paths of `U` and of `v` stay close when `U_l v_l⁻¹` is small. No `sorry`. -/
import LongTable.S10g4

open Finset UVLean.Lat3.Cube7 UVLean.Lat3.Cov

namespace UVLean
namespace Lat3
namespace Ext
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

theorem rel_mul (E : LieEst Lg) (a b a' b' : G) :
    Lg.dist1 ((a * b) * (a' * b')⁻¹) ≤ Lg.dist1 (a * a'⁻¹) + Lg.dist1 (b * b'⁻¹) := by
  have e : (a * b) * (a' * b')⁻¹ = a * (b * b'⁻¹) * a⁻¹ * (a * a'⁻¹) := by group
  rw [e]
  refine (E.dist_mul _ _).trans ?_
  rw [add_comm, Lg.dist1_conj (b * b'⁻¹) a]

theorem rel_inv (a b : G) : Lg.dist1 (a⁻¹ * (b⁻¹)⁻¹) = Lg.dist1 (a * b⁻¹) := by
  have e : a⁻¹ * (b⁻¹)⁻¹ = a⁻¹ * (b * a⁻¹) * a⁻¹⁻¹ := by group
  rw [e, Lg.dist1_conj, ← Lg.dist1_inv (a * b⁻¹)]
  congr 1; group

theorem rel_prod_le (E : LieEst Lg) (t : ℝ) : ∀ l : List (G × G), (∀ p ∈ l, Lg.dist1 (p.1 * p.2⁻¹) ≤ t) →
    Lg.dist1 ((l.map Prod.fst).prod * ((l.map Prod.snd).prod)⁻¹) ≤ l.length * t := by
  intro l
  induction l with
  | nil => intro _; simp [Lg.dist1_one]
  | cons p l ih =>
    intro h
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine (rel_mul Lg E _ _ _ _).trans ?_
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    push_cast; linarith

theorem rel_map_le (E : LieEst Lg) (t : ℝ) (l : List ℕ) (A B : ℕ → G)
    (h : ∀ j ∈ l, Lg.dist1 (A j * (B j)⁻¹) ≤ t) :
    Lg.dist1 ((l.map A).prod * ((l.map B).prod)⁻¹) ≤ l.length * t := by
  have := rel_prod_le Lg E t (l.map fun j => (A j, B j)) (by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    exact h j hj)
  simpa [List.map_map, Function.comp_def] using this

theorem seg_rel (E : LieEst Lg) (R : ℕ) (U v : Conf n G) (z : Site n) (e0 : Fin 3 → ℤ) (μ : Fin 3) (k : ℤ)
    (t : ℝ) (he : ∀ i, -(R : ℤ) ≤ e0 i ∧ e0 i ≤ R) (hk : -(R : ℤ) ≤ e0 μ + k ∧ e0 μ + k ≤ R)
    (hU : ∀ e ∈ Bx R, ∀ ν, Lg.dist1 (U (z + dsp n e, ν) * (v (z + dsp n e, ν))⁻¹) ≤ t) :
    Lg.dist1 (seg U (z + dsp n e0) μ k * (seg v (z + dsp n e0) μ k)⁻¹) ≤ |k| * t := by
  unfold seg
  split_ifs with h
  · have := rel_map_le Lg E t (List.range k.toNat) (fun j : ℕ => U (z + dsp n e0 + j • ee n μ, μ))
      (fun j : ℕ => v (z + dsp n e0 + j • ee n μ, μ)) (by
      intro j hj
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
    simp only [List.length_range] at this
    rw [abs_of_nonneg h]
    have e : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg h
    rwa [e] at this
  · have := rel_map_le Lg E t (List.range (-k).toNat) (fun j : ℕ => (U (z + dsp n e0 - (j + 1) • ee n μ, μ))⁻¹)
      (fun j : ℕ => (v (z + dsp n e0 - (j + 1) • ee n μ, μ))⁻¹) (by
      intro j hj
      have hj' := List.mem_range.1 hj
      show Lg.dist1 _ ≤ t
      rw [rel_inv]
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
    simp only [List.length_range] at this
    have h' : 0 ≤ -k := by omega
    rw [abs_of_neg (by omega)]
    have e : ((-k).toNat : ℝ) = -k := by exact_mod_cast Int.toNat_of_nonneg h'
    rw [e] at this
    push_cast
    exact this

theorem rawPath_rel (E : LieEst Lg) (R : ℕ) (U v : Conf n G) (z : Site n) (b c : Fin 3 → ℤ) (t : ℝ)
    (hb : ∀ i, -(R : ℤ) ≤ b i ∧ b i ≤ R) (hbc : ∀ i, -(R : ℤ) ≤ b i + c i ∧ b i + c i ≤ R)
    (hU : ∀ e ∈ Bx R, ∀ ν, Lg.dist1 (U (z + dsp n e, ν) * (v (z + dsp n e, ν))⁻¹) ≤ t) :
    Lg.dist1 (rawPath U (z + dsp n b) c * (rawPath v (z + dsp n b) c)⁻¹) ≤ (|c 0| + |c 1| + |c 2|) * t := by
  unfold rawPath
  have s1 := seg_rel Lg E R U v z b 0 (c 0) t hb (by have := hbc 0; omega) hU
  have b1 : ∀ i, -(R : ℤ) ≤ (b + Pi.single 0 (c 0) : Fin 3 → ℤ) i ∧ (b + Pi.single 0 (c 0) : Fin 3 → ℤ) i ≤ R := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; exact hbc 0
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi]; simpa using hb i
  have s2 := seg_rel Lg E R U v z (b + Pi.single 0 (c 0)) 1 (c 1) t b1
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
  have s3 := seg_rel Lg E R U v z (b + Pi.single 0 (c 0) + Pi.single 1 (c 1)) 2 (c 2) t b2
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
  generalize seg v (z + dsp n b) 0 (c 0) = A' at s1 ⊢
  generalize seg v (z + dsp n (b + Pi.single 0 (c 0))) 1 (c 1) = B' at s2 ⊢
  generalize seg v (z + dsp n (b + Pi.single 0 (c 0) + Pi.single 1 (c 1))) 2 (c 2) = C' at s3 ⊢
  have h1 := rel_mul Lg E (A * B) C (A' * B') C'
  have h2 := rel_mul Lg E A B A' B'
  have h4 : ((|c 0| : ℤ) : ℝ) * t + ((|c 1| : ℤ) : ℝ) * t + ((|c 2| : ℤ) : ℝ) * t =
    (((|c 0| : ℤ) : ℝ) + ((|c 1| : ℤ) : ℝ) + ((|c 2| : ℤ) : ℝ)) * t := by ring
  linarith

theorem Tst_rel (E : LieEst Lg) (R : ℕ) (U v : Conf n G) (z : Site n) (d : Fin 3 → ℤ) (hd : d ∈ Bx R)
    (t : ℝ) (ht : 0 ≤ t)
    (hU : ∀ e ∈ Bx R, ∀ ν, Lg.dist1 (U (z + dsp n e, ν) * (v (z + dsp n e, ν))⁻¹) ≤ t) :
    Lg.dist1 (Tst U z d * (Tst v z d)⁻¹) ≤ 3 * R * t := by
  have hd' := (mem_Bx R d).1 hd
  have hbd : ∀ i, |d i| ≤ R := fun i => abs_le.2 (hd' i)
  unfold Tst
  split_ifs with h
  · have z0 : dsp n (0 : Fin 3 → ℤ) = 0 := by funext i; simp [dsp]
    have := rawPath_rel Lg E R U v z 0 d t (fun i => by simp) (fun i => by simpa using hd' i) hU
    rw [z0, add_zero] at this
    refine this.trans ?_
    have := hbd 0; have := hbd 1; have := hbd 2
    have h3 : ((|d 0| : ℤ) : ℝ) + ((|d 1| : ℤ) : ℝ) + ((|d 2| : ℤ) : ℝ) ≤ 3 * R := by
      exact_mod_cast (by omega : |d 0| + |d 1| + |d 2| ≤ 3 * (R : ℤ))
    exact mul_le_mul_of_nonneg_right h3 ht
  · rw [rel_inv]
    have := rawPath_rel Lg E R U v z d (-d) t hd' (fun i => by simp) hU
    refine this.trans ?_
    have := hbd 0; have := hbd 1; have := hbd 2
    simp only [Pi.neg_apply, abs_neg]
    have h3 : ((|d 0| : ℤ) : ℝ) + ((|d 1| : ℤ) : ℝ) + ((|d 2| : ℤ) : ℝ) ≤ 3 * R := by
      exact_mod_cast (by omega : |d 0| + |d 1| + |d 2| ≤ 3 * (R : ℤ))
    exact mul_le_mul_of_nonneg_right h3 ht


end Ext
end Lat3
end UVLean
