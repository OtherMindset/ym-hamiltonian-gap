/- Reply 24, B2 geometry: a link in a closed cell far (in cells) from `c₀` is far (in sites) from the root of `c₀`. No `sorry`. -/
import LongTable.S11m1
import LongTable.Cut1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

/-- root site `N c₀` of a cell -/
def cellRoot {n' : Tor} (N : ℕ) (c : Cube.CS n' N) : Site n' := fun i => ((N * (c i).val : ℕ) : ZMod (n' i))

theorem cd_lower (L : ℕ) [NeZero L] (u : ℤ) :
    min |u| ((L : ℤ) - |u|) ≤ (Cube.cd L (u : ZMod L) : ℤ) := by
  unfold Cube.cd
  set v := (u : ZMod L).valMinAbs with hv
  have h1 : ((v : ℤ) : ZMod L) = (u : ZMod L) := ZMod.coe_valMinAbs _
  obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub u v L).1 h1.symm
  -- v = u - L * s
  have hvs : v = u + L * s := by linarith
  have hb : v.natAbs = |v| := (Int.abs_eq_natAbs v).symm
  rw [show ((v.natAbs : ℕ) : ℤ) = |v| from (Int.abs_eq_natAbs v).symm]
  rcases eq_or_ne s 0 with h0 | h0
  · rw [hvs, h0]; simp
  · have hLs : (L : ℤ) ≤ |(L : ℤ) * s| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg L)]
      have : 1 ≤ |s| := Int.one_le_abs h0
      nlinarith [Int.natCast_nonneg L]
    have : |(L : ℤ) * s| ≤ |u| + |v| := by
      have : (L : ℤ) * s = v - u := by linarith
      rw [this]; have := abs_sub v u; linarith
    exact le_trans (min_le_right |u| ((L : ℤ) - |u|)) (by linarith)

theorem cell_far {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N)
    (hd : ∀ i, N ∣ n' i) (c c0 : Cube.CS n' N) (l : Link n') (hl : linkInClosedCell N c l) :
    N * Cube.cdc c c0 ≤ Cube.dst l.1 (cellRoot N c0) + N := by
  obtain ⟨k, hk, hlk⟩ := hl
  unfold Cube.cdc
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3)) ⟨0, Finset.mem_univ _⟩
    (fun j => Cube.cd (n' j / N) (c j - c0 j))
  rw [hj]
  refine le_trans ?_ (Nat.add_le_add_right (Cube.le_dst l.1 (cellRoot N c0) j) N)
  set M := n' j / N with hM
  have hnj : n' j = N * M := (Nat.mul_div_cancel' (hd j)).symm
  set t : ℤ := (c j - c0 j).valMinAbs with ht
  have htb : t.natAbs ≤ M / 2 := ZMod.natAbs_valMinAbs_le _
  have hcd : Cube.cd M (c j - c0 j) = t.natAbs := rfl
  rw [hcd]
  -- the difference of coordinates
  have hkj := hk j
  have hzero : (((N : ℤ) * (((c j).val : ℤ) - (c0 j).val) : ℤ) : ZMod (n' j)) =
      (((N : ℤ) * t : ℤ) : ZMod (n' j)) := by
    have : ((((c j).val : ℤ) - (c0 j).val : ℤ) : ZMod M) = ((t : ℤ) : ZMod M) := by
      rw [ht, ZMod.coe_valMinAbs]; push_cast; simp
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 this.symm
    obtain ⟨q, hq⟩ := this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hnjZ : ((n' j : ℕ) : ℤ) = (N : ℤ) * (M : ℤ) := by exact_mod_cast hnj
    refine ⟨-q, ?_⟩
    rw [hnjZ]; linear_combination -(N : ℤ) * hq
  have e : l.1 j - cellRoot N c0 j = (((N : ℤ) * t + k j : ℤ) : ZMod (n' j)) := by
    rw [hlk j]; unfold cellRoot
    have : (((N : ℤ) * t + k j : ℤ) : ZMod (n' j)) =
        (((N : ℤ) * (((c j).val : ℤ) - (c0 j).val) : ℤ) : ZMod (n' j)) + ((k j : ℕ) : ZMod (n' j)) := by
      push_cast; push_cast at hzero; linear_combination -hzero
    rw [this]; push_cast; ring
  haveI : NeZero (n' j) := inferInstance
  have hlow := cd_lower (n' j) ((N : ℤ) * t + k j)
  rw [← e] at hlow
  have hkN : (k j : ℤ) ≤ N := by have := hkj; split_ifs at this <;> omega
  have hk0 : (0 : ℤ) ≤ k j := by positivity
  have ht2 : 2 * |t| ≤ M := by
    have := htb; have h2 : |t| = (t.natAbs : ℤ) := Int.abs_eq_natAbs t
    rw [h2]; omega
  have habs : (N : ℤ) * |t| - N ≤ |(N : ℤ) * t + k j| := by
    have : |(N : ℤ) * t| = N * |t| := by rw [abs_mul]; simp
    have h3 := abs_sub_abs_le_abs_sub ((N : ℤ) * t) (-(k j : ℤ))
    rw [abs_neg, abs_of_nonneg hk0, sub_neg_eq_add] at h3
    linarith
  have habs2 : |(N : ℤ) * t + k j| ≤ N * |t| + N := by
    have := abs_add_le ((N : ℤ) * t) (k j : ℤ)
    have : |(N : ℤ) * t| = N * |t| := by rw [abs_mul]; simp
    rw [abs_of_nonneg hk0] at *; linarith
  have hNM : ((n' j : ℕ) : ℤ) = N * M := by rw [hnj]; push_cast; ring
  have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
  have hgoal : (N : ℤ) * |t| ≤ (Cube.cd (n' j) (l.1 j - cellRoot N c0 j) : ℤ) + N := by
    rcases le_min_iff.mp (le_refl (min |(N : ℤ) * t + k j| ((n' j : ℤ) - |(N : ℤ) * t + k j|))) with ⟨a, b⟩
    rcases min_choice |(N : ℤ) * t + k j| ((n' j : ℤ) - |(N : ℤ) * t + k j|) with h | h
    · rw [h] at hlow; linarith
    · rw [h] at hlow; rw [hNM] at hlow
      nlinarith
  have : (N * t.natAbs : ℤ) = N * |t| := by rw [Int.abs_eq_natAbs t]
  have hfin : ((N * t.natAbs : ℕ) : ℤ) ≤ ((Cube.cd (n' j) (l.1 j - cellRoot N c0 j) + N : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast hfin


theorem coord_eq {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]
    (hd : ∀ i, N ∣ n' i) (c c0 : Cube.CS n' N) (l : Link n') (k : Fin 3 → ℕ)
    (hlk : ∀ i, l.1 i = ((N * (c i).val + k i : ℕ) : ZMod (n' i))) (j : Fin 3) :
    ∃ t : ℤ, t.natAbs = Cube.cd (n' j / N) (c j - c0 j) ∧
      l.1 j - cellRoot N c0 j = (((N : ℤ) * t + k j : ℤ) : ZMod (n' j)) := by
  set M := n' j / N with hM
  have hnj : n' j = N * M := (Nat.mul_div_cancel' (hd j)).symm
  set t : ℤ := (c j - c0 j).valMinAbs with ht
  have hcd : Cube.cd M (c j - c0 j) = t.natAbs := rfl
  refine ⟨t, hcd.symm, ?_⟩
  have hzero : (((N : ℤ) * (((c j).val : ℤ) - (c0 j).val) : ℤ) : ZMod (n' j)) =
      (((N : ℤ) * t : ℤ) : ZMod (n' j)) := by
    have : ((((c j).val : ℤ) - (c0 j).val : ℤ) : ZMod M) = ((t : ℤ) : ZMod M) := by
      rw [ht, ZMod.coe_valMinAbs]; push_cast; simp
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 this.symm
    obtain ⟨q, hq⟩ := this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hnjZ : ((n' j : ℕ) : ℤ) = (N : ℤ) * (M : ℤ) := by exact_mod_cast hnj
    refine ⟨-q, ?_⟩
    rw [hnjZ]; linear_combination -(N : ℤ) * hq
  rw [hlk j]; unfold cellRoot
  have : (((N : ℤ) * t + k j : ℤ) : ZMod (n' j)) =
      (((N : ℤ) * (((c j).val : ℤ) - (c0 j).val) : ℤ) : ZMod (n' j)) + ((k j : ℕ) : ZMod (n' j)) := by
    push_cast; push_cast at hzero; linear_combination -hzero
  rw [this]; push_cast; ring

theorem cell_near {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N)
    (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (c c0 : Cube.CS n' N) (hc : Cube.cdc c c0 ≤ 1)
    (l : Link n') (hl : linkInClosedCell N c l) :
    Cube.dst l.1 (cellRoot N c0) ≤ 2 * N := by
  obtain ⟨k, hk, hlk⟩ := hl
  refine Cube.dst_le fun j => ?_
  obtain ⟨t, ht, e⟩ := coord_eq N hd c c0 l k hlk j
  rw [e]
  have h1 : Cube.cd (n' j / N) (c j - c0 j) ≤ 1 :=
    (Finset.le_sup (f := fun j => Cube.cd (n' j / N) (c j - c0 j)) (Finset.mem_univ j)).trans hc
  have hn : n' j = N * (n' j / N) := (Nat.mul_div_cancel' (hd j)).symm
  have hkj : k j ≤ N := by have := hk j; split_ifs at this <;> omega
  have ht1 : t.natAbs ≤ 1 := by omega
  have hb : ((N : ℤ) * t + k j).natAbs ≤ 2 * N := by
    have : |(N : ℤ) * t + k j| ≤ 2 * N := by
      have h2 : |t| ≤ 1 := by rw [Int.abs_eq_natAbs]; exact_mod_cast ht1
      rw [abs_le] at h2 ⊢
      constructor <;> nlinarith [(by exact_mod_cast hkj : (k j : ℤ) ≤ N), (by positivity : (0:ℤ) ≤ k j)]
    have := Int.abs_eq_natAbs ((N : ℤ) * t + k j)
    omega
  have h4j := h4 j
  have : 4 * N ≤ n' j := by
    have := Nat.div_mul_cancel (hd j); nlinarith
  rw [Cube.cd_of_int (n' j) _ (by omega)]
  exact hb

end Blk
end Lat3
end UVLean
