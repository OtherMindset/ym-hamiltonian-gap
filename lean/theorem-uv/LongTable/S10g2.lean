/- Reply 22, A6 (second half), part 5: the local bound in a cell, for a general `V`. No `sorry`. -/
import LongTable.S10g1
import LongTable.S10a6
import LongTable.S10e4

namespace UVLean
namespace Lat3

namespace Ext
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Lg : LieData G) {n : Tor} [∀ i, NeZero (n i)]

theorem L0_diff_pt (E : LieEst Lg) (v : Conf n G) (x : Link n → Lg.𝔤) (t : ℝ) (z : Site n) (I : Fin 3)
    (h1 : Lg.dist1 (v (z, (planeDirs I).1)) ≤ t) (h2 : Lg.dist1 (v (z, (planeDirs I).2)) ≤ t) :
    ‖L0 Lg v x z I - L0 Lg 1 x z I‖ ≤
      E.C * t * (‖x (shift (planeDirs I).1 z, (planeDirs I).2)‖ + ‖x (shift (planeDirs I).2 z, (planeDirs I).1)‖) := by
  rw [L0_one]
  unfold L0
  set μ := (planeDirs I).1
  set ν := (planeDirs I).2
  have hC : 0 ≤ E.C := by linarith [E.C_ge]
  have a1 : ‖Lg.Ad (v (z, μ)) (x (shift μ z, ν)) - x (shift μ z, ν)‖ ≤ E.C * t * ‖x (shift μ z, ν)‖ :=
    (E.ad_sub _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) (norm_nonneg _))
  have a2 : ‖Lg.Ad (v (z, ν)) (x (shift ν z, μ)) - x (shift ν z, μ)‖ ≤ E.C * t * ‖x (shift ν z, μ)‖ :=
    (E.ad_sub _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC) (norm_nonneg _))
  have e : x (z, μ) + Lg.Ad (v (z, μ)) (x (shift μ z, ν)) - Lg.Ad (v (z, ν)) (x (shift ν z, μ)) - x (z, ν)
      - (x (z, μ) + x (shift μ z, ν) - x (shift ν z, μ) - x (z, ν))
      = (Lg.Ad (v (z, μ)) (x (shift μ z, ν)) - x (shift μ z, ν))
        - (Lg.Ad (v (z, ν)) (x (shift ν z, μ)) - x (shift ν z, μ)) := by abel
  rw [e]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add a1 a2
    _ = _ := by ring

end Ext

namespace Blk
open Cube7

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

/-- the local quantity bounding `|x|²` in the cell `q` -/
noncomputable def Mq2 [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (N : ℕ) (q : Site n) (c : ℝ)
    (v : Conf n' G) (x : Link n' → Lg.𝔤) : ℝ :=
  ∑ p ∈ Pset N, (2 * ‖Ext.L0 Lg v x (embSite N n' q + dsp n' p.1) p.2‖ ^ 2 +
    4 * c ^ 2 * (‖x (shift (planeDirs p.2).1 (embSite N n' q + dsp n' p.1), (planeDirs p.2).2)‖ ^ 2 +
      ‖x (shift (planeDirs p.2).2 (embSite N n' q + dsp n' p.1), (planeDirs p.2).1)‖ ^ 2))

/-- the links of `v' = U(1, V^k)` at the base of a plaquette of the closed cell are `t`-close to `1` -/
theorem vprime_close [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (V' : Conf n G) (q : Site n) (t : ℝ) (ht : 0 ≤ t)
    (hk : ∀ (u : Fin 3 → ℕ) (μ : Fin 3), (∀ i, u i ≤ 1) → u μ = 0 →
      Lg.dist1 (V' (fun i => q i + ((u i : ℕ) : ZMod (n i)), μ)) ≤ t)
    (z : ZP) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ N) (μ : Fin 3) (hμ : z μ + 1 ≤ N) :
    Lg.dist1 (Ucfg N (1 : Link n' → G) V' (embSite N n' q + dsp n' z, μ)) ≤ t := by
  rw [Ucfg_one]
  by_cases hc : rm N (embSite N n' q + dsp n' z) μ + 1 = N
  · rw [if_pos hc]
    have e : cl N (embSite N n' q + dsp n' z, μ) =
        ((fun i => q i + (((if z i = N then 1 else 0 : ℕ)) : ZMod (n i))), μ) := by
      unfold cl
      refine Prod.ext ?_ rfl
      funext i
      show csS N (embSite N n' q + dsp n' z) i = _
      rw [csS_cell N hN h hn q z hz i]
      by_cases hi : z i = N <;> simp [hi]
    rw [e]
    exact hk _ μ (fun i => by split_ifs <;> omega) (by
      have : z μ ≠ N := by omega
      simp [this])
  · rw [if_neg hc, Lg.dist1_one]; exact ht

section
variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]

theorem cell_bound (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (V : Conf n G) (x : Link n' → Lg.𝔤)
    (hx : ∀ l, ¬ isFree N l → x l = 0) (q : Site n) (t : ℝ) (ht : 0 ≤ t) (k : Site n → G)
    (hk : ∀ (u : Fin 3 → ℕ) (μ : Fin 3), (∀ i, u i ≤ 1) → u μ = 0 →
      Lg.dist1 (gact k V (fun i => q i + ((u i : ℕ) : ZMod (n i)), μ)) ≤ t)
    (l : Link n') (hl : csS N l.1 = q) :
    ‖x l‖ ^ 2 ≤ (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 2 *
      Mq2 Lg N q (E.C * t) (Ucfg N (1 : Link n' → G) V) x := by
  have hC : 0 ≤ E.C := by linarith [E.C_ge]
  set v := Ucfg N (1 : Link n' → G) V with hvd
  set k' : Site n' → G := fun z => k (csS N z) with hk'
  set x' := Ext.xg Lg k' x with hx'
  have hv' : gact k' v = Ucfg N (1 : Link n' → G) (gact k V) := (Ext.Ucfg_one_gauge N hN h hn k V).symm
  have hxx : ∀ l', ‖x' l'‖ = ‖x l'‖ := fun l' => by
    simp only [hx', Ext.xg, LinearIsometryEquiv.norm_map]
  have hx0 : ∀ l', ¬ isFree N l' → x' l' = 0 := fun l' hl' => by
    simp only [hx', Ext.xg, hx l' hl', map_zero]
  set S := Mq2 Lg N q (E.C * t) v x with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => by positivity
  have hmain := free_bound_one Lg E E3 hρ N hN h hn x' hx0 q (Real.sqrt S) (Real.sqrt_nonneg _)
    (fun z I hzI => by
      have hp : (z, I) ∈ Pset N := (mem_Pset N (z, I)).2 hzI
      set w := embSite N n' q + dsp n' z with hw
      have hz : ∀ i, 0 ≤ z i ∧ z i ≤ N := fun i => hzI.1 i
      have c1 := vprime_close Lg N hN h hn (gact k V) q t ht (fun u μ hu hμ => hk u μ hu hμ) z hz
        (planeDirs I).1 hzI.2.1
      have c2 := vprime_close Lg N hN h hn (gact k V) q t ht (fun u μ hu hμ => hk u μ hu hμ) z hz
        (planeDirs I).2 hzI.2.2
      rw [← hv'] at c1 c2
      have d := Ext.L0_diff_pt Lg E (gact k' v) x' t w I c1 c2
      have g : Ext.L0 Lg (gact k' v) x' w I = Lg.Ad (k' w) (Ext.L0 Lg v x w I) := Ext.L0_gauge Lg k' v x w I
      have gn : ‖Ext.L0 Lg (gact k' v) x' w I‖ = ‖Ext.L0 Lg v x w I‖ := by
        rw [g, LinearIsometryEquiv.norm_map]
      rw [hxx, hxx] at d
      set a := ‖Ext.L0 Lg v x w I‖
      set b1 := ‖x (shift (planeDirs I).1 w, (planeDirs I).2)‖
      set b2 := ‖x (shift (planeDirs I).2 w, (planeDirs I).1)‖
      have tri : ‖Ext.L0 Lg 1 x' w I‖ ≤ a + E.C * t * (b1 + b2) := by
        calc ‖Ext.L0 Lg 1 x' w I‖ ≤ ‖Ext.L0 Lg (gact k' v) x' w I‖ + ‖Ext.L0 Lg (gact k' v) x' w I - Ext.L0 Lg 1 x' w I‖ := by
              have := norm_sub_le (Ext.L0 Lg (gact k' v) x' w I) (Ext.L0 Lg (gact k' v) x' w I - Ext.L0 Lg 1 x' w I)
              simpa using this
          _ ≤ a + E.C * t * (b1 + b2) := by rw [gn]; exact add_le_add le_rfl d
      have term : (a + E.C * t * (b1 + b2)) ^ 2 ≤ 2 * a ^ 2 + 4 * (E.C * t) ^ 2 * (b1 ^ 2 + b2 ^ 2) := by
        nlinarith [sq_nonneg (a - E.C * t * (b1 + b2)), sq_nonneg (b1 - b2), sq_nonneg (E.C * t)]
      have inS : 2 * a ^ 2 + 4 * (E.C * t) ^ 2 * (b1 ^ 2 + b2 ^ 2) ≤ S :=
        Finset.single_le_sum (f := fun p : ZP × Fin 3 => 2 * ‖Ext.L0 Lg v x (embSite N n' q + dsp n' p.1) p.2‖ ^ 2 +
          4 * (E.C * t) ^ 2 * (‖x (shift (planeDirs p.2).1 (embSite N n' q + dsp n' p.1), (planeDirs p.2).2)‖ ^ 2 +
            ‖x (shift (planeDirs p.2).2 (embSite N n' q + dsp n' p.1), (planeDirs p.2).1)‖ ^ 2))
          (fun p _ => by positivity) hp
      refine (Real.le_sqrt (norm_nonneg _) hS0).2 ?_
      have : ‖Ext.L0 Lg 1 x' w I‖ ^ 2 ≤ (a + E.C * t * (b1 + b2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) tri 2
      linarith) l hl
  have h1 : ‖x l‖ ≤ 8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2 * Real.sqrt S := by
    rw [← hxx l]; exact hmain
  calc ‖x l‖ ^ 2 ≤ (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2 * Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hS0]

end

end Blk
end Lat3
end UVLean
