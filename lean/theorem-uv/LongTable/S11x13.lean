/- C5, step 2 (size part): `|x_e| ≤ N⁴` for a general coarse field `V`, from `free_bound_one` (`V = 1`), the gauge
covariance of `L⁰` and a bootstrap on the sup of `|x|`. The per-cell gauge `k q` is a visible hypothesis (it is
the gauge of `C4_asm`, chosen after the cell). No `sorry`. -/
import LongTable.S10f2
import LongTable.S10a5

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk
open Cube7

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)
variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]

/-- one cell: `‖x_l‖ ≤ K (M + 2 C t X)` for the links `l` of the cell `q`, where `X` bounds `|x|` everywhere,
`M` bounds `|L⁰_U x|` on the plaquettes of the closed cell and the gauge `k` makes the two links of each of
those plaquettes that carry the twist `t`-close to `1`. -/
theorem free_bound_cell (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (U : Conf n' G) (x : Link n' → Lg.𝔤)
    (hx : ∀ l, ¬ isFree N l → x l = 0) (q : Site n) (k : Site n' → G) (t : ℝ) (ht : 0 ≤ t)
    (hk : ∀ z I, PlaqIn (N : ℤ) z I →
      Lg.dist1 (gact k U (embSite N n' q + dsp n' z, (planeDirs I).1)) ≤ t ∧
      Lg.dist1 (gact k U (embSite N n' q + dsp n' z, (planeDirs I).2)) ≤ t)
    (M X : ℝ) (hM0 : 0 ≤ M) (hX0 : 0 ≤ X) (hX : ∀ l, ‖x l‖ ≤ X)
    (hM : ∀ z I, PlaqIn (N : ℤ) z I → ‖Ext.L0 Lg U x (embSite N n' q + dsp n' z) I‖ ≤ M)
    (l : Link n') (hl : csS N l.1 = q) :
    ‖x l‖ ≤ 8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2 * (M + 2 * E.C * t * X) := by
  have hC : 0 ≤ E.C := by linarith [E.C_ge]
  have hx' : ∀ l, ¬ isFree N l → Ext.xg Lg k x l = 0 := fun l hl => by
    unfold Ext.xg; rw [hx l hl, map_zero]
  have hnorm : ∀ l, ‖Ext.xg Lg k x l‖ = ‖x l‖ := fun l => by
    unfold Ext.xg; exact LinearIsometryEquiv.norm_map _ _
  have key := free_bound_one Lg E E3 hρ N hN h hn (Ext.xg Lg k x) hx' q (M + 2 * E.C * t * X)
    (by positivity) (fun z I hzI => by
      set w := embSite N n' q + dsp n' z with hw
      set μ := (planeDirs I).1
      set ν := (planeDirs I).2
      have e0 : Ext.L0 Lg (gact k U) (Ext.xg Lg k x) w I = Lg.Ad (k w) (Ext.L0 Lg U x w I) :=
        Ext.L0_gauge Lg k U x w I
      have h1 : ‖Ext.L0 Lg (gact k U) (Ext.xg Lg k x) w I‖ ≤ M := by
        rw [e0, LinearIsometryEquiv.norm_map]; exact hM z I hzI
      obtain ⟨hk1, hk2⟩ := hk z I hzI
      have d1 : ‖Lg.Ad (gact k U (w, μ)) (Ext.xg Lg k x (shift μ w, ν)) - Ext.xg Lg k x (shift μ w, ν)‖ ≤
          E.C * t * X := by
        have hh : E.C * Lg.dist1 (gact k U (w, μ)) * ‖x (shift μ w, ν)‖ ≤ E.C * t * X :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk1 hC) (hX _) (norm_nonneg _) (by positivity)
        refine (E.ad_sub _ _).trans ?_
        rw [hnorm]
        exact hh
      have d2 : ‖Lg.Ad (gact k U (w, ν)) (Ext.xg Lg k x (shift ν w, μ)) - Ext.xg Lg k x (shift ν w, μ)‖ ≤
          E.C * t * X := by
        have hh : E.C * Lg.dist1 (gact k U (w, ν)) * ‖x (shift ν w, μ)‖ ≤ E.C * t * X :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk2 hC) (hX _) (norm_nonneg _) (by positivity)
        refine (E.ad_sub _ _).trans ?_
        rw [hnorm]
        exact hh
      rw [Ext.L0_one]
      have e1 : (Ext.xg Lg k x) (w, μ) + (Ext.xg Lg k x) (shift μ w, ν) - (Ext.xg Lg k x) (shift ν w, μ) -
          (Ext.xg Lg k x) (w, ν) = Ext.L0 Lg (gact k U) (Ext.xg Lg k x) w I -
          ((Lg.Ad (gact k U (w, μ)) (Ext.xg Lg k x (shift μ w, ν)) - Ext.xg Lg k x (shift μ w, ν)) -
           (Lg.Ad (gact k U (w, ν)) (Ext.xg Lg k x (shift ν w, μ)) - Ext.xg Lg k x (shift ν w, μ))) := by
        unfold Ext.L0; abel
      rw [e1]
      calc _ ≤ ‖Ext.L0 Lg (gact k U) (Ext.xg Lg k x) w I‖ +
          ‖(Lg.Ad (gact k U (w, μ)) (Ext.xg Lg k x (shift μ w, ν)) - Ext.xg Lg k x (shift μ w, ν)) -
           (Lg.Ad (gact k U (w, ν)) (Ext.xg Lg k x (shift ν w, μ)) - Ext.xg Lg k x (shift ν w, μ))‖ := norm_sub_le _ _
        _ ≤ M + (E.C * t * X + E.C * t * X) := add_le_add h1 ((norm_sub_le _ _).trans (add_le_add d1 d2))
        _ = M + 2 * E.C * t * X := by ring) l hl
  rw [hnorm] at key
  exact key


/-- **Bootstrap.** If every cell has a gauge `k q` that makes the twist links `t`-close to `1`, with `2 K C t ≤ 1/2`
(`K = 8πρN²`), and `|L⁰_U x| ≤ M` on the plaquettes of all closed cells, then `|x_l| ≤ 2 K M` for every link. -/
theorem free_bound_all (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (U : Conf n' G) (x : Link n' → Lg.𝔤)
    (hx : ∀ l, ¬ isFree N l → x l = 0) (t : ℝ) (ht : 0 ≤ t)
    (hk : ∀ q : Site n, ∃ k : Site n' → G, ∀ z I, PlaqIn (N : ℤ) z I →
      Lg.dist1 (gact k U (embSite N n' q + dsp n' z, (planeDirs I).1)) ≤ t ∧
      Lg.dist1 (gact k U (embSite N n' q + dsp n' z, (planeDirs I).2)) ≤ t)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ q : Site n, ∀ z I, PlaqIn (N : ℤ) z I → ‖Ext.L0 Lg U x (embSite N n' q + dsp n' z) I‖ ≤ M)
    (hsmall : 2 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * E.C * t ≤ 1 / 2) (l : Link n') :
    ‖x l‖ ≤ 2 * (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) * M := by
  have hC : 0 ≤ E.C := by linarith [E.C_ge]
  have hρ0 : 0 < Lg.ρ := by linarith
  set K := 8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2 with hK
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hKpos : 0 < K := by positivity
  obtain ⟨l0, hl0⟩ := Finite.exists_max (fun l : Link n' => ‖x l‖)
  set X := ‖x l0‖ with hXd
  have hX0 : 0 ≤ X := norm_nonneg _
  have hXb : ∀ l, ‖x l‖ ≤ X := hl0
  obtain ⟨k, hkq⟩ := hk (csS N l0.1)
  have h1 := free_bound_cell Lg E E3 hρ N hN h hn U x hx (csS N l0.1) k t ht hkq M X hM0 hX0 hXb
    (hM _) l0 rfl
  have h2 : X ≤ K * (M + 2 * E.C * t * X) := h1
  have h3 : K * (2 * E.C * t * X) ≤ X / 2 := by
    have : 2 * K * E.C * t ≤ 1 / 2 := by rw [hK]; linarith
    nlinarith [mul_nonneg hX0 (by linarith : 0 ≤ 1 / 2 - 2 * K * E.C * t)]
  have h4 : X ≤ 2 * K * M := by nlinarith
  exact (hXb l).trans h4

end Blk
end Lat3
end UVLean
