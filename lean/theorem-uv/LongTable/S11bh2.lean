/- Reply 29, B3: the flattened field `x^♭_l = x^{(root cell of l)}_l` and the combinatorial step of the pass from
`x^{(c)}` to `x^♭`: if the links of the closed cells within distance 1 of `c0` satisfy `‖(x^{(c0)} - x^♭)_l‖² ≤ Δ`,
then the plaquette sum of `‖Lc‖²` changes by at most `32 |plaqs| Δ` (factor 2 in front). No `sorry`. -/
import LongTable.S11bh1
import LongTable.S11n2
import LongTable.S11bb7

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- `x^♭_l = x^{(c(l))}_l`, `c(l)` the root cell of `l` -/
noncomputable def xflat (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]
    (xs : CS n' N → Link n' → Lg.𝔤) : Link n' → Lg.𝔤 := fun l => xs (csS (n := cn n' N) N l.1) l

theorem L0_four (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)] (v : Conf n' G) (d : Link n' → Lg.𝔤)
    (z : Site n') (I : Fin 3) (Δ : ℝ)
    (h1 : ‖d (z, (planeDirs I).1)‖ ^ 2 ≤ Δ) (h2 : ‖d (shift (planeDirs I).1 z, (planeDirs I).2)‖ ^ 2 ≤ Δ)
    (h3 : ‖d (shift (planeDirs I).2 z, (planeDirs I).1)‖ ^ 2 ≤ Δ) (h4 : ‖d (z, (planeDirs I).2)‖ ^ 2 ≤ Δ) :
    ‖Ext.L0 Lg v d z I‖ ^ 2 ≤ 16 * Δ := by
  have hΔ : 0 ≤ Δ := (sq_nonneg _).trans h1
  have n1 := norm_nonneg (d (z, (planeDirs I).1))
  have n2 := norm_nonneg (d (shift (planeDirs I).1 z, (planeDirs I).2))
  have n3 := norm_nonneg (d (shift (planeDirs I).2 z, (planeDirs I).1))
  have n4 := norm_nonneg (d (z, (planeDirs I).2))
  have tri : ‖Ext.L0 Lg v d z I‖ ≤ ‖d (z, (planeDirs I).1)‖ + ‖d (shift (planeDirs I).1 z, (planeDirs I).2)‖ +
      ‖d (shift (planeDirs I).2 z, (planeDirs I).1)‖ + ‖d (z, (planeDirs I).2)‖ := by
    unfold Ext.L0
    have q1 := norm_sub_le (d (z, (planeDirs I).1) + Lg.Ad (v (z, (planeDirs I).1)) (d (shift (planeDirs I).1 z, (planeDirs I).2))
      - Lg.Ad (v (z, (planeDirs I).2)) (d (shift (planeDirs I).2 z, (planeDirs I).1))) (d (z, (planeDirs I).2))
    have q2 := norm_sub_le (d (z, (planeDirs I).1) + Lg.Ad (v (z, (planeDirs I).1)) (d (shift (planeDirs I).1 z, (planeDirs I).2)))
      (Lg.Ad (v (z, (planeDirs I).2)) (d (shift (planeDirs I).2 z, (planeDirs I).1)))
    have q3 := norm_add_le (d (z, (planeDirs I).1)) (Lg.Ad (v (z, (planeDirs I).1)) (d (shift (planeDirs I).1 z, (planeDirs I).2)))
    have q4 := LinearIsometryEquiv.norm_map (Lg.Ad (v (z, (planeDirs I).1))) (d (shift (planeDirs I).1 z, (planeDirs I).2))
    have q5 := LinearIsometryEquiv.norm_map (Lg.Ad (v (z, (planeDirs I).2))) (d (shift (planeDirs I).2 z, (planeDirs I).1))
    linarith
  calc ‖Ext.L0 Lg v d z I‖ ^ 2 ≤ (‖d (z, (planeDirs I).1)‖ + ‖d (shift (planeDirs I).1 z, (planeDirs I).2)‖ +
      ‖d (shift (planeDirs I).2 z, (planeDirs I).1)‖ + ‖d (z, (planeDirs I).2)‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _) tri
    _ ≤ 16 * Δ := by
      nlinarith [sq_nonneg (‖d (z, (planeDirs I).1)‖ - ‖d (shift (planeDirs I).1 z, (planeDirs I).2)‖),
        sq_nonneg (‖d (z, (planeDirs I).1)‖ - ‖d (shift (planeDirs I).2 z, (planeDirs I).1)‖),
        sq_nonneg (‖d (z, (planeDirs I).1)‖ - ‖d (z, (planeDirs I).2)‖),
        sq_nonneg (‖d (shift (planeDirs I).1 z, (planeDirs I).2)‖ - ‖d (shift (planeDirs I).2 z, (planeDirs I).1)‖),
        sq_nonneg (‖d (shift (planeDirs I).1 z, (planeDirs I).2)‖ - ‖d (z, (planeDirs I).2)‖),
        sq_nonneg (‖d (shift (planeDirs I).2 z, (planeDirs I).1)‖ - ‖d (z, (planeDirs I).2)‖)]

theorem B3_flat (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]
    (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N)
    (g : ℝ) (U : Conf n' G) (xs : CS n' N → Link n' → Lg.𝔤) (c0 : CS n' N) (Δ : ℝ)
    (hΔ : ∀ q : CS n' N, Cube.cdc q c0 ≤ 1 → ∀ l0 : Link n', linkInClosedCell N q l0 →
      ‖(xs c0 - xs (csS (n := cn n' N) N l0.1)) l0‖ ^ 2 ≤ Δ) :
    ∑ u ∈ plaqsY N (Ball N 1 c0), ‖Ext.Lc Lg g U (xflat Lg N xs) u.1 u.2‖ ^ 2 ≤
      2 * ∑ u ∈ plaqsY N (Ball N 1 c0), ‖Ext.Lc Lg g U (xs c0) u.1 u.2‖ ^ 2 +
        32 * (plaqsY N (Ball N 1 c0)).card * Δ := by
  have key : ∀ u ∈ plaqsY N (Ball N 1 c0), ‖Ext.Lc Lg g U (xflat Lg N xs) u.1 u.2‖ ^ 2 ≤
      2 * ‖Ext.Lc Lg g U (xs c0) u.1 u.2‖ ^ 2 + 32 * Δ := by
    intro u hu
    obtain ⟨q, hq, hu'⟩ := Finset.mem_biUnion.1 hu
    have hq1 : Cube.cdc q c0 ≤ 1 := (mem_Ball N 1 c0 q).1 hq
    obtain ⟨a1, a2, a3, a4⟩ := plaq_links_closed N q u hu'
    have hl : ∀ l, linkInClosedCell N q l → ‖(xs c0 - xflat Lg N xs) l‖ ^ 2 ≤ Δ := fun l hl => hΔ q hq1 l hl
    have hL := L0_four Lg U (xs c0 - xflat Lg N xs) u.1 u.2 Δ (hl _ a1) (hl _ a2) (hl _ a3) (hl _ a4)
    have e : Ext.Lc Lg g U (xflat Lg N xs) u.1 u.2 =
        Ext.Lc Lg g U (xs c0) u.1 u.2 - Ext.L0 Lg U (xs c0 - xflat Lg N xs) u.1 u.2 := by
      unfold Ext.Lc
      rw [L0_sub]
      simp only [Pi.sub_apply]
      abel
    rw [e]
    have := norm_sub_le (Ext.Lc Lg g U (xs c0) u.1 u.2) (Ext.L0 Lg U (xs c0 - xflat Lg N xs) u.1 u.2)
    nlinarith [norm_nonneg (Ext.Lc Lg g U (xs c0) u.1 u.2), norm_nonneg (Ext.L0 Lg U (xs c0 - xflat Lg N xs) u.1 u.2),
      norm_nonneg (Ext.Lc Lg g U (xs c0) u.1 u.2 - Ext.L0 Lg U (xs c0 - xflat Lg N xs) u.1 u.2),
      sq_nonneg (‖Ext.Lc Lg g U (xs c0) u.1 u.2‖ - ‖Ext.L0 Lg U (xs c0 - xflat Lg N xs) u.1 u.2‖)]
  calc _ ≤ ∑ u ∈ plaqsY N (Ball N 1 c0), (2 * ‖Ext.Lc Lg g U (xs c0) u.1 u.2‖ ^ 2 + 32 * Δ) :=
        Finset.sum_le_sum key
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Finset.sum_const]; ring

end Blk
end Lat3
end UVLean
