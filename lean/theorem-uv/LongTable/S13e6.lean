/- Reply 33, job K3: Step 2, the `Log` estimate for one link. No `sorry`. -/
import LongTable.S13e1
import LongTable.S10j1
import LongTable.S10a1

namespace UVLean
namespace Lat3
namespace Blk

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {Lg : LieData G}

/-- **Step 2 (one link).**  If `dist1 k, dist1 α, g‖x‖, g‖v‖ ≤ s ≤ 1/400` then
`‖Log(α⁻¹ k b̂⁻¹ α b) − g x − Log k + g v‖ ≤ (20 + 2κ₀) C s²`, `b = expo(g x)`, `b̂ = expo(g v)`,
`κ₀ = πρ/2`. -/
theorem step2_link (E : LieEst Lg) (E3 : LieEst3 Lg) (α k : G) (x v : Lg.𝔤) (g s : ℝ)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 400) (hg0 : 0 ≤ g)
    (hk : Lg.dist1 k ≤ s) (hα : Lg.dist1 α ≤ s) (hx : g * ‖x‖ ≤ s) (hv : g * ‖v‖ ≤ s) :
    ‖Lg.Log (α⁻¹ * k * (Lg.expo (g • v))⁻¹ * α * Lg.expo (g • x)) - g • x - Lg.Log k + g • v‖ ≤
      (20 + 2 * (Real.pi * Lg.ρ / 2)) * E.C * s ^ 2 := by
  have hρ := Lg.ρ_pos
  have hκ : 0 ≤ Real.pi * Lg.ρ / 2 := by positivity
  have hnx : ‖g • x‖ = g * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hg0]
  have hnv : ‖g • v‖ = g * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hg0]
  have hxs : ‖g • x‖ ≤ 1 / 8 := by rw [hnx]; linarith
  have hvs : ‖g • v‖ ≤ 1 / 8 := by rw [hnv]; linarith
  set b := Lg.expo (g • x) with hb
  set bh := Lg.expo (g • v) with hbh
  have db : Lg.dist1 b ≤ s := (E3.dist_expo_le _).trans (by rw [hnx]; exact hx)
  have dbh : Lg.dist1 bh ≤ s := (E3.dist_expo_le _).trans (by rw [hnv]; exact hv)
  have lb : Lg.Log b = g • x := E3.Log_expo _ hxs
  have lbh : Lg.Log bh = g • v := E3.Log_expo _ hvs
  have dbhi : Lg.dist1 bh⁻¹ ≤ s := by rw [Lg.dist1_inv]; exact dbh
  have lbhi : Lg.Log bh⁻¹ = - (g • v) := by
    rw [Lg.Log_inv _ (by linarith), lbh]
  -- m = k * bh⁻¹
  have q1 := Q_first E k bh⁻¹ s hs0 (by linarith) hk dbhi
  rw [lbhi] at q1
  have dm : Lg.dist1 (k * bh⁻¹) ≤ 2 * s := (E.dist_mul _ _).trans (by linarith)
  have wn : ‖Lg.Log (k * bh⁻¹)‖ ≤ Real.pi * Lg.ρ / 2 * (2 * s) :=
    (Log_le_dist Lg _ (by linarith)).trans (mul_le_mul_of_nonneg_left dm hκ)
  -- conjugation by α⁻¹
  have lc : Lg.Log (α⁻¹ * (k * bh⁻¹) * α⁻¹⁻¹) = Lg.Ad α⁻¹ (Lg.Log (k * bh⁻¹)) :=
    Lg.Log_conj _ _ (by linarith)
  have ad1 := E.ad_sub α⁻¹ (Lg.Log (k * bh⁻¹))
  rw [Lg.dist1_inv] at ad1
  have ad2 : ‖Lg.Ad α⁻¹ (Lg.Log (k * bh⁻¹)) - Lg.Log (k * bh⁻¹)‖ ≤
      E.C * (Real.pi * Lg.ρ / 2 * 2) * s ^ 2 := by
    refine ad1.trans ?_
    have : E.C * Lg.dist1 α * ‖Lg.Log (k * bh⁻¹)‖ ≤ E.C * s * (Real.pi * Lg.ρ / 2 * (2 * s)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hα (by linarith [E.C_ge])) wn (norm_nonneg _)
        (by nlinarith [E.C_ge])
    calc _ ≤ _ := this
      _ = _ := by ring
  have dm' : Lg.dist1 (α⁻¹ * (k * bh⁻¹) * α⁻¹⁻¹) ≤ 2 * s := by
    rw [Lg.dist1_conj]; exact dm
  -- multiply by b
  have q2 := Q_first E (α⁻¹ * (k * bh⁻¹) * α⁻¹⁻¹) b (2 * s) (by linarith) (by linarith) dm' (db.trans (by linarith))
  rw [lb] at q2
  have word : α⁻¹ * k * bh⁻¹ * α * b = (α⁻¹ * (k * bh⁻¹) * α⁻¹⁻¹) * b := by group
  rw [word]
  have hC := E.C_ge
  -- combine
  have e : Lg.Log (α⁻¹ * (k * bh⁻¹) * α⁻¹⁻¹ * b) - g • x - Lg.Log k + g • v =
      (Lg.Log (α⁻¹ * (k * bh⁻¹) * α⁻¹⁻¹ * b) - Lg.Log (α⁻¹ * (k * bh⁻¹) * α⁻¹⁻¹) - g • x) +
      (Lg.Ad α⁻¹ (Lg.Log (k * bh⁻¹)) - Lg.Log (k * bh⁻¹)) +
      (Lg.Log (k * bh⁻¹) - Lg.Log k + g • v) := by
    rw [lc]; abel
  rw [e]
  have t3 : ‖Lg.Log (k * bh⁻¹) - Lg.Log k + g • v‖ ≤ 4 * E.C * s ^ 2 := by
    have : Lg.Log (k * bh⁻¹) - Lg.Log k + g • v = Lg.Log (k * bh⁻¹) - Lg.Log k - (- (g • v)) := by abel
    rw [this]; exact q1
  have t1 : ‖Lg.Log (α⁻¹ * (k * bh⁻¹) * α⁻¹⁻¹ * b) - Lg.Log (α⁻¹ * (k * bh⁻¹) * α⁻¹⁻¹) - g • x‖ ≤
      16 * E.C * s ^ 2 := by
    refine q2.trans (le_of_eq (by ring))
  calc _ ≤ ‖Lg.Log (α⁻¹ * (k * bh⁻¹) * α⁻¹⁻¹ * b) - Lg.Log (α⁻¹ * (k * bh⁻¹) * α⁻¹⁻¹) - g • x +
        (Lg.Ad α⁻¹ (Lg.Log (k * bh⁻¹)) - Lg.Log (k * bh⁻¹))‖ +
        ‖Lg.Log (k * bh⁻¹) - Lg.Log k + g • v‖ := norm_add_le _ _
    _ ≤ (‖Lg.Log (α⁻¹ * (k * bh⁻¹) * α⁻¹⁻¹ * b) - Lg.Log (α⁻¹ * (k * bh⁻¹) * α⁻¹⁻¹) - g • x‖ +
        ‖Lg.Ad α⁻¹ (Lg.Log (k * bh⁻¹)) - Lg.Log (k * bh⁻¹)‖) + ‖Lg.Log (k * bh⁻¹) - Lg.Log k + g • v‖ :=
        by gcongr; exact norm_add_le _ _
    _ ≤ (16 * E.C * s ^ 2 + E.C * (Real.pi * Lg.ρ / 2 * 2) * s ^ 2) + 4 * E.C * s ^ 2 := by
        gcongr
    _ = _ := by ring

end Blk
end Lat3
end UVLean
