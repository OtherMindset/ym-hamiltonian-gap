/- Reply 32, job K1c (part 6): from `L_u(x^♭;V)` to `s`, and the final K1c bound.  No `sorry`. -/
import LongTable.S13c7
import LongTable.S13c8
import LongTable.S11x12

open scoped Classical
open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- `U(b,V)` with `b_l = expo(g x_l)` and `x = 0` on tree and edge links is `U(x, Ucfg 1 V)` -/
theorem Ucfg_expo (Lg : LieData G) (g : ℝ) (N : ℕ) (V : Conf n G) (x : Link n' → Lg.𝔤)
    (hx0 : ∀ l, isTree N l ∨ isEdge N l → x l = 0) :
    Ucfg N (fun l => Lg.expo (g • x l)) V = Ext.Uxv Lg g (Ucfg N (1 : Link n' → G) V) x := by
  funext l
  unfold Ext.Uxv Ucfg
  by_cases ht : isTree N l
  · have := hx0 l (Or.inl ht)
    simp [ht, this, Lg.expo_zero]
  · by_cases hc : isCross N l
    · by_cases he : isEdge N l
      · have := hx0 l (Or.inr he)
        simp [ht, hc, he, this, Lg.expo_zero]
      · simp [ht, hc, he]
    · simp [ht, hc]

/-- a plaquette holonomy of `U(x,v)` is at most `g‖L_u(x;v)‖ + C g² (4X+P)²` -/
theorem plaq_conv {n : Tor} [∀ i, NeZero (n i)] (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ)
    (g : ℝ) (hg : 0 < g) (v : Conf n G) (x : Link n → Lg.𝔤) (z : Site n) (I : Fin 3) (X P : ℝ)
    (hX : 0 ≤ X) (hP0 : 0 ≤ P) (hx : Ext.PlaqM Lg x z I X) (hv : Lg.dist1 (hol v z I) < 1 / 4)
    (hP : ‖Ext.phiC Lg g v z I‖ ≤ P) (hS : g * (4 * X + P) ≤ 1 / 100) :
    Lg.dist1 (hol (Ext.Uxv Lg g v x) z I) ≤ g * ‖Ext.Lc Lg g v x z I‖ + E.C * (g * (4 * X + P)) ^ 2 := by
  have fl := Ext.Fch_lin Lg E E3 hρ g hg v x z I X P hX hP0 hx hv hP hS
  obtain ⟨h1, h2, h3, h4⟩ := hx
  set μ := (planeDirs I).1
  set ν := (planeDirs I).2
  have hLog : Lg.Log (hol v z I) = g • Ext.phiC Lg g v z I := by
    unfold Ext.phiC Fhol
    rw [if_pos hv, smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
  have hhol : hol v z I = v (z, μ) * v (shift μ z, ν) * (v (shift ν z, μ))⁻¹ * (v (z, ν))⁻¹ := rfl
  have hU : hol (Ext.Uxv Lg g v x) z I = (Lg.expo (g • x (z, μ)) * v (z, μ)) *
      (Lg.expo (g • x (shift μ z, ν)) * v (shift μ z, ν)) *
      (Lg.expo (g • x (shift ν z, μ)) * v (shift ν z, μ))⁻¹ *
      (Lg.expo (g • x (z, ν)) * v (z, ν))⁻¹ := rfl
  have hn : ‖Lg.Log (hol v z I)‖ ≤ g * P := by
    rw [hLog, norm_smul, Real.norm_eq_abs, abs_of_pos hg]
    exact mul_le_mul_of_nonneg_left hP hg.le
  have ld := lin_dist Lg E E3 hρ g hg (x (z, μ)) (x (shift μ z, ν)) (x (shift ν z, μ)) (x (z, ν))
    (v (z, μ)) (v (shift μ z, ν)) (v (shift ν z, μ)) (v (z, ν)) (by rw [← hhol]; exact hv)
  rw [← hhol, ← hU] at ld
  have hsum : g * (‖x (z, μ)‖ + ‖x (shift μ z, ν)‖ + ‖x (shift ν z, μ)‖ + ‖x (z, ν)‖) ≤ g * (4 * X) :=
    mul_le_mul_of_nonneg_left (by linarith) hg.le
  have hd : Lg.dist1 (hol (Ext.Uxv Lg g v x) z I) ≤ g * (4 * X + P) := by
    have := hn
    nlinarith
  have hd4 : Lg.dist1 (hol (Ext.Uxv Lg g v x) z I) < 1 / 4 := by linarith
  have hLogB := dist1_le_Log Lg hρ _ hd4
  have hF : Fch Lg (Ext.Uxv Lg g v x) z I = Lg.Log (hol (Ext.Uxv Lg g v x) z I) := by
    unfold Fch Fhol; rw [if_pos hd4]
  have hgn : ‖Fch Lg (Ext.Uxv Lg g v x) z I‖ = g * ‖g⁻¹ • Fch Lg (Ext.Uxv Lg g v x) z I‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg)]; field_simp
  have hC : 0 ≤ E.C := le_trans (by norm_num) E.C_ge
  have h5 : ‖g⁻¹ • Fch Lg (Ext.Uxv Lg g v x) z I‖ ≤ ‖Ext.Lc Lg g v x z I‖ + E.C * g * (4 * X + P) ^ 2 := by
    have := norm_sub_norm_le (g⁻¹ • Fch Lg (Ext.Uxv Lg g v x) z I) (Ext.Lc Lg g v x z I)
    linarith
  calc Lg.dist1 (hol (Ext.Uxv Lg g v x) z I) ≤ ‖Fch Lg (Ext.Uxv Lg g v x) z I‖ := by rw [hF]; exact hLogB
    _ = g * ‖g⁻¹ • Fch Lg (Ext.Uxv Lg g v x) z I‖ := hgn
    _ ≤ g * (‖Ext.Lc Lg g v x z I‖ + E.C * g * (4 * X + P) ^ 2) := mul_le_mul_of_nonneg_left h5 hg.le
    _ = g * ‖Ext.Lc Lg g v x z I‖ + E.C * (g * (4 * X + P)) ^ 2 := by ring


/-- **K1c (final form).**  `x ∈ 𝔤^{free}` (zero on tree and edge links), `U^♭ = U(expo(g x), V)`, `B = Bc …`,
`p = pathU N B`, `v = vfld Lg g (gact p B)` (so `v_e = g⁻¹ Log b̂_e`).  Hypotheses: `‖x_l‖ ≤ X`,
`dist1 hol V ≤ y` on all plaquettes, `4X + κ₀ y/g ≤ T`, `s_z ≥ ‖L_u(x;V)‖` on the plaquettes of the cube `Q_z`
(the three box families), `g ≤ 1`, and the smallness conditions `κ₀ y + 4 g X ≤ 1/100`,
`s_z + C_E g T² ≤ 1`, `κ₀ (36 (R+1)³+1)·2R² g ≤ 1/400`.  Conclusion:
`∑_u ‖L⁰_u(v;1)‖² ≤ A (R+1)⁷ s_z² + B (R+1)²³ (1+N³) (1+T)⁴ g`
with `A = 18432 κ₀²`, `B = 18432 κ₀² C_E² + 1008 (87616 C_E κ₀²)²`; `A`, `B` depend only on `Lg`, `E`
(not on `N`, `R`, `z`, `V`, `x`, `g`). -/
theorem K1c [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (Lg : LieData G) (E : LieEst Lg) (E3 : LieEst3 Lg)
    (hρ : 1 ≤ Lg.ρ) (g : ℝ) (hg : 0 < g) (hg1 : g ≤ 1) (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i)
    (hn : ∀ i, 0 < n i) (R : ℕ) (hR : R < N) (z : Site n') (V : Conf n G) (x : Link n' → Lg.𝔤)
    (hx0 : ∀ l, isTree N l ∨ isEdge N l → x l = 0) (X : ℝ) (hX : 0 ≤ X) (hxX : ∀ l, ‖x l‖ ≤ X)
    (y : ℝ) (hy0 : 0 ≤ y) (hy : ∀ w I, Lg.dist1 (hol V w I) ≤ y) (T : ℝ)
    (hT : 4 * X + Real.pi * Lg.ρ / 2 * (y / g) ≤ T) (hS : Real.pi * Lg.ρ / 2 * y + g * (4 * X) ≤ 1 / 100)
    (sz : ℝ) (hsz : 0 ≤ sz)
    (h12 : ∀ a b c, a < R → b < R → c ≤ R →
      ‖Ext.Lc Lg g (Ucfg N (1 : Link n' → G) V) x (Cube7.csite z (a, b, c)) 0‖ ≤ sz)
    (h13 : ∀ a b c, a < R → b ≤ R → c < R →
      ‖Ext.Lc Lg g (Ucfg N (1 : Link n' → G) V) x (Cube7.csite z (a, b, c)) 1‖ ≤ sz)
    (h23 : ∀ a b c, a ≤ R → b < R → c < R →
      ‖Ext.Lc Lg g (Ucfg N (1 : Link n' → G) V) x (Cube7.csite z (a, b, c)) 2‖ ≤ sz)
    (hσ : sz + E.C * g * T ^ 2 ≤ 1)
    (hsm : Real.pi * Lg.ρ / 2 * ((36 * ((R : ℝ) + 1) ^ 3 + 1) * (2 * R * R * g)) ≤ 1 / 400) :
    ∑ z' : Site n', ∑ I : Fin 3,
        ‖Ext.L0 Lg (1 : Conf n' G)
          (vfld Lg g (gact (pathU (n := n) N (Bc n N R z (Ucfg N (fun l => Lg.expo (g • x l)) V)))
            (Bc n N R z (Ucfg N (fun l => Lg.expo (g • x l)) V)))) z' I‖ ^ 2 ≤
      (18432 * (Real.pi * Lg.ρ / 2) ^ 2) * ((R : ℝ) + 1) ^ 7 * sz ^ 2 +
        (18432 * (Real.pi * Lg.ρ / 2) ^ 2 * E.C ^ 2 + 1008 * (87616 * E.C * (Real.pi * Lg.ρ / 2) ^ 2) ^ 2) *
          ((R : ℝ) + 1) ^ 23 * (1 + (N : ℝ) ^ 3) * (1 + T) ^ 4 * g := by
  set κ0 := Real.pi * Lg.ρ / 2 with hκ0
  have hκ1 : 1 ≤ κ0 := by rw [hκ0]; nlinarith [Real.pi_gt_three]
  have hC : 0 ≤ E.C := le_trans (by norm_num) E.C_ge
  set v := Ucfg N (1 : Link n' → G) V with hv
  have hUb : Ucfg N (fun l => Lg.expo (g • x l)) V = Ext.Uxv Lg g v x := Ucfg_expo Lg g N V x hx0
  have hyv : ∀ z' I, Lg.dist1 (hol v z' I) ≤ y := by
    intro z' I
    rw [hv, hol_Ucfg_one N hN h hn V z' I]
    split_ifs
    · exact hy _ _
    · rw [Lg.dist1_one]; exact hy0
  have hy4 : y ≤ 1 / 100 := by nlinarith
  have hyv4 : ∀ z' I, Lg.dist1 (hol v z' I) < 1 / 4 := fun z' I => by
    have := hyv z' I; linarith
  set P := g⁻¹ * (κ0 * y) with hP
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hPn : ∀ z' I, ‖Ext.phiC Lg g v z' I‖ ≤ P := by
    intro z' I
    unfold Ext.phiC
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hg), hP]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hg).le
    exact (Fhol_norm_le Lg _).trans (mul_le_mul_of_nonneg_left (hyv z' I) (by linarith))
  have hgP : g * (4 * X + P) = 4 * g * X + κ0 * y := by rw [hP]; field_simp
  have hS' : g * (4 * X + P) ≤ 1 / 100 := by rw [hgP]; linarith
  have hgT : g * (4 * X + P) ≤ g * T := by
    refine mul_le_mul_of_nonneg_left ?_ hg.le
    have : P = κ0 * (y / g) := by rw [hP]; field_simp
    rw [this]; exact hT
  have hX' : ∀ z' I, Ext.PlaqM Lg x z' I X := fun z' I => ⟨hxX _, hxX _, hxX _, hxX _⟩
  -- the three box families for s
  set s := g * sz + E.C * (g * T) ^ 2 with hsd
  have hs0 : 0 ≤ s := by rw [hsd]; positivity
  have key : ∀ z' I, ‖Ext.Lc Lg g v x z' I‖ ≤ sz → Lg.dist1 (hol (Ucfg N (fun l => Lg.expo (g • x l)) V) z' I) ≤ s := by
    intro z' I hL
    rw [hUb]
    have := plaq_conv Lg E E3 hρ g hg v x z' I X P hX hP0 (hX' z' I) (hyv4 z' I) (hPn z' I) hS'
    refine this.trans ?_
    have h1 : g * ‖Ext.Lc Lg g v x z' I‖ ≤ g * sz := mul_le_mul_of_nonneg_left hL hg.le
    have h2 : E.C * (g * (4 * X + P)) ^ 2 ≤ E.C * (g * T) ^ 2 := by
      have h0 : 0 ≤ g * (4 * X + P) := by positivity
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hgT 2) hC
    rw [hsd]; linarith
  have hs_g : s ≤ g := by
    have : s = g * (sz + E.C * g * T ^ 2) := by rw [hsd]; ring
    rw [this]
    calc g * (sz + E.C * g * T ^ 2) ≤ g * 1 := mul_le_mul_of_nonneg_left hσ hg.le
      _ = g := by ring
  have hs1 : κ0 * ((36 * ((R : ℝ) + 1) ^ 3 + 1) * (2 * R * R * s)) ≤ 1 / 400 := by
    refine le_trans ?_ hsm
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    gcongr
  have hsum := K1c_sum Lg E E3 hρ g hg N hN h hn R hR z (Ucfg N (fun l => Lg.expo (g • x l)) V) s hs0
    (fun a b c ha hb hc => key _ _ (h12 a b c ha hb hc))
    (fun a b c ha hb hc => key _ _ (h13 a b c ha hb hc))
    (fun a b c ha hb hc => key _ _ (h23 a b c ha hb hc)) hs1
  refine hsum.trans ?_
  have hsz' : s = g * (sz + E.C * g * T ^ 2) := by rw [hsd]; ring
  rw [hsz']
  have hT0 : 0 ≤ T := by
    have : 0 ≤ 4 * X + κ0 * (y / g) := by positivity
    linarith
  exact K1c_arith κ0 E.C g sz T R ((N : ℝ) ^ 3) (by linarith) hC hg hg1 hsz hT0 (Nat.cast_nonneg R)
    (by positivity) hσ

end Blk
end Lat3
end UVLean
