/- Reply 29, B3 stage 1: the scalar face curls of `a_e/√N`, `a = g⁻¹ Log Vb` on `Bs`, in terms of `g⁻¹ F_P(Vb)`. No `sorry`. -/
import LongTable.S11bd4

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7 Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

theorem cshift_eq {n' : Tor} (N : ℕ) (μ : Fin 3) (c : CS n' N) :
    Cube.cshift μ c = shift (n := cn n' N) μ c := by
  funext j
  simp only [Cube.cshift, shift, ee, Pi.add_apply]
  by_cases h : j = μ
  · subst h; simp
  · simp [h, Pi.single_eq_of_ne h]

theorem dC_aBox_le (E : LieEst Lg) {n' : Tor} (N : ℕ) (g : ℝ) (hg : 0 < g)
    (Vb : Conf (cn n' N) G) (Bs : Finset (Link (cn n' N))) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 400)
    (hBs : ∀ b ∈ Bs, Lg.dist1 (Vb b) ≤ s) (c : CS n' N) (I : Fin 3)
    (b1 : (c, (planeDirs I).1) ∈ Bs) (b2 : (shift (planeDirs I).1 c, (planeDirs I).2) ∈ Bs)
    (b3 : (shift (planeDirs I).2 c, (planeDirs I).1) ∈ Bs) (b4 : (c, (planeDirs I).2) ∈ Bs)
    (e : Lg.𝔤) (he : ‖e‖ = 1) :
    |Cube.dC (fun p : CS n' N × Fin 3 => inner ℝ (aBox Lg g Vb Bs p) e / Real.sqrt N) (c, I)| ≤
      (g⁻¹ * ‖Fhol Lg (hol Vb c I)‖ +
        g⁻¹ * ((16 * E.C + 2 * E.C * (Real.pi * Lg.ρ / 2) + 2 * E.C * (Real.pi * Lg.ρ / 2)) * s ^ 2)) /
        Real.sqrt N := by
  have cp := curl_plain Lg E g hg s hs0 hs (Vb (c, (planeDirs I).1)) (Vb (shift (planeDirs I).1 c, (planeDirs I).2))
    (Vb (shift (planeDirs I).2 c, (planeDirs I).1)) (Vb (c, (planeDirs I).2))
    (hBs _ b1) (hBs _ b2) (hBs _ b3) (hBs _ b4)
  have hsq : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  unfold Cube.dC
  simp only [cshift_eq]
  have ea : ∀ q, aBox Lg g Vb Bs q = if q ∈ Bs then g⁻¹ • Lg.Log (Vb q) else 0 := fun q => rfl
  simp only [ea, if_pos b1, if_pos b2, if_pos b3, if_pos b4]
  have : inner ℝ (g⁻¹ • Lg.Log (Vb (c, (planeDirs I).1))) e / Real.sqrt N +
      inner ℝ (g⁻¹ • Lg.Log (Vb (shift (planeDirs I).1 c, (planeDirs I).2))) e / Real.sqrt N -
      inner ℝ (g⁻¹ • Lg.Log (Vb (shift (planeDirs I).2 c, (planeDirs I).1))) e / Real.sqrt N -
      inner ℝ (g⁻¹ • Lg.Log (Vb (c, (planeDirs I).2))) e / Real.sqrt N =
      inner ℝ (g⁻¹ • Lg.Log (Vb (c, (planeDirs I).1)) + g⁻¹ • Lg.Log (Vb (shift (planeDirs I).1 c, (planeDirs I).2)) -
        g⁻¹ • Lg.Log (Vb (shift (planeDirs I).2 c, (planeDirs I).1)) - g⁻¹ • Lg.Log (Vb (c, (planeDirs I).2))) e
        / Real.sqrt N := by
    simp only [inner_add_left, inner_sub_left]; ring
  rw [this, abs_div, abs_of_nonneg hsq]
  refine div_le_div_of_nonneg_right ?_ hsq
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [he, mul_one]
  have hol_eq : hol Vb c I = Vb (c, (planeDirs I).1) * Vb (shift (planeDirs I).1 c, (planeDirs I).2) *
      (Vb (shift (planeDirs I).2 c, (planeDirs I).1))⁻¹ * (Vb (c, (planeDirs I).2))⁻¹ := rfl
  rw [hol_eq]
  exact cp

end Blk
end Lat3
end UVLean
