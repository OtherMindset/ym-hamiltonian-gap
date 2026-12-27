/- Reply 18, Lemma 6.6 (ii), part 1: minimisers satisfy (E).  No `sorry`. -/
import LongTable.Interp6
import LongTable.Decay5

open Finset

namespace UVLean
namespace Cube
open LemP Decay

noncomputable section
attribute [local instance] Classical.propDecidable

theorem bil_comm {ι : Type*} [DecidableEq ι] (P : Finset ι) (m : ι → ι → ℝ) (hsym : ∀ u v, m u v = m v u)
    (f g : ι → ℝ) : dotP P f (mulP P m g) = dotP P g (mulP P m f) := by
  rw [dotP_mulP, dotP_mulP, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  rw [hsym u v]; ring

theorem bil_expand {ι : Type*} [DecidableEq ι] (P : Finset ι) (m : ι → ι → ℝ) (hsym : ∀ u v, m u v = m v u)
    (f g : ι → ℝ) (t : ℝ) :
    dotP P (fun u => f u + t * g u) (mulP P m (fun u => f u + t * g u)) =
      dotP P f (mulP P m f) + 2 * t * dotP P g (mulP P m f) + t ^ 2 * dotP P g (mulP P m g) := by
  have hc := bil_comm P m hsym f g
  rw [dotP_mulP, dotP_mulP] at hc
  rw [dotP_mulP, dotP_mulP, dotP_mulP, dotP_mulP]
  have h1 : ∀ u v, (f u + t * g u) * m u v * (f v + t * g v) =
      f u * m u v * f v + t * (f u * m u v * g v) + t * (g u * m u v * f v) + t ^ 2 * (g u * m u v * g v) := by
    intro u v; ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hc]; ring

/-- stationarity of a quadratic form at a minimum along a direction -/
theorem stationary {ι : Type*} [DecidableEq ι] (P : Finset ι) (m : ι → ι → ℝ) (hsym : ∀ u v, m u v = m v u)
    (f g : ι → ℝ) (hg : 0 ≤ dotP P g (mulP P m g))
    (hmin : ∀ t : ℝ, dotP P f (mulP P m f) ≤
      dotP P (fun u => f u + t * g u) (mulP P m (fun u => f u + t * g u))) :
    dotP P g (mulP P m f) = 0 := by
  set b := dotP P g (mulP P m f) with hb
  set Q := dotP P g (mulP P m g) with hQ
  by_contra hne
  have hb2 : 0 < b ^ 2 := by positivity
  have h := hmin (-(b / (Q + 1)))
  rw [bil_expand P m hsym] at h
  have hQ1 : 0 < Q + 1 := by linarith
  have : 0 ≤ 2 * (-(b / (Q + 1))) * b + (b / (Q + 1)) ^ 2 * Q := by nlinarith
  have h2 : 2 * (-(b / (Q + 1))) * b + (b / (Q + 1)) ^ 2 * Q = b ^ 2 * (-2 * (Q + 1) + Q) / (Q + 1) ^ 2 := by
    field_simp
  rw [h2] at this
  have : b ^ 2 * (-2 * (Q + 1) + Q) / (Q + 1) ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos
    · nlinarith
    · positivity
  linarith

/-- the energy of a link field -/
def qf {n : Lat3.Tor} (N : ℕ) (Y : Finset (CS n N)) (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ)
    (A : Lat3.Link n → ℝ) : ℝ :=
  dotP (plaqsY N Y) (dT A) (mulP (plaqsY N Y) m (dT A))

theorem dT_add_smul {n : Lat3.Tor} (A B : Lat3.Link n → ℝ) (t : ℝ) :
    dT (fun l => A l + t * B l) = fun u => dT A u + t * dT B u := by
  funext u; unfold dT; ring

theorem dT_sub {n : Lat3.Tor} (A B : Lat3.Link n → ℝ) :
    dT (fun l => A l - B l) = fun u => dT A u - dT B u := by
  funext u; unfold dT; ring

/-- feasible fields: `dec A = a` on all cells of `Y` -/
def Feas {n : Lat3.Tor} (N : ℕ) (Y : Finset (CS n N)) (a : CS n N × Fin 3 → ℝ) (A : Lat3.Link n → ℝ) : Prop :=
  ∀ c ∈ Y, DecCell N c A a

theorem feas_add_adm {n : Lat3.Tor} {N : ℕ} {Y : Finset (CS n N)} {a : CS n N × Fin 3 → ℝ} {A B : Lat3.Link n → ℝ}
    (hA : Feas N Y a A) (hB : Adm N Y Y B) (t : ℝ) : Feas N Y a (fun l => A l + t * B l) := by
  intro c hc μ s hs hcor
  have := hA c hc μ s hs hcor
  have h0 := hB.1 c hc μ s hs hcor
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h0, this]
  ring

theorem feas_sub {n : Lat3.Tor} {N : ℕ} {Y : Finset (CS n N)} {a : CS n N × Fin 3 → ℝ} {A B : Lat3.Link n → ℝ}
    (hA : Feas N Y a A) (hB : Feas N Y a B) : Adm N Y Y (fun l => A l - B l) := by
  refine ⟨fun c hc μ s hs hcor => ?_, fun c hc hcS => absurd hc hcS⟩
  have h1 := hA c hc μ s hs hcor
  have h2 := hB c hc μ s hs hcor
  simp only [Finset.sum_sub_distrib, h1, h2]; ring

/-- a minimiser satisfies the Euler–Lagrange equation (E) with `J = -dÃ` -/
theorem min_E {n : Lat3.Tor} {N : ℕ} (Y : Finset (CS n N)) (a : CS n N × Fin 3 → ℝ)
    (m : (Lat3.Site n × Fin 3) → (Lat3.Site n × Fin 3) → ℝ) (hsym : ∀ u v, m u v = m v u)
    (hlow : ∀ F, 0 ≤ dotP (plaqsY N Y) F (mulP (plaqsY N Y) m F))
    (Ab At : Lat3.Link n → ℝ) (hAb : Feas N Y a Ab) (hAt : Feas N Y a At)
    (hmin : ∀ A, Feas N Y a A → qf N Y m Ab ≤ qf N Y m A) :
    ∀ B, Adm N Y Y B →
      dotP (plaqsY N Y) (dT B) (mulP (plaqsY N Y) m (dT (fun l => Ab l - At l))) =
      dotP (plaqsY N Y) (dT B) (mulP (plaqsY N Y) m (fun u => - dT At u)) := by
  intro B hB
  have hst := stationary (plaqsY N Y) m hsym (dT Ab) (dT B) (hlow _) (fun t => by
    have := hmin _ (feas_add_adm hAb hB t)
    unfold qf at this
    rw [dT_add_smul] at this
    exact this)
  rw [dT_sub]
  rw [dotP_mulP, dotP_mulP] at *
  have : ∑ u ∈ plaqsY N Y, ∑ v ∈ plaqsY N Y, dT B u * m u v * (dT Ab v - dT At v) =
      ∑ u ∈ plaqsY N Y, ∑ v ∈ plaqsY N Y, dT B u * m u v * dT Ab v -
      ∑ u ∈ plaqsY N Y, ∑ v ∈ plaqsY N Y, dT B u * m u v * dT At v := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun v _ => by ring)
  rw [this, hst]
  rw [show ∑ u ∈ plaqsY N Y, ∑ v ∈ plaqsY N Y, dT B u * m u v * -dT At v =
      -∑ u ∈ plaqsY N Y, ∑ v ∈ plaqsY N Y, dT B u * m u v * dT At v by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun u _ => by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun v _ => by ring))]
  ring

end
end Cube
end UVLean
