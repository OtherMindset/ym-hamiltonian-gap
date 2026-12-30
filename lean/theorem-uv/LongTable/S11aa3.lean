/- Reply 27, B3: the flat decay estimate (steps 2, 3, 5 of reply 27, scalar, V = 1).  No `sorry`.
For `x ∈ 𝓧_S` stationary for `dT x + dT a^♯` and any `x̃ ∈ 𝓧_S`, `X = x − x̃` satisfies
`Σ w² (dT X)² ≤ 64 κ⁴ Σ w² J²` with `J = −(dT x̃ + dT a^♯)` on a region `D` and `0` off it,
whenever `D` contains every plaquette `m`-related to a plaquette seen by a field of `𝓧_S`. -/
import LongTable.S11g2
import LongTable.S11aa2

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

theorem flat_decay : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n' : Tor) (N : ℕ) [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N →
    ∀ κ : ℝ, 1 ≤ κ → ∀ (S : Finset (Cube.CS n' N)) (m : (Site n' × Fin 3) → (Site n' × Fin 3) → ℝ),
    (∀ u v, m u v = m v u) → (∀ u v, R < dst u.1 v.1 → m u v = 0) →
    (∀ F, κ⁻¹ * Decay.dotP (plaqsY N Finset.univ) F F ≤
        Decay.dotP (plaqsY N Finset.univ) F (Decay.mulP (plaqsY N Finset.univ) m F)) →
    (∀ F, Decay.dotP (plaqsY N Finset.univ) F (Decay.mulP (plaqsY N Finset.univ) m F) ≤
        κ * Decay.dotP (plaqsY N Finset.univ) F F) →
    ∀ (a : Link (cn n' N) → ℝ) (x xt : Link n' → ℝ), XS N S x → XS N S xt →
    (∀ y, XS N S y → Decay.dotP (plaqsY N Finset.univ) (dT y)
        (Decay.mulP (plaqsY N Finset.univ) m (fun u => dT x u + dT (asharp N a) u)) = 0) →
    ∀ D : Site n' × Fin 3 → Prop,
    (∀ y, XS N S y → ∀ u v, dT y u ≠ 0 → m u v ≠ 0 → D v) →
    ∀ W : ℝ, C0 * κ ^ 2 * Real.log (2 * N) ≤ W → ∀ w : Site n' → ℝ, WeightOK N W w →
    ∑ u : Site n' × Fin 3, w u.1 ^ 2 * dT (fun l => x l - xt l) u ^ 2 ≤
      64 * κ ^ 4 * ∑ u : Site n' × Fin 3, w u.1 ^ 2 *
        (if D u then -(dT xt u + dT (asharp N a) u) else 0) ^ 2 := by
  obtain ⟨C0, hC0, hdec⟩ := decay65a
  refine ⟨C0, hC0, ?_⟩
  intro n' N _ _ hN2 hd h4 R hR hRN κ hκ S m hsym hrange hlow hup a x xt hx hxt hst D hD W hW w hw
  have hN0 : 0 < N := by omega
  set P := plaqsY N (Finset.univ : Finset (Cube.CS n' N)) with hP
  have hPu : P = Finset.univ := Finset.eq_univ_of_forall (fun u => plaqsY_univ hN0 hd u)
  set J : Site n' × Fin 3 → ℝ := fun u => if D u then -(dT xt u + dT (asharp N a) u) else 0 with hJ
  have hXS : XS N S (fun l => x l - xt l) :=
    ⟨fun l hl => by simp [hx.1 l hl, hxt.1 l hl],
     fun c hc l hl => by simp [hx.2 c hc l hl, hxt.2 c hc l hl]⟩
  have hXadm : Adm N Finset.univ S (fun l => x l - xt l) := XS_adm hN0 hd S _ hXS
  have hE : ∀ B, Adm N Finset.univ S B →
      Decay.dotP P (dT B) (Decay.mulP P m (dT (fun l => x l - xt l))) = Decay.dotP P (dT B) (Decay.mulP P m J) := by
    intro B hB
    obtain ⟨y, hy1, hy2, hy3⟩ := step2 hN0 hd S B hB
    have hyXS : XS N S y := by
      refine ⟨fun l hl => hy1 l ?_, hy2⟩
      by_contra hcon
      push Not at hcon
      exact hl hcon
    have hdy : dT B = dT y := funext fun u => (hy3 u).symm
    rw [hdy]
    have h0 := hst y hyXS
    have hΔ : ∀ v, dT (fun l => x l - xt l) v - J v =
        (dT x v + dT (asharp N a) v) - (if D v then 0 else (dT xt v + dT (asharp N a) v)) := by
      intro v
      by_cases hv : D v
      · simp only [hJ, hv, if_true]; unfold dT; ring
      · simp only [hJ, hv, if_false]; unfold dT; ring
    have hz : ∑ u ∈ P, dT y u * ∑ v ∈ P, m u v * (if D v then 0 else (dT xt v + dT (asharp N a) v)) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases h1 : dT y u = 0
      · rw [h1]; ring
      · by_cases h2 : m u v = 0
        · rw [h2]; ring
        · have := hD y hyXS u v h1 h2
          simp [this]
    have e : Decay.dotP P (dT y) (Decay.mulP P m (dT (fun l => x l - xt l))) -
        Decay.dotP P (dT y) (Decay.mulP P m J) =
        Decay.dotP P (dT y) (Decay.mulP P m (fun u => dT x u + dT (asharp N a) u)) -
          ∑ u ∈ P, dT y u * ∑ v ∈ P, m u v * (if D v then 0 else (dT xt v + dT (asharp N a) v)) := by
      unfold Decay.dotP Decay.mulP
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← mul_sub, ← mul_sub, hΔ v]
    rw [h0, hz] at e
    linarith
  have hmain := hdec n' N hN2 hd h4 R hR hRN κ hκ Finset.univ S m hsym hrange hlow hup _ hXadm J hE W hW w hw
  have hPu' : plaqsY N (Finset.univ : Finset (Cube.CS n' N)) = Finset.univ := hPu
  rw [hPu'] at hmain
  exact hmain

end Blk
end Lat3
end UVLean
