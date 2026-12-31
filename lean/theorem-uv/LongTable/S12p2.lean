/- Reply 33: outer-chart matching of `Ucfg N 1 (V_c^k)` and `Ucfg N 1 V̂_c` on the fine chart `[0, N(2ϱ+1)]³`.
No `sorry`. -/
import LongTable.S12p1
import LongTable.S12m5

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {n : Tor} [∀ i, NeZero (n i)] (N : ℕ) [NeZero N] [∀ i, NeZero (n i / N)]

theorem InCube_div (hN : 0 < N) (Wo : ℕ) (p : ZP) (μ : Fin 3) (hp : InCube ((N * Wo : ℕ) : ℤ) p μ)
    (hc : (p μ) % (N : ℤ) + 1 = N) : InCube (Wo : ℤ) (fun j => p j / (N : ℤ)) μ := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  refine ⟨fun j => ⟨Int.ediv_nonneg (hp.1 j).1 hNz.le, ?_⟩, ?_⟩
  · apply Int.ediv_le_of_le_mul hNz
    have := (hp.1 j).2; push_cast at this; linarith
  · have h1 := Int.emod_add_mul_ediv (p μ) (N : ℤ)
    have h2 := hp.2
    push_cast at h2
    show p μ / N + 1 ≤ Wo
    by_contra hcon
    have h3 : (Wo : ℤ) + 1 ≤ p μ / N + 1 := by omega
    nlinarith

theorem hUoK (hN : 0 < N) (hd : ∀ i, N ∣ n i) (ϱ : ℕ) (hs : ∀ j, 2 * ϱ + 3 ≤ n j / N)
    (Vc : Conf (cn n N) G) (o_out : Cube.CS n N) (p : ZP) (μ : Fin 3)
    (hp : InCube ((N * (2 * ϱ + 1) : ℕ) : ℤ) p μ) :
    Ucfg N (1 : Link n → G) (gact (kbox Vc o_out (2 * ϱ + 1)) Vc) (cellRoot N o_out + dsp n p, μ) =
      Ucfg N (1 : Link (tor0 N ϱ) → G) (Vhat (boxLF Vc o_out) (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N)))
        (cellRoot N (0 : Cube.CS (tor0 N ϱ) N) + dsp (tor0 N ϱ) p, μ) := by
  rw [Ucfg_one, Ucfg_one]
  have hrm1 := rm_chart N hN hd o_out p μ
  have hrm2 := rm_chart N hN (tor0_dvd N ϱ) (0 : Cube.CS (tor0 N ϱ) N) p μ
  have hrm : rm N (cellRoot N o_out + dsp n p) μ = rm N (cellRoot N (0 : Cube.CS (tor0 N ϱ) N) + dsp (tor0 N ϱ) p) μ := by
    have : ((rm N (cellRoot N o_out + dsp n p) μ : ℕ) : ℤ) =
        ((rm N (cellRoot N (0 : Cube.CS (tor0 N ϱ) N) + dsp (tor0 N ϱ) p) μ : ℕ) : ℤ) := by rw [hrm1, hrm2]
    exact_mod_cast this
  rw [← hrm]
  by_cases hc : rm N (cellRoot N o_out + dsp n p) μ + 1 = N
  · rw [if_pos hc, if_pos hc]
    have hc' : (p μ) % (N : ℤ) + 1 = N := by
      have : ((rm N (cellRoot N o_out + dsp n p) μ : ℕ) : ℤ) + 1 = N := by exact_mod_cast hc
      rw [hrm1] at this; exact this
    have hq := InCube_div N hN (2 * ϱ + 1) p μ hp hc'
    have hW1 : ∀ j, 2 * ϱ + 1 < cn n N j := fun j => by have := hs j; show 2 * ϱ + 1 < n j / N; omega
    have hW2 : ∀ j, 2 * ϱ + 1 < cn (tor0 N ϱ) N j := fun j => by show 2 * ϱ + 1 < tor0 N ϱ j / N; rw [tor0_div]; omega
    have key := hU_outer Vc o_out (0 : Site (cn (tor0 N ϱ) N)) (2 * ϱ + 1) hW1 hW2 (fun j => p j / (N : ℤ)) μ hq
    have e1 : (cl N (cellRoot N o_out + dsp n p, μ) : Link (cn n N)) =
        (o_out + dsp (cn n N) (fun j => p j / (N : ℤ)), μ) := by
      refine Prod.ext ?_ rfl
      funext j
      show csS (n := cn n N) N (cellRoot N o_out + dsp n p) j = _
      rw [csS_chart N hN hd o_out p j]; rfl
    have e2 : (cl N (cellRoot N (0 : Cube.CS (tor0 N ϱ) N) + dsp (tor0 N ϱ) p, μ) : Link (cn (tor0 N ϱ) N)) =
        ((0 : Site (cn (tor0 N ϱ) N)) + dsp (cn (tor0 N ϱ) N) (fun j => p j / (N : ℤ)), μ) := by
      refine Prod.ext ?_ rfl
      funext j
      show csS (n := cn (tor0 N ϱ) N) N (cellRoot N (0 : Cube.CS (tor0 N ϱ) N) + dsp (tor0 N ϱ) p) j = _
      rw [csS_chart N hN (tor0_dvd N ϱ) (0 : Cube.CS (tor0 N ϱ) N) p j]; rfl
    rw [e1, e2]
    exact key
  · rw [if_neg hc, if_neg hc]

end Blk
end Lat3
end UVLean
