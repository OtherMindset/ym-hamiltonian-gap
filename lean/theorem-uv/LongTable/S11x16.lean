/- C5, step 1 glue: every plaquette lies in `plaqsY (Ball r (cell of its root))`, and `Hpt` from the `ℓ²` bound of B3. No `sorry`. -/
import LongTable.S11f1
import LongTable.S11n2
import LongTable.S11o2
import LongTable.S11x15

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

theorem plaqsY_ball {n' : Tor} {N : ℕ} (hN : 0 < N) (hd : ∀ i, N ∣ n' i) [∀ i, NeZero (n' i)]
    [∀ i, NeZero (n' i / N)] (r : ℕ) (u : Site n' × Fin 3) :
    u ∈ Cube.plaqsY N (Ball N r (csS (n := cn n' N) N u.1)) := by
  have h : ∀ i, n' i = N * (cn n' N) i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hn : ∀ i, 0 < (cn n' N) i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨z, I⟩ := u
  unfold Cube.plaqsY
  rw [Finset.mem_biUnion]
  refine ⟨csS (n := cn n' N) N z, (mem_Ball N r _ _).2 (by rw [cdc_self]; exact Nat.zero_le _), ?_⟩
  unfold Cube.plaqsOf
  rw [Finset.mem_image]
  refine ⟨(fun i => (rm N z i : ℤ), I), ?_, ?_⟩
  · unfold Cube.bp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_, ?_⟩
    · rw [Cube.mem_Vf]; intro i; have := rm_lt N hN z i; simp only; constructor <;> omega
    · simp only; have := rm_lt N hN z ((planeDirs I).1); omega
    · simp only; have := rm_lt N hN z ((planeDirs I).2); omega
  · have hz := site_decomp (n := cn n' N) N hN h hn z
    refine Prod.ext ?_ rfl
    simp only
    conv_rhs => rw [hz]
    funext i
    simp [Cube.iota, embSite, dsp, rmv]


/-- **Step 1.** The `ℓ²` bound of `B3_complete` over `plaqsY (Ball 1 c0)` for every `c0`, with `Q ≤ (p/4)²`, gives the
pointwise bound `|L_u(x♭)| ≤ p/4`. (This is the only place where `p ≥ Q₁ p′` is used.) -/
theorem Hpt_of_B3 (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N)
    (hd : ∀ i, N ∣ n' i) (g : ℝ) (v : Conf n' G) (xf : Link n' → Lg.𝔤) {Q p : ℝ} (hp : 0 ≤ p)
    (hQ : Q ≤ (p / 4) ^ 2)
    (hB3 : ∀ c0 : Cube.CS n' N,
      ∑ u ∈ Cube.plaqsY N (Ball N 1 c0), ‖Ext.Lc Lg g v xf u.1 u.2‖ ^ 2 ≤ Q) :
    ∀ z I, ‖Ext.Lc Lg g v xf z I‖ ≤ p / 4 := by
  intro z I
  have h1 : ‖Ext.Lc Lg g v xf z I‖ ^ 2 ≤ ∑ u ∈ Cube.plaqsY N (Ball N 1 (csS (n := cn n' N) N z)),
      ‖Ext.Lc Lg g v xf u.1 u.2‖ ^ 2 :=
    Finset.single_le_sum (f := fun u : Site n' × Fin 3 => ‖Ext.Lc Lg g v xf u.1 u.2‖ ^ 2)
      (fun _ _ => by positivity) (plaqsY_ball hN hd 1 (z, I))
  have h2 := (h1.trans (hB3 _)).trans hQ
  have := abs_le_of_sq_le_sq' h2 (by positivity)
  exact this.2

end Blk
end Lat3
end UVLean
