/- Reply 25, job C3 (part 7): `|Hb(𝔅ζ,𝔅ζ) − Σ a_c| ≤ δ₀ Σ a_c` with the decay of `E_cζ − ζ`, the L² bound of `E_c`
and the coercivity as visible hypotheses. No `sorry`. -/
import LongTable.S11r8

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
  (lab : Cube.CS n' N → ℝ) (r : ℕ)

theorem ownVec_idem (c : Cube.CS n' N) (ζ : Link n' → Lg.𝔤) :
    ownVec Lg N lab c (ownVec Lg N lab c ζ) = ownVec Lg N lab c ζ := by
  funext l; by_cases h : Own N lab c l <;> simp [ownVec, h]

theorem Ec_ownVec (c : Cube.CS n' N) (ζ : Link n' → Lg.𝔤) :
    Ec Lg R m U N lab r c (ownVec Lg N lab c ζ) = Ec Lg R m U N lab r c ζ := by
  unfold Ec; rw [ownVec_idem]

theorem Hb_sum_right {ι : Type} (s : Finset ι) (x : Link n' → Lg.𝔤) (f : ι → Link n' → Lg.𝔤) :
    Ext.Hb Lg R m U x (∑ i ∈ s, f i) = ∑ i ∈ s, Ext.Hb Lg R m U x (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Ext.Hb_zero_right Lg R m U x
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Ext.Hb_add_right Lg R m U, ih]

theorem Hb_sum_both {ι : Type} [Fintype ι] (f : ι → Link n' → Lg.𝔤) :
    Ext.Hb Lg R m U (∑ i, f i) (∑ i, f i) = ∑ i, ∑ j, Ext.Hb Lg R m U (f i) (f j) := by
  rw [Hb_sum_right Lg R m U Finset.univ (∑ i, f i) f]
  have : ∀ j, Ext.Hb Lg R m U (∑ i, f i) (f j) = ∑ i, Ext.Hb Lg R m U (f i) (f j) := fun j => by
    rw [Ext.Hb_symm Lg R m U, Hb_sum_right Lg R m U Finset.univ]
    exact Finset.sum_congr rfl fun i _ => Ext.Hb_symm Lg R m U _ _
  simp only [this]
  exact Finset.sum_comm

variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)

theorem extZ_Bmap (ζ : Fr N n' → Lg.𝔤) :
    extZ Lg N (Bmap Lg R m U N lab r hcoer ζ) = ∑ c, Ec Lg R m U N lab r c (extZ Lg N ζ) := by
  funext l
  by_cases h : isFree N l
  · simp [extZ, Bmap, restrF, EcL, h, Finset.sum_apply]
  · have : ∑ c, Ec Lg R m U N lab r c (extZ Lg N ζ) l = 0 :=
      Finset.sum_eq_zero fun c _ => Ec_nonfree Lg R m U N lab r hcoer c _ l h
    simp [extZ, h]
    exact this.symm

include hcoer

/-- a mixed term, `c` earlier than `c'` -/
theorem mix_bound (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hRN : R + 2 ≤ N)
    (hn2 : ∀ i, R + 2 ≤ n' i / 2) (hbig : ∀ i, 2 * ((r + 1) * N) ≤ n' i) (hr : 4 ≤ r)
    (hP : ∀ y, 0 ≤ Ext.Hb Lg R m U y y) (Cup : ℝ) (hC : 0 ≤ Cup)
    (hUp : ∀ y, Ext.Hb Lg R m U y y ≤ Cup * ∑ l, ‖y l‖ ^ 2)
    (K ε₀ : ℝ) (hK0 : 0 ≤ K) (hε₀ : 0 ≤ ε₀)
    (hK : ∀ c ζ, ownVec Lg N lab c ζ = ζ → ∑ l, ‖Ec Lg R m U N lab r c ζ l‖ ^ 2 ≤ K * ∑ l, ‖ζ l‖ ^ 2)
    (hdec : ∀ c ζ, ownVec Lg N lab c ζ = ζ → ∀ l : Link n', N * (r - 1) ≤ Cube.dst l.1 (cellRoot N c) →
      ‖(Ec Lg R m U N lab r c ζ - ζ) l‖ ≤ ε₀ * Real.sqrt (∑ l, ‖ζ l‖ ^ 2))
    (c c' : Cube.CS n' N) (hlt : lab c < lab c') (ζ : Link n' → Lg.𝔤) :
    |Ext.Hb Lg R m U (Ec Lg R m U N lab r c ζ) (Ec Lg R m U N lab r c' ζ)| ≤
      (ε₀ * Real.sqrt (3 * (2 * ((r + 2) * N) + 1) ^ 3) * Cup * Real.sqrt K) *
        Real.sqrt (∑ l, ‖ownVec Lg N lab c ζ l‖ ^ 2) * Real.sqrt (∑ l, ‖ownVec Lg N lab c' ζ l‖ ^ 2) := by
  have hb := cross_bound Lg R m U N lab r hcoer hN hd hRN hn2 hbig hr hP Cup hC hUp c c' hlt
    (ownVec Lg N lab c ζ) (ownVec Lg N lab c' ζ) K (ε₀ * Real.sqrt (∑ l, ‖ownVec Lg N lab c ζ l‖ ^ 2))
    (by positivity)
    (hK c' _ (ownVec_idem Lg N lab c' ζ))
    (fun l hl => by
      rw [ownVec_idem]
      exact hdec c _ (ownVec_idem Lg N lab c ζ) l hl)
  rw [Ec_ownVec Lg R m U N lab r, Ec_ownVec Lg R m U N lab r, Real.sqrt_mul hK0] at hb
  refine hb.trans (le_of_eq ?_)
  ring

end Blk
end Lat3
end UVLean
