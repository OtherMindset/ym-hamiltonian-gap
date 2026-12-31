/- Reply 32, step 1: the lift of a coarse cube to the fine box, and its gauge covariance. No `sorry`. -/
import LongTable.S12n3
import LongTable.S12i1
import LongTable.S8b2

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Cube7

variable {G : Type} [Group G]

/-- the fine cube configuration of a coarse cube configuration `Lc` (all fine links trivial except the crossing ones):
`(liftC N Lc)(a,b,c,μ) = Lc(⌊a/N⌋,⌊b/N⌋,⌊c/N⌋,μ)` if the coordinate `μ` of `(a,b,c)` is `N-1 mod N`, else `1` -/
def liftC (N : ℕ) (Lc : LF G) : LF G := fun a b c μ =>
  if (![a, b, c] μ) % N + 1 = N then Lc (a / N) (b / N) (c / N) μ else 1

theorem succ_div_cross (N a : ℕ) (hN : 2 ≤ N) :
    (a + 1) / N = a / N + (if a % N + 1 = N then 1 else 0) := by
  rw [Nat.succ_div]
  have hlt : a % N < N := Nat.mod_lt _ (by omega)
  by_cases h : a % N + 1 = N
  · have : N ∣ a + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < N), h, Nat.mod_self]
    simp [this, h]
  · have : ¬ N ∣ a + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < N)]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [this, h]

theorem liftC_gt (N : ℕ) (hN : 2 ≤ N) (k : ℕ → ℕ → ℕ → G) (Lc : LF G) :
    liftC N (gt k Lc) = gt (fun a b c => k (a / N) (b / N) (c / N)) (liftC N Lc) := by
  funext a b c μ
  have s := succ_div_cross N
  fin_cases μ
  · simp only [liftC, gt, Fin.zero_eta, Matrix.cons_val_zero]
    by_cases h : a % N + 1 = N
    · simp [h, s a hN]
    · simp [h, s a hN]
  · simp only [liftC, gt, Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons]
    by_cases h : b % N + 1 = N
    · simp [h, s b hN]
    · simp [h, s b hN]
  · simp only [liftC, gt]
    by_cases h : c % N + 1 = N
    · simp [h, s c hN]
    · simp [h, s c hN]

end Cube7

namespace Blk
open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]

/-- the fine cube configuration of `Ucfg N 1 V_c` around the cell `c` is the lift of the coarse cube configuration -/
theorem boxLF_Ucfg (hN : 2 ≤ N) (hd : ∀ i, N ∣ n' i) (hh : ∀ i, n' i = N * cn n' N i)
    (Vc : Conf (cn n' N) G) (c : Cube.CS n' N) :
    boxLF (Ucfg N (1 : Link n' → G) Vc) (cellRoot N c) = liftC N (boxLF Vc c) := by
  funext a b c' μ
  have hN0 : 0 < N := by omega
  set p : ZP := fun i => ((![a, b, c'] i : ℕ) : ℤ) with hp
  have hz : Cube7.csite (cellRoot N c) (a, b, c') = cellRoot N c + dsp n' p := by
    funext i
    simp only [Cube7.csite, Pi.add_apply, dsp, hp]
    fin_cases i <;> simp
  unfold boxLF liftC
  rw [hz, Ucfg_one]
  have hrm : ((rm N (cellRoot N c + dsp n' p) μ : ℕ) : ℤ) = p μ % N := rm_chart N hN0 hd c p μ
  have hcond : (rm N (cellRoot N c + dsp n' p) μ + 1 = N) ↔ ((![a, b, c'] μ) % N + 1 = N) := by
    have : (rm N (cellRoot N c + dsp n' p) μ : ℕ) = (![a, b, c'] μ) % N := by
      have h2 : ((rm N (cellRoot N c + dsp n' p) μ : ℕ) : ℤ) = (((![a, b, c'] μ) % N : ℕ) : ℤ) := by
        rw [hrm, hp]; simp [Int.natCast_mod]
      exact_mod_cast h2
    rw [this]
  by_cases h : (![a, b, c'] μ) % N + 1 = N
  · rw [if_pos (hcond.2 h), if_pos h]
    simp only [cl, csite]
    refine congrArg Vc (Prod.ext ?_ rfl)
    funext j
    show csS (n := cn n' N) N (cellRoot N c + dsp n' p) j = _
    rw [csS_chart N hN0 hd c p j]
    simp only [hp, Cube7.csite]
    have hq : ∀ (x : ℕ) (M : ℕ), ((((x : ℤ) / (N : ℤ) : ℤ)) : ZMod M) = ((x / N : ℕ) : ZMod M) := by
      intro x M; rw [← Int.natCast_div, Int.cast_natCast]
    fin_cases j <;> simp [hq]
  · rw [if_neg (fun h' => h (hcond.1 h')), if_neg h]


section lift
variable (Lg : LieData G) [T2Space G] [SecondCountableTopology G]

/-- `hsmall` from `box_gauge`: plaquettes of `V` within `s` of `1` on the box of width `W` ⇒ `V̂` is `2Ws`-small
(links outside the box are `1`) -/
theorem Small_Vhat (E : LieEst Lg) {n n₀ : Tor} [∀ i, NeZero (n i)] [∀ i, NeZero (n₀ i)] (V : Conf n G)
    (o : Site n) (W : ℕ) (hW : ∀ i, W < n i) (hW₀ : ∀ i, W < n₀ i) (s : ℝ) (hs0 : 0 ≤ s)
    (h12 : ∀ a b c, a < W → b < W → c ≤ W → Lg.dist1 (hol V (Cube7.csite o (a, b, c)) 0) ≤ s)
    (h13 : ∀ a b c, a < W → b ≤ W → c < W → Lg.dist1 (hol V (Cube7.csite o (a, b, c)) 1) ≤ s)
    (h23 : ∀ a b c, a ≤ W → b < W → c < W → Lg.dist1 (hol V (Cube7.csite o (a, b, c)) 2) ≤ s)
    (ob₀ : Site n₀) :
    Small Lg (2 * W * s) (Vhat (boxLF V o) W ob₀) := by
  have hbg := Cube7.box_gauge Lg E V o W hW s hs0 h12 h13 h23
  have hne : 0 ≤ 2 * (W : ℝ) * s := by positivity
  intro l
  by_cases hx : ∃ u : Pos, u.1 ≤ W ∧ u.2.1 ≤ W ∧ u.2.2 ≤ W ∧ Cube7.csite ob₀ u = l.1
  · obtain ⟨u, hu1, hu2, hu3, hu⟩ := hx
    by_cases hok : okLink W u l.2
    · have e := gact_kbox_eq_Vhat V o W hW hW₀ ob₀ u l.2 ⟨hu1, hu2, hu3⟩ hok
      have : l = (Cube7.csite ob₀ u, l.2) := by ext <;> simp [hu]
      rw [this, ← e]; exact hbg u l.2 hok
    · have hv : Vhat (boxLF V o) W ob₀ l = 1 := by
        unfold Vhat
        have hx' : ∃ u : Pos, u.1 ≤ W ∧ u.2.1 ≤ W ∧ u.2.2 ≤ W ∧ Cube7.csite ob₀ u = l.1 := ⟨u, hu1, hu2, hu3, hu⟩
        rw [dif_pos hx']
        have hs := Classical.choose_spec hx'
        have ee : Classical.choose hx' = u :=
          csite_inj ob₀ W hW₀ ⟨hs.1, hs.2.1, hs.2.2.1⟩ ⟨hu1, hu2, hu3⟩ (hs.2.2.2.trans hu.symm)
        rw [ee, if_neg hok]
      rw [hv, Lg.dist1_one]; exact hne
  · have hv : Vhat (boxLF V o) W ob₀ l = 1 := by unfold Vhat; rw [dif_neg hx]
    rw [hv, Lg.dist1_one]; exact hne

end lift
end Blk
end Lat3
end UVLean
