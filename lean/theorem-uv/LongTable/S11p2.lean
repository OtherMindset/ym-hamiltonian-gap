/- Reply 25, job C1/C2 (structure): owners, `S_c`, the maps `E_c`, and their triangularity. No `sorry`. -/
import LongTable.S11p1

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]

/-- every link lies in some closed cell -/
theorem cell_exists (N : ℕ) [∀ i, NeZero (n' i / N)] (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (l : Link n') :
    ∃ c : Cube.CS n' N, linkInClosedCell N c l := by
  have hlt : ∀ i, (l.1 i).val / N < n' i / N := fun i =>
    Nat.div_lt_div_of_lt_of_dvd (hd i) (ZMod.val_lt _)
  refine ⟨fun i => (((l.1 i).val / N : ℕ) : ZMod (n' i / N)), fun i => (l.1 i).val % N, ?_, ?_⟩
  · intro i
    have := Nat.mod_lt (l.1 i).val hN
    show (l.1 i).val % N + (if i = l.2 then 1 else 0) ≤ N
    split_ifs <;> omega
  · intro i
    rw [ZMod.val_natCast_of_lt (hlt i), Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- `c` is the earliest closed cell containing the link `l` -/
def Own (N : ℕ) (lab : Cube.CS n' N → ℝ) (c : Cube.CS n' N) (l : Link n') : Prop :=
  isFree N l ∧ linkInClosedCell N c l ∧ ∀ c', linkInClosedCell N c' l → lab c ≤ lab c'

theorem own_unique (N : ℕ) (lab : Cube.CS n' N → ℝ) (hlab : Function.Injective lab) {c c' : Cube.CS n' N}
    {l : Link n'} (h : Own N lab c l) (h' : Own N lab c' l) : c = c' :=
  hlab (le_antisymm (h.2.2 c' h'.2.1) (h'.2.2 c h.2.1))

/-- `S_c = {c' ∈ B_r(c) : c' later than c}` -/
noncomputable def Sc (N : ℕ) [∀ i, NeZero (n' i / N)] (lab : Cube.CS n' N → ℝ) (r : ℕ) (c : Cube.CS n' N) :
    Finset (Cube.CS n' N) :=
  (Ball N r c).filter fun c' => lab c < lab c'

/-- `ζ` restricted to `own(c)` -/
noncomputable def ownVec (N : ℕ) (lab : Cube.CS n' N → ℝ) (c : Cube.CS n' N) (ζ : Link n' → Lg.𝔤) :
    Link n' → Lg.𝔤 := fun l => if Own N lab c l then ζ l else 0

/-- the map `E_c` -/
noncomputable def Ec (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
    (lab : Cube.CS n' N → ℝ) (r : ℕ) (c : Cube.CS n' N) (ζ : Link n' → Lg.𝔤) : Link n' → Lg.𝔤 :=
  ownVec Lg N lab c ζ + Classical.epsilon (Estat Lg R m U N (Sc N lab r c) (ownVec Lg N lab c ζ))

theorem Ec_stat (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
    (lab : Cube.CS n' N → ℝ) (r : ℕ) (c : Cube.CS n' N)
    (hcoer : ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y) (ζ : Link n' → Lg.𝔤) :
    Estat Lg R m U N (Sc N lab r c) (ownVec Lg N lab c ζ)
      (Ec Lg R m U N lab r c ζ - ownVec Lg N lab c ζ) := by
  have := Classical.epsilon_spec (Estat_exists Lg R m U N (Sc N lab r c) hcoer (ownVec Lg N lab c ζ))
  simpa [Ec] using this

/-- `(E_c ζ)_l = ζ_l` on `own(c)` -/
theorem Ec_own (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
    (lab : Cube.CS n' N → ℝ) (r : ℕ) (c : Cube.CS n' N)
    (hcoer : ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y) (ζ : Link n' → Lg.𝔤)
    (l : Link n') (hl : Own N lab c l) : Ec Lg R m U N lab r c ζ l = ζ l := by
  have h := (Ec_stat Lg R m U N lab r c hcoer ζ).1.2 c (by
    simp [Sc, mem_Ball]) l hl.2.1
  have : Ec Lg R m U N lab r c ζ l = ownVec Lg N lab c ζ l + (Ec Lg R m U N lab r c ζ - ownVec Lg N lab c ζ) l := by
    simp
  rw [this, h, add_zero]; simp [ownVec, hl]

/-- `(E_c ζ)_l = 0` on `own(c')` for `c'` earlier than `c` -/
theorem Ec_earlier (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (U : Conf n' G) (N : ℕ) [∀ i, NeZero (n' i / N)]
    (lab : Cube.CS n' N → ℝ) (hlab : Function.Injective lab) (r : ℕ) (c c' : Cube.CS n' N)
    (hcoer : ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y) (ζ : Link n' → Lg.𝔤)
    (l : Link n') (hl : Own N lab c' l) (hlt : lab c' < lab c) : Ec Lg R m U N lab r c ζ l = 0 := by
  have hnot : ¬ Own N lab c l := fun h => by
    have := own_unique N lab hlab h hl; subst this; exact lt_irrefl _ hlt
  have h := (Ec_stat Lg R m U N lab r c hcoer ζ).1.2 c' (by
    simp only [Sc, Finset.mem_filter, mem_Ball]; intro h; exact absurd h.2 (not_lt.2 hlt.le)) l hl.2.1
  have : Ec Lg R m U N lab r c ζ l = ownVec Lg N lab c ζ l + (Ec Lg R m U N lab r c ζ - ownVec Lg N lab c ζ) l := by
    simp
  rw [this, h, add_zero]; simp [ownVec, hnot]

end Blk
end Lat3
end UVLean
