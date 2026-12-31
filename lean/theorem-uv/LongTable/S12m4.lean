/- Reply 30: gauge transport of the package `Pkg`, of `x^{(c)}`, `x^♭`; box matching of `V^k` and `V̂`.  No `sorry`. -/
import LongTable.S12m3
import LongTable.S12l4

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G) {n' : Tor} [∀ i, NeZero (n' i)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (g : ℝ) (N r : ℕ) [∀ i, NeZero (n' i / N)]

theorem Pkg_gauge (U : Conf n' G) (k : Site n' → G) (P : Pkg Lg R m g N r U) : Pkg Lg R m g N r (gact k U) := by
  refine ⟨fun lab hl c y hy hne => hcoer_gauge Lg R m U N _ k (P.coer lab hl c) y hy hne, ?_, fun c => ?_⟩
  · obtain ⟨Cz, hCz, hP, hCo⟩ := P.cz
    exact ⟨Cz, hCz, hP_gauge Lg R m U k hP, hCoer_gauge Lg R m U N k hCo⟩
  · obtain ⟨x, hx⟩ := P.ex c
    exact ⟨Ext.xg Lg k x, DirStat_gauge Lg R m g U N _ k x hx⟩

theorem xloc_free (U : Conf n' G) (c : Cube.CS n' N) (l : Link n') (hl : ¬ isFree N l) :
    xloc Lg R m g U N r c l = 0 := by
  unfold xloc
  split_ifs with h
  · exact (Classical.choose_spec h).1.1 l hl
  · rfl

theorem xfl_free (U : Conf n' G) (l : Link n') (hl : ¬ isFree N l) : xfl Lg R m g U N r l = 0 := by
  unfold xfl; exact xloc_free Lg R m g N r U _ l hl

theorem xloc_gauge (U : Conf n' G) (k : Site n' → G) (P : Pkg Lg R m g N r U) (c : Cube.CS n' N) :
    xloc Lg R m g (gact k U) N r c = Ext.xg Lg k (xloc Lg R m g U N r c) := by
  have e := P.ex c
  have s : DirStat Lg R m g U N (Ball N r c) (xloc Lg R m g U N r c) := by
    unfold xloc; rw [dif_pos e]; exact Classical.choose_spec e
  have s' := DirStat_gauge Lg R m g U N _ k _ s
  have P' := Pkg_gauge Lg R m g N r U k P
  have e' := P'.ex c
  have s2 : DirStat Lg R m g (gact k U) N (Ball N r c) (xloc Lg R m g (gact k U) N r c) := by
    unfold xloc; rw [dif_pos e']; exact Classical.choose_spec e'
  obtain ⟨Cz, hCz, -, hCo⟩ := P'.cz
  exact DirStat_unique Lg R m g (gact k U) N _ (hcoerS_of_cz Lg R m _ N _ hCz hCo) _ _ s2 s'

theorem xfl_gauge (U : Conf n' G) (k : Site n' → G) (P : Pkg Lg R m g N r U) :
    xfl Lg R m g (gact k U) N r = Ext.xg Lg k (xfl Lg R m g U N r) := by
  funext l
  unfold xfl
  rw [xloc_gauge Lg R m g N r U k P]
  rfl

end Blk
end Lat3
end UVLean
