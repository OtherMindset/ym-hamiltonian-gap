/- Reply 33, `inst`, small layer (part 1): from smallness of the coarse plaquettes, `Pkg` for `Ucfg N 1 V_c`.
No `sorry`. -/
import LongTable.S12p6
import LongTable.S11r8
import LongTable.S10g4
import LongTable.S11j1

open scoped Classical
open MeasureTheory Module UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)

/-- the fine plaquettes of `Ucfg N 1 V_c` are plaquettes of `V_c` or `1` -/
theorem fine_plaq_small {n n' : Tor} [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (Vc : Conf n G) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s) :
    ∀ z I, Lg.dist1 (hol (Ucfg N (1 : Link n' → G) Vc) z I) ≤ s := by
  intro z I
  rw [hol_Ucfg_one N hN h hn Vc z I]
  split_ifs
  · exact hs _ _
  · rw [Lg.dist1_one]; exact hs0

/-- link smallness gives plaquette smallness: `dist1(hol) ≤ 4 s0` -/
theorem plaq_of_links (E : LieEst Lg) {n : Tor} (V : Conf n G) (s0 : ℝ) (hV : ∀ l, Lg.dist1 (V l) ≤ s0) :
    ∀ z I, Lg.dist1 (hol V z I) ≤ 4 * s0 := by
  intro z I
  unfold hol
  simp only
  have a := hV (z, (planeDirs I).1)
  have b := hV (shift (planeDirs I).1 z, (planeDirs I).2)
  have c := hV (shift (planeDirs I).2 z, (planeDirs I).1)
  have d := hV (z, (planeDirs I).2)
  have c' : Lg.dist1 (V (shift (planeDirs I).2 z, (planeDirs I).1))⁻¹ ≤ s0 := by rw [Lg.dist1_inv]; exact c
  have d' : Lg.dist1 (V (z, (planeDirs I).2))⁻¹ ≤ s0 := by rw [Lg.dist1_inv]; exact d
  calc _ ≤ Lg.dist1 (V (z, (planeDirs I).1) * V (shift (planeDirs I).1 z, (planeDirs I).2) *
        (V (shift (planeDirs I).2 z, (planeDirs I).1))⁻¹) + Lg.dist1 (V (z, (planeDirs I).2))⁻¹ := E.dist_mul _ _
    _ ≤ (Lg.dist1 (V (z, (planeDirs I).1) * V (shift (planeDirs I).1 z, (planeDirs I).2)) +
        Lg.dist1 (V (shift (planeDirs I).2 z, (planeDirs I).1))⁻¹) + Lg.dist1 (V (z, (planeDirs I).2))⁻¹ := by
          gcongr; exact E.dist_mul _ _
    _ ≤ ((Lg.dist1 (V (z, (planeDirs I).1)) + Lg.dist1 (V (shift (planeDirs I).1 z, (planeDirs I).2))) +
        Lg.dist1 (V (shift (planeDirs I).2 z, (planeDirs I).1))⁻¹) + Lg.dist1 (V (z, (planeDirs I).2))⁻¹ := by
          gcongr; exact E.dist_mul _ _
    _ ≤ 4 * s0 := by linarith


/-- **`Num`, small layer, part 1**: the real constants and inequalities that coercivity (A6) needs, for plaquettes
within `s` of `1`.  Nothing here is proved satisfiable. -/
structure NumS (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (N : ℕ) (s : ℝ) where
  κ : ℝ
  hκ : 0 < κ
  W : ℕ
  hm : KernelOK κ R m
  hW1 : 1 ≤ W
  hW : 24 * κ ^ 2 * R * Cov.cR R ≤ W
  hs0 : 0 ≤ s
  /-- A6 lower half: `144 (8πρ)² N⁷ (N+1)³ (2 C s)² ≤ 1` -/
  hsmall : 144 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (E.C * (2 * s)) ^ 2 ≤ 1
  /-- A6 upper half: `6 R W C s ≤ (8 κ² c_R)⁻¹` -/
  hs' : 6 * R * W * E.C * s ≤ (8 * κ ^ 2 * Cov.cR R)⁻¹

/-- accessors, so that `Ns.E`, `Ns.E3`, `Ns.hρ` keep their meaning: `E`, `E3`, `hρ` are now parameters -/
abbrev NumS.E {Lg : LieData G} {E : LieEst Lg} {E3 : LieEst3 Lg} {hρ : 1 ≤ Lg.ρ} {R : ℕ} {m : Fin 3 → Fin 3 → ZP → ℝ}
    {N : ℕ} {s : ℝ} (_ : NumS Lg E E3 hρ R m N s) : LieEst Lg := E
abbrev NumS.E3 {Lg : LieData G} {E : LieEst Lg} {E3 : LieEst3 Lg} {hρ : 1 ≤ Lg.ρ} {R : ℕ} {m : Fin 3 → Fin 3 → ZP → ℝ}
    {N : ℕ} {s : ℝ} (_ : NumS Lg E E3 hρ R m N s) : LieEst3 Lg := E3
theorem NumS.hρ {Lg : LieData G} {E : LieEst Lg} {E3 : LieEst3 Lg} {hρ : 1 ≤ Lg.ρ} {R : ℕ} {m : Fin 3 → Fin 3 → ZP → ℝ}
    {N : ℕ} {s : ℝ} (_ : NumS Lg E E3 hρ R m N s) : 1 ≤ Lg.ρ := hρ

variable {E : LieEst Lg} {E3 : LieEst3 Lg} {hρ : 1 ≤ Lg.ρ}

/-- the coercivity constant `C_z = 36 (8πρ)² N⁷ (N+1)³ (4κ/3)` -/
noncomputable def CzOf (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (N : ℕ) (s : ℝ) (Ns : NumS Lg E E3 hρ R m N s) : ℝ :=
  36 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (4 * Ns.κ / 3)

theorem CzOf_pos (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (N : ℕ) (hN : 0 < N) (s : ℝ) (Ns : NumS Lg E E3 hρ R m N s) :
    0 < CzOf Lg R m N s Ns := by
  have : 0 < Lg.ρ := lt_of_lt_of_le one_pos Ns.hρ
  have : (0 : ℝ) < N := by exact_mod_cast hN
  have := Ns.hκ
  unfold CzOf; positivity

section pkg
variable {n n' : Tor} [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]
variable (R : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (s : ℝ) (Ns : NumS Lg E E3 hρ R m N s)

theorem Hb_nonneg_Ucfg (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (hnW : ∀ i, Ns.W + R + 1 ≤ n' i) (Vc : Conf n G) (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s) (y : Link n' → Lg.𝔤) :
    0 ≤ Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc) y y := by
  have hpl := fine_plaq_small Lg N hN h hn Vc s Ns.hs0 hs
  have hP := (Ext.A6_pos Lg R m (Ucfg N (1 : Link n' → G) Vc) Ns.E Ns.κ Ns.W Ns.hm Ns.hW1 Ns.hW hnW s Ns.hs0 Ns.hs'
    hpl (Ext.L0 Lg (Ucfg N (1 : Link n' → G) Vc) y)).1
  have : Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc) y y =
      Ext.qb Lg R m (Ext.T0 Lg (Ucfg N (1 : Link n' → G) Vc)) (Ext.L0 Lg (Ucfg N (1 : Link n' → G) Vc) y)
        (Ext.L0 Lg (Ucfg N (1 : Link n' → G) Vc) y) := by
    unfold Ext.Hb; ring
  rw [this]
  have h0 : 0 ≤ 3 / (4 * Ns.κ) * Cov.sq (Ext.L0 Lg (Ucfg N (1 : Link n' → G) Vc) y) := by
    have := Ns.hκ
    exact mul_nonneg (by positivity) (Cov.sq_nonneg' _)
  exact h0.trans hP

theorem Hb_cz_Ucfg (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (hn2 : ∀ i, 2 ≤ n i)
    (hnW : ∀ i, Ns.W + R + 1 ≤ n' i) (Vc : Conf n G) (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s)
    (x : Link n' → Lg.𝔤) (hx : ∀ l, ¬ isFree N l → x l = 0) :
    ∑ l : Link n', ‖x l‖ ^ 2 ≤ CzOf Lg R m N s Ns * Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc) x x :=
  Hb_coer_quant Lg Ns.E Ns.E3 Ns.hρ N hN h hn hn2 Vc s Ns.hs0 hs Ns.hsmall Ns.κ Ns.hκ R Ns.W m Ns.hm Ns.hW1 Ns.hW hnW
    s Ns.hs0 Ns.hs' (fine_plaq_small Lg N hN h hn Vc s Ns.hs0 hs) x hx

/-- **`Pkg` for `Ucfg N 1 V_c`** from the plaquette bound. -/
theorem Pkg_Ucfg (g : ℝ) (r : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (hn2 : ∀ i, 2 ≤ n i)
    (hnW : ∀ i, Ns.W + R + 1 ≤ n' i) (Vc : Conf n G) (hs : ∀ z I, Lg.dist1 (hol Vc z I) ≤ s) :
    Pkg Lg R m g N r (Ucfg N (1 : Link n' → G) Vc) := by
  have hCz := CzOf_pos Lg R m N hN s Ns
  have hcz := Hb_cz_Ucfg Lg N R m s Ns hN h hn hn2 hnW Vc hs
  have hnn := Hb_nonneg_Ucfg Lg N R m s Ns hN h hn hnW Vc hs
  have coerS : ∀ (S : Finset (Cube.CS n' N)) y, XSL Lg N S y → y ≠ 0 →
      0 < Ext.Hb Lg R m (Ucfg N (1 : Link n' → G) Vc) y y := by
    intro S y hy hne
    have h1 := hcz y hy.1
    have h2 : 0 < ∑ l : Link n', ‖y l‖ ^ 2 := by
      obtain ⟨l, hl⟩ : ∃ l, y l ≠ 0 := by
        by_contra hcon; push_neg at hcon; exact hne (funext hcon)
      exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun l => ‖y l‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ l))
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hCz.le hneg
    linarith
  exact ⟨fun lab _ c y hy hne => coerS _ y hy hne, ⟨CzOf Lg R m N s Ns, hCz, hnn, hcz⟩,
    fun c => DirStat_exists Lg R m g _ N (Ball N r c) (fun y hy hne => coerS _ y hy hne)⟩

end pkg

end Blk
end Lat3
end UVLean
