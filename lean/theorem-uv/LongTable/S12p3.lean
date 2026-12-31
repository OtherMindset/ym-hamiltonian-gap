/- Reply 33: outer-chart matching of `Ucfg N 1 (V_c^k)` and `Ucfg N 1 V̂_c` on the fine chart `[0, N(2ϱ+1)]³`.
No `sorry`. -/
import LongTable.S12p1
import LongTable.S12p2
import LongTable.S12m5
import LongTable.S12m6
import LongTable.S10a6

open scoped Classical
open MeasureTheory UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : LieData G)
variable {n : Tor} [∀ i, NeZero (n i)] (N : ℕ) [NeZero N] [∀ i, NeZero (n i / N)]
set_option maxHeartbeats 1600000

theorem Acell_compK (R r k0 ϱ : ℕ) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
    (hjf : ∀ h X, jf (Lg.Ad h X) = jf X) (ω : (CubeLink R → G) → ℝ)
    (hω : ∀ (h : (Fin 3 → ℕ) → G) c, ω (gactC h c) = ω c) (g s0 : ℝ)
    (hf : SmallFamK Lg R m g N r (tor0 N ϱ) s0) (hRN4 : 4 * R + 4 ≤ N) (hϱ : k0 * (2 * r + 4) + 3 * r + 12 ≤ ϱ)
    (hd : ∀ i, N ∣ n i) (hs : ∀ j, 2 * ϱ + 3 ≤ n j / N) (Vc : Conf (cn n N) G) (PV : Pkg Lg R m g N r (Ucfg N (1 : Link n → G) Vc))
    (o_out : Cube.CS n N)
    (hsm : Small Lg s0 (Vhat (boxLF Vc o_out) (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N))))
    (σ₁ : Cube.CS n N ≃ Fin (Fintype.card (Cube.CS n N)))
    (σ₀ : Cube.CS (tor0 N ϱ) N ≃ Fin (Fintype.card (Cube.CS (tor0 N ϱ) N)))
    (hlm : LabMatch N (2 * ϱ - 2 * r - 5) (cellAt N o_out (fun _ => ((r + 3 : ℕ) : ℤ)))
      (cellAt N (0 : Cube.CS (tor0 N ϱ) N) (fun _ => ((r + 3 : ℕ) : ℤ))) (labσ N σ₁) (labσ N σ₀)) :
    Acell Lg N R m (Ucfg N (1 : Link n → G) Vc) (labσ N σ₁) r (PV.coer _ (labσ_inj N σ₁)) (Nat.pos_of_ne_zero (NeZero.ne N)) hd
        (labσ_inj N σ₁) jf ω g (xfl Lg R m g (Ucfg N (1 : Link n → G) Vc) N r) σ₁ k0 (cellAt N o_out (fun _ => (ϱ : ℤ))) =
      Acell Lg N R m (Ucfg N (1 : Link (tor0 N ϱ) → G) (Vhat (boxLF Vc o_out) (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N))))
        (labσ N σ₀) r
        ((hf _ hsm).coer _ (labσ_inj N σ₀)) (Nat.pos_of_ne_zero (NeZero.ne N)) (tor0_dvd N ϱ) (labσ_inj N σ₀)
        jf ω g (xfl Lg R m g (Ucfg N (1 : Link (tor0 N ϱ) → G) (Vhat (boxLF Vc o_out) (2 * ϱ + 1) (0 : Site (cn (tor0 N ϱ) N)))) N r)
        σ₀ k0 (cen N ϱ) := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set V : Conf n G := Ucfg N (1 : Link n → G) Vc with hV
  set Wo := 2 * ϱ + 1 with hWo
  set kc := kbox Vc o_out Wo with hkcd
  set kk : Site n → G := fun z => kc (csS (n := cn n N) N z) with hkk
  set U2 : Conf (tor0 N ϱ) G := Ucfg N (1 : Link (tor0 N ϱ) → G) (Vhat (boxLF Vc o_out) Wo (0 : Site (cn (tor0 N ϱ) N))) with hU2
  have hhn : ∀ i, n i = N * cn n N i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hh0 : ∀ i, N * (2 * ϱ + 6) = N * cn (tor0 N ϱ) N i := fun i => by
    show _ = N * (tor0 N ϱ i / N); rw [tor0_div]
  have chO : ChartOK R Wo N hNpos n (tor0 N ϱ) :=
    ⟨hd, tor0_dvd N ϱ, fun j => by have := hs j; omega, fun j => by rw [tor0_div]; omega, by omega⟩
  have P2 : Pkg Lg R m g N r U2 := hf _ hsm
  have hgk : gact kk V = Ucfg N (1 : Link n → G) (gact kc Vc) :=
    (Ext.Ucfg_one_gauge N hNpos hhn (fun i => Nat.pos_of_ne_zero (NeZero.ne _)) kc Vc).symm
  have PV' : Pkg Lg R m g N r (gact kk V) := Pkg_gauge Lg R m g N r V kk PV
  -- outer matching
  have hUo : ∀ p μ, InCube ((N * Wo : ℕ) : ℤ) p μ →
      gact kk V (cellRoot N o_out + dsp n p, μ) = U2 (cellRoot N (0 : Cube.CS (tor0 N ϱ) N) + dsp (tor0 N ϱ) p, μ) := by
    intro p μ hp
    rw [hgk]
    exact hUoK N hNpos hd ϱ hs Vc o_out p μ hp
  -- inner chart
  have hϱ3 : r + 3 ≤ ϱ := by omega
  set s := r + 3 with hs_def
  set Wc := 2 * ϱ - 2 * r - 5 with hWc
  have hsWc : s + Wc + s = Wo := by omega
  set o₁ : Cube.CS n N := cellAt N o_out (fun _ => (s : ℤ)) with ho₁
  set o₂ : Cube.CS (tor0 N ϱ) N := cellAt N (0 : Cube.CS (tor0 N ϱ) N) (fun _ => (s : ℤ)) with ho₂
  have hr₁ : cellRoot N o₁ = cellRoot N o_out + dsp n (fun _ => (N : ℤ) * s) := by
    rw [ho₁, cellRoot_cellAt N hNpos hd o_out (fun _ => (s : ℤ))]
  have hr₂ : cellRoot N o₂ = dsp (tor0 N ϱ) (fun _ => (N : ℤ) * s) := by
    rw [ho₂, cellRoot_cellAt N hNpos (tor0_dvd N ϱ) _ (fun _ => (s : ℤ)), cellRoot_zero, zero_add]
  have hNs : (0 : ℤ) ≤ N * s := by positivity
  have hin : ∀ (p : ZP) (μ : Fin 3), InCube ((N * Wc : ℕ) : ℤ) p μ →
      InCube ((N * Wo : ℕ) : ℤ) ((fun _ => (N : ℤ) * s) + p) μ := by
    intro p μ hp
    have e : ((N * Wo : ℕ) : ℤ) = N * s + N * Wc + N * s := by
      rw [← hsWc]; push_cast; ring
    have e2 : ((N * Wc : ℕ) : ℤ) = N * Wc := by push_cast; ring
    refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
    · have := (hp.1 j).1; simp only [Pi.add_apply]; omega
    · have := (hp.1 j).2; simp only [Pi.add_apply]; omega
    · have := hp.2; simp only [Pi.add_apply]; omega
  have he1 : ∀ p : ZP, cellRoot N o₁ + dsp n p = cellRoot N o_out + dsp n ((fun _ => (N : ℤ) * s) + p) := fun p => by
    rw [hr₁, dsp_add', add_assoc]
  have he2 : ∀ p : ZP, cellRoot N o₂ + dsp (tor0 N ϱ) p =
      cellRoot N (0 : Cube.CS (tor0 N ϱ) N) + dsp (tor0 N ϱ) ((fun _ => (N : ℤ) * s) + p) := fun p => by
    rw [hr₂, cellRoot_zero, zero_add, dsp_add']
  have hUi : ∀ p μ, InCube ((N * Wc : ℕ) : ℤ) p μ →
      gact kk V (cellRoot N o₁ + dsp n p, μ) = U2 (cellRoot N o₂ + dsp (tor0 N ϱ) p, μ) := by
    intro p μ hp
    rw [he1, he2]
    exact hUo _ μ (hin p μ hp)
  have hxfi : Ext.MatchLink Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) (xfl Lg R m g (gact kk V) N r)
      (xfl Lg R m g U2 N r) := by
    intro p μ hp
    rw [he1, he2]
    have hNZ : (0 : ℤ) < N := by exact_mod_cast hNpos
    have hp' : ∀ j, ((r : ℤ) + 1) * N ≤ (N : ℤ) * s + p j ∧
        (N : ℤ) * s + p j < ((Wo : ℤ) - 1 - r) * N := by
      intro j
      have h1 := (hp.1 j).1
      have h2 := (hp.1 j).2
      have e2 : ((N * Wc : ℕ) : ℤ) = N * Wc := by push_cast; ring
      have hs3 : (s : ℤ) = r + 3 := by simp [hs_def]
      have hWo' : (Wo : ℤ) = s + Wc + s := by rw [← hsWc]; push_cast; ring
      constructor
      · nlinarith
      · nlinarith
    exact xfl_match Lg N R Wo r hNpos chO m g (gact kk V) U2 o_out (0 : Cube.CS (tor0 N ϱ) N) hUo PV' P2 _ μ hp'
  have hsW₁ : ∀ j, Wc + 2 ≤ n j / N := fun j => by have := hs j; omega
  have hsW₂ : ∀ j, Wc + 2 ≤ tor0 N ϱ j / N := fun j => by rw [tor0_div]; omega
  obtain ⟨Cz₁, hCz₁, hP₁, hCo₁⟩ := PV'.cz
  obtain ⟨Cz₂, hCz₂, hP₂, hCo₂⟩ := P2.cz
  let T : Tr (n₁ := n) (n₂ := tor0 N ϱ) Lg N R Wc r hNpos m jf ω g :=
    { ch := ⟨hd, tor0_dvd N ϱ, hsW₁, hsW₂, by omega⟩
      hRN4 := hRN4
      U₁ := gact kk V
      U₂ := U2
      o₁ := o₁
      o₂ := o₂
      hU := hUi
      lab₁ := labσ N σ₁
      lab₂ := labσ N σ₀
      hlm := hlm
      hl₁ := labσ_inj N σ₁
      hl₂ := labσ_inj N σ₀
      hr₁ := fun j => by have := hs j; omega
      hr₂ := fun j => by rw [tor0_div]; omega
      hcoer₁ := fun c y hy hne => PV'.coer _ (labσ_inj N σ₁) c y hy hne
      hcoer₂ := fun c y hy hne => P2.coer _ (labσ_inj N σ₀) c y hy hne
      xf₁ := xfl Lg R m g (gact kk V) N r
      xf₂ := xfl Lg R m g U2 N r
      hxf := hxfi
      hxf0₁ := fun l hl => xfl_free Lg R m g N r _ l hl
      hxf0₂ := fun l hl => xfl_free Lg R m g N r _ l hl
      h4₁ := fun j => by have := hs j; omega
      h4₂ := fun j => by rw [tor0_div]; omega
      h2₁ := fun j => by have := hs j; omega
      h2₂ := fun j => by rw [tor0_div]; omega
      Cz₁ := Cz₁
      Cz₂ := Cz₂
      hCz₁ := hCz₁
      hCz₂ := hCz₂
      hP₁ := hP₁
      hP₂ := hP₂
      hCoer₁ := hCo₁
      hCoer₂ := hCo₂ }
  obtain ⟨X, hXd⟩ : ∃ X, X = k0 * (2 * r + 4) := ⟨_, rfl⟩
  have hX : X + 3 * r + 12 ≤ ϱ := by rw [hXd]; exact hϱ
  have hkc : ∀ j, ((2 * r + 4 + k0 * (2 * r + 4) : ℕ) : ℤ) ≤ (fun _ : Fin 3 => ((ϱ : ℤ) - s)) j ∧
      (fun _ : Fin 3 => ((ϱ : ℤ) - s)) j + ((2 * r + 4 + k0 * (2 * r + 4) : ℕ) : ℤ) ≤ (Wc : ℤ) := by
    intro j
    rw [← hXd]
    have hs3 : (s : ℤ) = r + 3 := by simp [hs_def]
    have hWc3 : (Wc : ℤ) = 2 * ϱ - 2 * r - 5 := by rw [hWc]; omega
    push_cast
    constructor <;> omega
  have hcA := A_transfer Lg N T σ₁ σ₀ (fun c => rfl) (fun c => rfl) k0 (fun _ => ((ϱ : ℤ) - s)) hkc
  obtain ⟨Cz₀, hCz₀, hP₀, hCo₀⟩ := PV.cz
  have hgauge := Acell_gauge Lg R m V N (labσ N σ₁) r (fun c y hy hne => PV.coer _ (labσ_inj N σ₁) c y hy hne)
    hNpos hd (labσ_inj N σ₁) jf hjf ω hω g (xfl Lg R m g V N r) kk
    (fun c y hy hne => PV'.coer _ (labσ_inj N σ₁) c y hy hne) hCz₀ hCz₁ hP₀ hP₁ hCo₀ hCo₁ σ₁ k0
    (cellAt N o_out (fun _ => (ϱ : ℤ)))
  rw [← xfl_gauge Lg R m g N r V kk PV] at hgauge
  have hcen1 : cellAt N o_out (fun _ => (ϱ : ℤ)) = cellAt N o₁ (fun _ => ((ϱ : ℤ) - s)) := by
    funext j; simp only [cellAt, ho₁]; push_cast; ring
  have hcen2 : cen N ϱ = cellAt N o₂ (fun _ => ((ϱ : ℤ) - s)) := by
    funext j; simp only [cen, cellAt, ho₂, Pi.zero_apply, zero_add]; push_cast; ring
  rw [← hgauge, hcen1, hcen2]
  exact hcA.symm

end Blk
end Lat3
end UVLean
