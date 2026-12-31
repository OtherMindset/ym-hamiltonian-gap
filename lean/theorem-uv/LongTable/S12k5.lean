/- Reply 29, T5/T6: the transfer data and `ZP` of two tori.  No `sorry`. -/
import LongTable.S12k4
import LongTable.S12c3
import LongTable.S12b1
import LongTable.S11v2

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
variable {n₁ n₂ : Tor} [∀ i, NeZero (n₁ i)] [∀ i, NeZero (n₂ i)] (N : ℕ) [∀ i, NeZero (n₁ i / N)]
  [∀ i, NeZero (n₂ i / N)]

/-- the cell index box of radius `r'` around `k` -/
def boxK (r' : ℕ) (k : ZP) : Finset ZP := Fintype.piFinset (fun j : Fin 3 => Finset.Icc (k j - r') (k j + r'))

theorem Ball_sub {n' : Tor} [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)] (r' : ℕ) (hr : ∀ j, r' ≤ (n' j / N) / 2)
    (o : Cube.CS n' N) (k : ZP) : Ball N r' (cellAt N o k) ⊆ cellSet N o (boxK r' k) := by
  intro c' hc'
  rw [mem_Ball] at hc'
  obtain ⟨k', rfl, hk'⟩ := ball_idx N r' hr o c' k hc'
  exact Finset.mem_image.2 ⟨k', by
    simp only [boxK, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j; have := hk' j; omega, rfl⟩

/-- all the data of a transfer between the two tori (reply 29, T1 to T6) -/
structure Tr (R Wc r : ℕ) (hN : 0 < N) (m : Fin 3 → Fin 3 → ZP → ℝ) (jf : Lg.𝔤 → ℝ)
    (ω : (CubeLink R → G) → ℝ) (g : ℝ) where
  ch : ChartOK R Wc N hN n₁ n₂
  hRN4 : 4 * R + 4 ≤ N
  U₁ : Conf n₁ G
  U₂ : Conf n₂ G
  o₁ : Cube.CS n₁ N
  o₂ : Cube.CS n₂ N
  hU : ∀ p μ, InCube ((N * Wc : ℕ) : ℤ) p μ → U₁ (cellRoot N o₁ + dsp n₁ p, μ) = U₂ (cellRoot N o₂ + dsp n₂ p, μ)
  lab₁ : Cube.CS n₁ N → ℝ
  lab₂ : Cube.CS n₂ N → ℝ
  hlm : LabMatch N Wc o₁ o₂ lab₁ lab₂
  hl₁ : Function.Injective lab₁
  hl₂ : Function.Injective lab₂
  hr₁ : ∀ j, r ≤ (n₁ j / N) / 2
  hr₂ : ∀ j, r ≤ (n₂ j / N) / 2
  hcoer₁ : ∀ c : Cube.CS n₁ N, ∀ y, XSL Lg N (Sc N lab₁ r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₁ y y
  hcoer₂ : ∀ c : Cube.CS n₂ N, ∀ y, XSL Lg N (Sc N lab₂ r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U₂ y y
  xf₁ : Link n₁ → Lg.𝔤
  xf₂ : Link n₂ → Lg.𝔤
  hxf : Ext.MatchLink Lg (N * Wc) (cellRoot N o₁) (cellRoot N o₂) xf₁ xf₂
  hxf0₁ : ∀ l, ¬ isFree N l → xf₁ l = 0
  hxf0₂ : ∀ l, ¬ isFree N l → xf₂ l = 0
  h4₁ : ∀ i, 4 ≤ n₁ i / N
  h4₂ : ∀ i, 4 ≤ n₂ i / N
  h2₁ : ∀ i, 2 ≤ n₁ i / N
  h2₂ : ∀ i, 2 ≤ n₂ i / N
  Cz₁ : ℝ
  Cz₂ : ℝ
  hCz₁ : 0 < Cz₁
  hCz₂ : 0 < Cz₂
  hP₁ : ∀ y, 0 ≤ Ext.Hb Lg R m U₁ y y
  hP₂ : ∀ y, 0 ≤ Ext.Hb Lg R m U₂ y y
  hCoer₁ : ∀ x : Link n₁ → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) → ∑ l, ‖x l‖ ^ 2 ≤ Cz₁ * Ext.Hb Lg R m U₁ x x
  hCoer₂ : ∀ x : Link n₂ → Lg.𝔤, (∀ l, ¬ isFree N l → x l = 0) → ∑ l, ‖x l‖ ^ 2 ≤ Cz₂ * Ext.Hb Lg R m U₂ x x


section tr
variable {R Wc r : ℕ} {hN : 0 < N} {m : Fin 3 → Fin 3 → ZP → ℝ} {jf : Lg.𝔤 → ℝ} {ω : (CubeLink R → G) → ℝ} {g : ℝ}
  (T : Tr (n₁ := n₁) (n₂ := n₂) Lg N R Wc r hN m jf ω g)

theorem prod_cellSet {n' : Tor} [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)] (hs : ∀ j, Wc + 2 ≤ n' j / N)
    (o : Cube.CS n' N) (K : Finset ZP) (hK : ∀ k ∈ K, ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2) (F : Cube.CS n' N → ℝ) :
    ∏ c ∈ cellSet N o K, F c = ∏ k ∈ K, F (cellAt N o k) :=
  Finset.prod_image (cellAt_inj_on N Wc hs o K hK)

/-- **`ZP` transfer.** -/
theorem ZP_transfer (K : Finset ZP) (hK : ∀ k ∈ K, ∀ j, 2 * (r : ℤ) + 4 ≤ k j ∧ k j + 2 * r + 4 ≤ Wc) :
    Cluster.ZP (Gauss.gam MeasureTheory.volume (sForm Lg R m T.U₂ N T.lab₂ r))
        (tC Lg R m T.U₂ N T.lab₂ r T.hcoer₂ jf ω g T.xf₂) (cellSet N T.o₂ K) =
      Cluster.ZP (Gauss.gam MeasureTheory.volume (sForm Lg R m T.U₁ N T.lab₁ r))
        (tC Lg R m T.U₁ N T.lab₁ r T.hcoer₁ jf ω g T.xf₁) (cellSet N T.o₁ K) := by
  have PD₁ := sForm_PD Lg R m T.U₁ N T.lab₁ r T.hcoer₁ hN T.ch.hd₁ T.hCz₁ T.hP₁ T.hCoer₁
  have PD₂ := sForm_PD Lg R m T.U₂ N T.lab₂ r T.hcoer₂ hN T.ch.hd₂ T.hCz₂ T.hP₂ T.hCoer₂
  unfold Cluster.ZP
  rw [Gauss.gam_integral _ PD₂, Gauss.gam_integral _ PD₁]
  have e₁ : sForm Lg R m T.U₁ N T.lab₁ r = Gauss.sumFib (ownerOf N T.lab₁ hN T.ch.hd₁) (aBlock Lg R m T.U₁ N T.lab₁ r hN T.ch.hd₁ T.hl₁) :=
    funext (sForm_eq_sumFib Lg R m T.U₁ N T.lab₁ r T.hcoer₁ hN T.ch.hd₁ T.hl₁)
  have e₂ : sForm Lg R m T.U₂ N T.lab₂ r = Gauss.sumFib (ownerOf N T.lab₂ hN T.ch.hd₂) (aBlock Lg R m T.U₂ N T.lab₂ r hN T.ch.hd₂ T.hl₂) :=
    funext (sForm_eq_sumFib Lg R m T.U₂ N T.lab₂ r T.hcoer₂ hN T.ch.hd₂ T.hl₂)
  have hv₁ : (MeasureTheory.volume : Measure (Fr N n₁ → Lg.𝔤)) = Measure.pi fun _ => (volume : Measure Lg.𝔤) := rfl
  have hv₂ : (MeasureTheory.volume : Measure (Fr N n₂ → Lg.𝔤)) = Measure.pi fun _ => (volume : Measure Lg.𝔤) := rfl
  rw [hv₁, hv₂, e₁, e₂]
  have hZ₁ := Gauss.Zg_pos (Measure.pi fun _ : Fr N n₁ => (volume : Measure Lg.𝔤)) (e₁ ▸ PD₁ : Gauss.PD (Gauss.sumFib _ _))
  have hZ₂ := Gauss.Zg_pos (Measure.pi fun _ : Fr N n₂ => (volume : Measure Lg.𝔤)) (e₂ ▸ PD₂ : Gauss.PD (Gauss.sumFib _ _))
  have hK0 : ∀ k ∈ K, ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 := fun k hk j => by
    have := hK k hk j; have := Nat.zero_le r; omega
  set Ka : Finset ZP := K.biUnion (boxK (r + 2)) with hKa
  have hKa : ∀ k ∈ Ka, ∀ j, (r : ℤ) + 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 - r := by
    intro k hk j
    obtain ⟨k0, hk0, hkb⟩ := Finset.mem_biUnion.1 hk
    simp only [boxK, Fintype.mem_piFinset, Finset.mem_Icc] at hkb
    have := hkb j; have := hK k0 hk0 j; omega
  have hKa0 : ∀ k ∈ Ka, ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2 := fun k hk j => by
    have := hKa k hk j; have := Nat.zero_le r; omega
  have hloc : ∀ (n' : Tor) [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)] (hs : ∀ j, Wc + 2 ≤ n' j / N)
      (o : Cube.CS n' N) (hd : ∀ i, N ∣ n' i) (lab : Cube.CS n' N → ℝ) (hl : Function.Injective lab) (U : Conf n' G)
      (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)
      (xf : Link n' → Lg.𝔤) (hxf0 : ∀ l, ¬ isFree N l → xf l = 0) (h4 : ∀ i, 4 ≤ n' i / N) (h2 : ∀ i, 2 ≤ n' i / N),
      ∀ x x' : Fr N n' → Lg.𝔤, (∀ e, ownerOf N lab hN hd e ∈ cellSet N o Ka → x e = x' e) →
        ∏ c ∈ cellSet N o K, tC Lg R m U N lab r hcoer jf ω g xf c x =
          ∏ c ∈ cellSet N o K, tC Lg R m U N lab r hcoer jf ω g xf c x' := by
    intro n' _ _ hs o hd lab hl U hcoer xf hxf0 h4 h2 x x' hx
    refine Finset.prod_congr rfl fun c hc => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
    refine tC_loc Lg R m U N lab r hcoer hN hd h4 h2 hl T.hRN4 jf ω g xf hxf0 _ x x' fun e he => hx e ?_
    have hr2 : r + 2 ≤ (n' 0 / N) / 2 := by
      have := hK k hk 0; have := hs 0; omega
    have hr2' : ∀ j, r + 2 ≤ (n' j / N) / 2 := fun j => by
      have := hK k hk 0; have := hK k hk j; have := hs j; omega
    have h1 := Ball_sub N (r + 2) hr2' o k he
    refine Finset.image_subset_image ?_ h1
    intro k' hk'
    exact Finset.mem_biUnion.2 ⟨k, hk, hk'⟩
  have hfc : ∀ z : {x : Fr N n₁ // Gauss.inAo (ownerOf N T.lab₁ hN T.ch.hd₁) (cellSet N T.o₁ Ka) x = true} → Lg.𝔤,
      ∏ c ∈ cellSet N T.o₂ K, tC Lg R m T.U₂ N T.lab₂ r T.hcoer₂ jf ω g T.xf₂ c
          (Gauss.extAo (ownerOf N T.lab₂ hN T.ch.hd₂) (cellSet N T.o₂ Ka)
            (fun b => z ((ownEquiv N R Wc hN T.ch T.o₁ T.o₂ T.lab₁ T.lab₂ T.hlm T.hl₁ T.hl₂ Ka hKa0).symm b))) =
        ∏ c ∈ cellSet N T.o₁ K, tC Lg R m T.U₁ N T.lab₁ r T.hcoer₁ jf ω g T.xf₁ c
          (Gauss.extAo (ownerOf N T.lab₁ hN T.ch.hd₁) (cellSet N T.o₁ Ka) z) := by
    intro z
    rw [prod_cellSet N T.ch.hs₂ T.o₂ K hK0, prod_cellSet N T.ch.hs₁ T.o₁ K hK0]
    refine Finset.prod_congr rfl fun k hk => ?_
    unfold tC
    rw [rhoC_chart Lg N R Wc r hN T.ch T.hRN4 m T.U₁ T.U₂ T.o₁ T.o₂ T.hU T.lab₁ T.lab₂ T.hlm T.hr₁ T.hr₂ T.hcoer₁ T.hcoer₂
      jf ω g T.xf₁ T.xf₂ T.hxf _ _
      (field_match Lg N R Wc hN T.ch T.o₁ T.o₂ T.lab₁ T.lab₂ T.hlm T.hl₁ T.hl₂ Ka hKa0 z) k (hK k hk)]
  exact Gauss.Eav_transfer (volume : Measure Lg.𝔤) (ownerOf N T.lab₁ hN T.ch.hd₁) (ownerOf N T.lab₂ hN T.ch.hd₂)
    (aBlock Lg R m T.U₁ N T.lab₁ r hN T.ch.hd₁ T.hl₁) (aBlock Lg R m T.U₂ N T.lab₂ r hN T.ch.hd₂ T.hl₂)
    (cellSet N T.o₁ Ka) (cellSet N T.o₂ Ka)
    (ownEquiv N R Wc hN T.ch T.o₁ T.o₂ T.lab₁ T.lab₂ T.hlm T.hl₁ T.hl₂ Ka hKa0)
    (fun ζ => ∏ c ∈ cellSet N T.o₁ K, tC Lg R m T.U₁ N T.lab₁ r T.hcoer₁ jf ω g T.xf₁ c ζ)
    (fun ζ => ∏ c ∈ cellSet N T.o₂ K, tC Lg R m T.U₂ N T.lab₂ r T.hcoer₂ jf ω g T.xf₂ c ζ)
    (hloc n₁ T.ch.hs₁ T.o₁ T.ch.hd₁ T.lab₁ T.hl₁ T.U₁ T.hcoer₁ T.xf₁ T.hxf0₁ T.h4₁ T.h2₁)
    (hloc n₂ T.ch.hs₂ T.o₂ T.ch.hd₂ T.lab₂ T.hl₂ T.U₂ T.hcoer₂ T.xf₂ T.hxf0₂ T.h4₂ T.h2₂)
    hZ₁ hZ₂ hfc
    (fun z => wA_transfer Lg N R Wc r hN T.ch m T.U₁ T.U₂ T.o₁ T.o₂ T.hU T.lab₁ T.lab₂ T.hlm T.hl₁ T.hl₂ T.hr₁ T.hr₂
      Ka hKa (fun k _ => T.hcoer₁ _) (fun k _ => T.hcoer₂ _) z)

end tr

end Blk
end Lat3
end UVLean
