/- Reply 25, job C2 (part 4): `det 𝔅 = 1` via `Matrix.BlockTriangular`. No `sorry`. -/
import LongTable.S11p5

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
variable (hcoer : ∀ c : Cube.CS n' N, ∀ y, XSL Lg N (Sc N lab r c) y → y ≠ 0 → 0 < Ext.Hb Lg R m U y y)

/-- an owner of a free link -/
noncomputable def ownerOf (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (l : Fr N n') : Cube.CS n' N :=
  Classical.choose (own_exists N hN hd lab l.1 l.2)

theorem ownerOf_own (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (l : Fr N n') :
    Own N lab (ownerOf N lab hN hd l) l.1 :=
  Classical.choose_spec (own_exists N hN hd lab l.1 l.2)

include hcoer

theorem det_Bmap (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) :
    LinearMap.det (Bmap Lg R m U N lab r hcoer) = 1 := by
  set bG := Module.finBasis ℝ Lg.𝔤 with hbG
  set b : Module.Basis (Σ _ : Fr N n', Fin (Module.finrank ℝ Lg.𝔤)) ℝ (Fr N n' → Lg.𝔤) :=
    Pi.basis (fun _ : Fr N n' => bG) with hb
  rw [← LinearMap.det_toMatrix b]
  set M := LinearMap.toMatrix b b (Bmap Lg R m U N lab r hcoer) with hM
  set bk : (Σ _ : Fr N n', Fin (Module.finrank ℝ Lg.𝔤)) → ℝ := fun x => -lab (ownerOf N lab hN hd x.1) with hbk
  have hentry : ∀ i j : (Σ _ : Fr N n', Fin (Module.finrank ℝ Lg.𝔤)),
      M i j = bG.repr (Bmap Lg R m U N lab r hcoer (Pi.single j.1 (bG j.2)) i.1) i.2 := by
    intro i j
    simp [hM, LinearMap.toMatrix_apply, hb, Pi.basis_apply, Pi.basis_repr]
  have htri : M.BlockTriangular bk := by
    intro i j hij
    rw [hentry]
    simp only [hbk, neg_lt_neg_iff] at hij
    have h1 := Bmap_single Lg R m U N lab r hcoer hlab j.1 i.1 _ (ownerOf_own N lab hN hd j.1) (bG j.2)
    rw [h1, Ec_earlier Lg R m U N lab hlab r _ _ (hcoer _) _ i.1.1 (ownerOf_own N lab hN hd i.1) hij]
    simp
  rw [Matrix.BlockTriangular.det htri]
  refine Finset.prod_eq_one fun a _ => ?_
  have : Matrix.toSquareBlock M bk a = 1 := by
    have hz : ∀ (x y : Fr N n') (v : Lg.𝔤), extZ Lg N (Pi.single y v) x.1 = if x = y then v else 0 := by
      intro x y v
      simp [extZ, x.2, Pi.single_apply]
    ext i j
    have hij : bk i.1 = bk j.1 := i.2.trans j.2.symm
    have hown : ownerOf N lab hN hd i.1.1 = ownerOf N lab hN hd j.1.1 := hlab (by simpa [hbk] using hij)
    have hoi := ownerOf_own N lab hN hd i.1.1
    have hoj := ownerOf_own N lab hN hd j.1.1
    rw [hown] at hoi
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply]
    rw [hentry]
    have h1 := Bmap_single Lg R m U N lab r hcoer hlab j.1.1 i.1.1 _ hoj (bG j.1.2)
    rw [h1, Ec_own Lg R m U N lab r _ (hcoer _) _ _ hoi, hz]
    obtain ⟨⟨l, i2⟩, hi⟩ := i
    obtain ⟨⟨l', j2⟩, hj⟩ := j
    simp only
    by_cases hl : l = l'
    · subst hl
      by_cases h2 : i2 = j2
      · subst h2; simp
      · have : (⟨⟨l, i2⟩, hi⟩ : {x // bk x = a}) ≠ ⟨⟨l, j2⟩, hj⟩ := fun h => h2 (by
          have := congrArg (fun z : {x // bk x = a} => z.1.2) h
          simpa using this)
        simp [Matrix.one_apply, this, h2]
    · have : (⟨⟨l, i2⟩, hi⟩ : {x // bk x = a}) ≠ ⟨⟨l', j2⟩, hj⟩ := fun h => hl (by
        have := congrArg (fun z : {x // bk x = a} => z.1.1) h
        simpa using this)
      simp [Matrix.one_apply, this, hl]
  rw [this, Matrix.det_one]

end Blk
end Lat3
end UVLean
