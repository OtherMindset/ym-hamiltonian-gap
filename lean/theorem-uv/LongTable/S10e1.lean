/- Reply 22, A7 (second half), part 1: the box `{0..W}³` in the torus and the comb gauge. No `sorry`. -/
import LongTable.S7a8
import LongTable.S10a5

open Classical

namespace UVLean
namespace Lat3
namespace Cube7

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {n : Tor}

/-- the site `o + (a,b,c)` of the torus -/
def csite (o : Site n) (u : Pos) : Site n := fun i =>
  o i + (((![u.1, u.2.1, u.2.2] : Fin 3 → ℕ) i : ℕ) : ZMod (n i))

theorem shift_csite (o : Site n) (μ : Fin 3) (u : Pos) : shift μ (csite o u) = csite o (stp μ u) := by
  funext i
  fin_cases μ <;> fin_cases i <;> simp [shift, csite, ee, stp, Pi.single_apply] <;> ring

theorem csite_inj (o : Site n) (W : ℕ) (hW : ∀ i, W < n i) {u v : Pos}
    (hu : u.1 ≤ W ∧ u.2.1 ≤ W ∧ u.2.2 ≤ W) (hv : v.1 ≤ W ∧ v.2.1 ≤ W ∧ v.2.2 ≤ W)
    (h : csite o u = csite o v) : u = v := by
  have key : ∀ (i : Fin 3) (a b : ℕ), a ≤ W → b ≤ W →
      (a : ZMod (n i)) = (b : ZMod (n i)) → a = b := by
    intro i a b ha hb hab
    have hi := hW i
    haveI : NeZero (n i) := ⟨by omega⟩
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [csite, add_right_inj] at h0 h1 h2
  simp at h0 h1 h2
  obtain ⟨a, b, c⟩ := u
  obtain ⟨a', b', c'⟩ := v
  simp only at hu hv
  have := key 0 _ _ hu.1 hv.1 h0
  have := key 1 _ _ hu.2.1 hv.2.1 h1
  have := key 2 _ _ hu.2.2 hv.2.2 h2
  simp_all

end Cube7

namespace Cube7
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable {n : Tor}

/-- the box field as a field on `ℕ³` -/
def boxLF (V : Conf n G) (o : Site n) : LF G := fun a b c μ => V (csite o (a, b, c), μ)

theorem P12_box (V : Conf n G) (o : Site n) (a b c : ℕ) :
    P12 (boxLF V o) a b c = hol V (csite o (a, b, c)) 0 := by
  simp only [P12, boxLF, hol, planeDirs]
  rw [shift_csite, shift_csite]; rfl

theorem P13_box (V : Conf n G) (o : Site n) (a b c : ℕ) :
    P13 (boxLF V o) a b c = hol V (csite o (a, b, c)) 1 := by
  simp only [P13, boxLF, hol, planeDirs]
  rw [shift_csite, shift_csite]; rfl

theorem P23_box (V : Conf n G) (o : Site n) (a b c : ℕ) :
    P23 (boxLF V o) a b c = hol V (csite o (a, b, c)) 2 := by
  simp only [P23, boxLF, hol, planeDirs]
  rw [shift_csite, shift_csite]; rfl

/-- the gauge `k` of the box: the comb gauge inside, `1` outside -/
noncomputable def kbox (V : Conf n G) (o : Site n) (W : ℕ) : Site n → G := fun z =>
  if h : ∃ u : Pos, u.1 ≤ W ∧ u.2.1 ≤ W ∧ u.2.2 ≤ W ∧ csite o u = z then hp (boxLF V o) (Classical.choose h) else 1

theorem kbox_csite (V : Conf n G) (o : Site n) (W : ℕ) (hW : ∀ i, W < n i) (u : Pos)
    (hu : u.1 ≤ W ∧ u.2.1 ≤ W ∧ u.2.2 ≤ W) : kbox V o W (csite o u) = hp (boxLF V o) u := by
  have h : ∃ v : Pos, v.1 ≤ W ∧ v.2.1 ≤ W ∧ v.2.2 ≤ W ∧ csite o v = csite o u := ⟨u, hu.1, hu.2.1, hu.2.2, rfl⟩
  unfold kbox
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  have e : Classical.choose h = u :=
    csite_inj o W hW ⟨hs.1, hs.2.1, hs.2.2.1⟩ hu hs.2.2.2
  rw [e]

theorem box_gauge (Lg : LieData G) (E : LieEst Lg) (V : Conf n G) (o : Site n) (W : ℕ)
    (hW : ∀ i, W < n i) (s : ℝ) (hs0 : 0 ≤ s)
    (h12 : ∀ a b c, a < W → b < W → c ≤ W → Lg.dist1 (hol V (csite o (a, b, c)) 0) ≤ s)
    (h13 : ∀ a b c, a < W → b ≤ W → c < W → Lg.dist1 (hol V (csite o (a, b, c)) 1) ≤ s)
    (h23 : ∀ a b c, a ≤ W → b < W → c < W → Lg.dist1 (hol V (csite o (a, b, c)) 2) ≤ s) :
    ∀ u μ, okLink W u μ → Lg.dist1 (gact (kbox V o W) V (csite o u, μ)) ≤ 2 * W * s := by
  intro u μ hok
  have hl := link_bound Lg E (boxLF V o) W s hs0
    (fun a b c ha hb hc => by rw [P12_box]; exact h12 a b c ha hb hc)
    (fun a b c ha hb hc => by rw [P13_box]; exact h13 a b c ha hb hc)
    (fun a b c ha hb hc => by rw [P23_box]; exact h23 a b c ha hb hc) u μ hok
  have hu : u.1 ≤ W ∧ u.2.1 ≤ W ∧ u.2.2 ≤ W := by
    have : ∀ ν : Fin 3, ν = μ → True := fun _ _ => trivial
    fin_cases μ <;> simp [okLink, stp] at hok <;> omega
  have hv : (stp μ u).1 ≤ W ∧ (stp μ u).2.1 ≤ W ∧ (stp μ u).2.2 ≤ W := hok
  have e : gact (kbox V o W) V (csite o u, μ) = Lh (boxLF V o) u.1 u.2.1 u.2.2 μ := by
    rw [Lh_def]
    simp only [gact]
    rw [shift_csite, kbox_csite V o W hW u hu, kbox_csite V o W hW _ hv]
    rfl
  rw [e]; exact hl

end Cube7
end Lat3
end UVLean
