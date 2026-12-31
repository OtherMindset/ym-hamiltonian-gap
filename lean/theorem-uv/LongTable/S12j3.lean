/- Reply 29, T4: the links owned by a set of chart cells, as a set of chart points, the same on both tori.
No `sorry`. -/
import LongTable.S12i8
import LongTable.S12j2
import LongTable.S11u10
import LongTable.S12g1

open scoped Classical
open UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace Blk
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {n' : Tor} [∀ i, NeZero (n' i)] (N : ℕ) [∀ i, NeZero (n' i / N)]

/-- the link with chart point `p` and direction `μ` -/
def lk (o : Cube.CS n' N) (p : ZP) (μ : Fin 3) : Link n' := (cellRoot N o + dsp n' p, μ)

theorem lk_decode (o : Cube.CS n' N) (l : Link n') :
    ∃ p : ZP, (∀ j, 0 ≤ p j ∧ p j < n' j) ∧ l = lk N o p l.2 := by
  refine ⟨fun j => (((l.1 j - cellRoot N o j) : ZMod (n' j)).val : ℤ), fun j => ⟨by positivity, ?_⟩, ?_⟩
  · exact Int.ofNat_lt.2 (ZMod.val_lt _)
  · unfold lk
    refine Prod.ext ?_ rfl
    funext j
    simp [dsp]

/-- an owned link lies in the chart box and in the cell `k` -/
theorem own_decode (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (lab : Cube.CS n' N → ℝ) (o : Cube.CS n' N) (Wc : ℕ)
    (hs : ∀ j, Wc + 2 ≤ n' j / N) (k0 : ZP) (hk0 : ∀ j, 1 ≤ k0 j ∧ k0 j ≤ (Wc : ℤ) - 2) (l : Link n')
    (h : Own N lab (cellAt N o k0) l) :
    ∃ p : ZP, (∀ j, (N : ℤ) * k0 j ≤ p j ∧ p j + (if j = l.2 then 1 else 0) ≤ N * k0 j + N) ∧ l = lk N o p l.2 := by
  obtain ⟨p, hp, hl⟩ := lk_decode N o l
  have hli := h.2.1
  rw [hl, lk, linkIn_chart N hN hd] at hli
  obtain ⟨k, hk, hkp⟩ := hli
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hM : ∀ j, (N : ℤ) * (n' j / N : ℕ) = n' j := fun j => by
    obtain ⟨M, hM⟩ := hd j
    have : n' j / N = M := by rw [hM]; exact Nat.mul_div_cancel_left M hN
    rw [this, hM]; push_cast; ring
  have hkk : k = k0 := by
    refine cellAt_inj N o k k0 (fun j => ?_) hk.symm
    have a := hkp j; have b := hp j; have c := hk0 j; have d := hs j
    have e := hM j
    have e' : ((n' j / N : ℕ) : ℤ) ≥ Wc + 2 := by exact_mod_cast d
    have i0 : (0 : ℤ) ≤ (if j = l.2 then 1 else 0) := by split_ifs <;> omega
    have f : -1 ≤ k j := by
      by_contra hh
      have : k j ≤ -2 := by omega
      nlinarith [a.2, b.1, i0]
    have g : k j < ((n' j / N : ℕ) : ℤ) := by
      by_contra hh
      have : ((n' j / N : ℕ) : ℤ) ≤ k j := by omega
      nlinarith [a.1, b.2]
    omega
  subst hkk
  exact ⟨p, hkp, hl⟩


section one
variable (lab : Cube.CS n' N → ℝ) (o : Cube.CS n' N) (Wc : ℕ) (K : Finset ZP)

/-- the chart points whose link is owned by a cell of `K` -/
def QP (q : ZP × Fin 3) : Prop :=
  (∀ j, 0 ≤ q.1 j ∧ q.1 j ≤ (N : ℤ) * Wc) ∧ ∃ k ∈ K, Own N lab (cellAt N o k) (lk N o q.1 q.2)


theorem ownerOf_eq (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (l : Fr N n') (k : ZP) (h : Own N lab (cellAt N o k) l.1) : ownerOf N lab hN hd l = cellAt N o k :=
  own_unique N lab hlab (ownerOf_own N lab hN hd l) h

theorem mem_owned (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab) (l : Fr N n') :
    ownerOf N lab hN hd l ∈ cellSet N o K ↔ ∃ k ∈ K, Own N lab (cellAt N o k) l.1 := by
  constructor
  · intro h
    obtain ⟨k, hk, e⟩ := Finset.mem_image.1 h
    exact ⟨k, hk, by rw [e]; exact ownerOf_own N lab hN hd l⟩
  · rintro ⟨k, hk, h⟩
    rw [ownerOf_eq N lab o hN hd hlab l k h]
    exact Finset.mem_image_of_mem _ hk

theorem lk_inj (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hs : ∀ j, Wc + 2 ≤ n' j / N) (p q : ZP) (μ ν : Fin 3) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ (N : ℤ) * Wc) (hq : ∀ j, 0 ≤ q j ∧ q j ≤ (N : ℤ) * Wc)
    (h : lk N o p μ = lk N o q ν) : p = q ∧ μ = ν := by
  have h1 : (cellRoot N o + dsp n' p) = (cellRoot N o + dsp n' q) := congrArg Prod.fst h
  refine ⟨Ext.chart_inj (cellRoot N o) (N * Wc) (fun i => ?_) (by simpa using hp) (by simpa using hq) h1, congrArg Prod.snd h⟩
  have := hs i
  have h2 := Nat.mul_le_mul_left N this
  have h3 : N * (n' i / N) = n' i := Nat.mul_div_cancel' (hd i)
  nlinarith [Nat.pos_of_ne_zero (NeZero.ne (n' i / N))]

/-- the links owned by `K`, as chart points -/
noncomputable def ownedEquiv (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab)
    (hs : ∀ j, Wc + 2 ≤ n' j / N) (hK : ∀ k ∈ K, ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2) : {q : ZP × Fin 3 // QP N lab o Wc K q} ≃
    {x : Fr N n' // Gauss.inAo (ownerOf N lab hN hd) (cellSet N o K) x = true} :=
  Equiv.ofBijective
    (fun q => ⟨⟨lk N o q.1.1 q.1.2, (Classical.choose_spec q.2.2).2.1⟩, by
      have hk := Classical.choose_spec q.2.2
      simp only [Gauss.inAo, decide_eq_true_eq]
      exact (mem_owned N lab o K hN hd hlab ⟨lk N o q.1.1 q.1.2, hk.2.1⟩).2 ⟨_, hk.1, hk.2⟩⟩)
    ⟨fun q q' h => by
      have h1 : lk N o q.1.1 q.1.2 = lk N o q'.1.1 q'.1.2 := congrArg (fun x => x.1.1) h
      exact Subtype.ext (Prod.ext (lk_inj N o Wc hN hd hs q.1.1 q'.1.1 _ _ q.2.1 q'.2.1 h1).1 (lk_inj N o Wc hN hd hs q.1.1 q'.1.1 _ _ q.2.1 q'.2.1 h1).2),
     fun x => by
      have hx := x.2
      simp only [Gauss.inAo, decide_eq_true_eq] at hx
      obtain ⟨k, hk, hown⟩ := (mem_owned N lab o K hN hd hlab x.1).1 hx
      obtain ⟨p, hp, hl⟩ := own_decode N hN hd lab o Wc hs k (hK k hk) x.1.1 hown
      have hbox : ∀ j, 0 ≤ p j ∧ p j ≤ (N : ℤ) * Wc := by
        intro j
        have a := (hp j); have b := hK k hk j
        have i0 : (0 : ℤ) ≤ (if j = x.1.1.2 then 1 else 0) := by split_ifs <;> omega
        have hN' : (0 : ℤ) < N := by exact_mod_cast hN
        constructor <;> nlinarith
      have hq : QP N lab o Wc K (p, x.1.1.2) := by
        refine ⟨hbox, k, hk, ?_⟩
        simpa [← hl] using hown
      refine ⟨⟨(p, x.1.1.2), hq⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      simp only
      exact hl.symm⟩

theorem ownedEquiv_val (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (hlab : Function.Injective lab)
    (hs : ∀ j, Wc + 2 ≤ n' j / N) (hK : ∀ k ∈ K, ∀ j, 1 ≤ k j ∧ k j ≤ (Wc : ℤ) - 2) (q : {q : ZP × Fin 3 // QP N lab o Wc K q}) :
    ((ownedEquiv N lab o Wc K hN hd hlab hs hK q).1.1 : Link n') = lk N o q.1.1 q.1.2 := rfl

end one

end Blk
end Lat3
end UVLean
