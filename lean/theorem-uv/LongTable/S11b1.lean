/- Reply 24, job B1 step 2 (part 5): digits of a site of a closed cell. No `sorry`. -/
import LongTable.S11a4

namespace UVLean
namespace Lat3
namespace Blk

variable {n n' : Tor}

/-- a point in the closed cell `c` with offset vector `k` -/
def InCC (N : ℕ) (c : CSite N n') (p : Site n') (k : Fin 3 → ℕ) : Prop :=
  (∀ i, k i ≤ N) ∧ ∀ i, p i = ((N * (c i).val + k i : ℕ) : ZMod (n' i))

theorem cc_digit (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (c : CSite N n') (p : Site n') (k : Fin 3 → ℕ) (hp : InCC N c p k) (i : Fin 3) :
    rm N p i = k i % N ∧
      embSite N n' (csS (n := n) N p) i = ((N * (c i).val + (k i - k i % N) : ℕ) : ZMod (n' i)) := by
  obtain ⟨hk, hx⟩ := hp
  have hm : NeZero (n' i) := ⟨by rw [h]; exact (Nat.mul_pos hN (hn i)).ne'⟩
  have hdv : N ∣ n' i := ⟨n i, h i⟩
  set x := p i with hxdef
  have hval : x.val = (N * (c i).val + k i) % n' i := by
    rw [hxdef, hx i]; exact ZMod.val_natCast _ _
  have hrm : rm N p i = k i % N := by
    unfold rm
    rw [← hxdef, hval, Nat.mod_mod_of_dvd _ hdv, Nat.mul_add_mod]
  refine ⟨hrm, ?_⟩
  have hcsv : (csS (n := n) N p i).val = cs N p i := by
    unfold csS; exact ZMod.val_natCast_of_lt (cs_lt N hN h hn p i)
  simp only [embSite, hcsv]
  have hd1 : N * cs N p i + rm N p i = x.val := Nat.div_add_mod _ N
  have e1 : (((N * cs N p i + rm N p i : ℕ)) : ZMod (n' i)) = x := by
    rw [hd1]; exact ZMod.natCast_zmod_val x
  have hkm : k i % N ≤ k i := Nat.mod_le _ _
  have e2 : ((N * (c i).val + (k i - k i % N) + k i % N : ℕ) : ZMod (n' i)) = x := by
    rw [hxdef, hx i]; congr 1; omega
  rw [hrm] at e1
  push_cast at e1 e2 ⊢
  linear_combination e1 - e2

theorem link_in_cc (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (c : CSite N n') (z : Site n') (k : Fin 3 → ℕ) (hz : InCC N c z k)
    (v : Fin 3 → ℕ) (μ : Fin 3) (hv : ∀ i, v i ≤ rm N z i) (hμ : v μ < rm N z μ) :
    linkInClosedCell N c (embSite N n' (csS (n := n) N z) + dsp n' (fun i => ((v i : ℕ) : ℤ)), μ) := by
  have hd := fun i => cc_digit (n := n) N hN h hn c z k hz i
  refine ⟨fun i => (k i - k i % N) + v i, fun i => ?_, fun i => ?_⟩
  · have h1 := (hd i).1
    have h2 := hz.1 i
    have h3 := hv i
    have h4 := Nat.mod_le (k i) N
    simp only
    by_cases hi : i = μ
    · subst hi; have := hμ; rw [if_pos rfl]; rw [h1] at this; omega
    · rw [if_neg hi]; rw [h1] at h3; omega
  · simp only [Pi.add_apply, dsp]
    rw [(hd i).2]
    push_cast
    ring

theorem tpot_cc_zero (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (B : Link n' → ℝ) (c : CSite N n') (hB : ∀ l, linkInClosedCell N c l → B l = 0)
    (z : Site n') (k : Fin 3 → ℕ) (hz : InCC N c z k) : tpot (n := n) N B z = 0 := by
  unfold tpot tp
  have key : ∀ (v : Fin 3 → ℕ) (μ : Fin 3), (∀ i, v i ≤ rm N z i) → v μ < rm N z μ →
      B (embSite N n' (csS (n := n) N z) + dsp n' (fun i => ((v i : ℕ) : ℤ)), μ) = 0 := fun v μ hv hμ =>
    hB _ (link_in_cc N hN h hn c z k hz v μ hv hμ)
  have s0 : ∑ j ∈ Finset.range (rm N z 0), B (embSite N n' (csS (n := n) N z) + dsp n' ![(j : ℤ), 0, 0], 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have := key ![j, 0, 0] 0 (fun i => by fin_cases i <;> simp [hj'.le]) (by simpa using hj')
    have e : (![(j : ℤ), 0, 0] : Fin 3 → ℤ) = fun i => ((![j, 0, 0] i : ℕ) : ℤ) := by
      funext i; fin_cases i <;> simp
    rw [e]; exact this
  have s1 : ∑ j ∈ Finset.range (rm N z 1), B (embSite N n' (csS (n := n) N z) + dsp n' ![(rm N z 0 : ℤ), (j : ℤ), 0], 1) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have := key ![rm N z 0, j, 0] 1 (fun i => by fin_cases i <;> simp [hj'.le]) (by simpa using hj')
    have e : (![(rm N z 0 : ℤ), (j : ℤ), 0] : Fin 3 → ℤ) = fun i => ((![rm N z 0, j, 0] i : ℕ) : ℤ) := by
      funext i; fin_cases i <;> simp
    rw [e]; exact this
  have s2 : ∑ j ∈ Finset.range (rm N z 2), B (embSite N n' (csS (n := n) N z) + dsp n' ![(rm N z 0 : ℤ), (rm N z 1 : ℤ), (j : ℤ)], 2) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have := key ![rm N z 0, rm N z 1, j] 2 (fun i => by fin_cases i <;> simp [hj'.le]) (by simpa using hj')
    have e : (![(rm N z 0 : ℤ), (rm N z 1 : ℤ), (j : ℤ)] : Fin 3 → ℤ) = fun i => ((![rm N z 0, rm N z 1, j] i : ℕ) : ℤ) := by
      funext i; fin_cases i <;> simp
    rw [e]; exact this
  rw [s0, s1, s2]; ring

end Blk
end Lat3
end UVLean
