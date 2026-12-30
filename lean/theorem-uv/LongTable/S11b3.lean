/- Reply 24, job B1 step 2 (part 7): fields of `𝓧_S` are admissible. No `sorry`. -/
import LongTable.S11b2

namespace UVLean
namespace Lat3
namespace Blk

open Cube

/-- `𝓧_S` for scalar fields -/
def XS {n' : Tor} (N : ℕ) (S : Finset (Cube.CS n' N)) (x : Link n' → ℝ) : Prop :=
  (∀ l, ¬ isFree N l → x l = 0) ∧ ∀ c, c ∉ S → ∀ l, linkInClosedCell N c l → x l = 0

theorem XS_adm {n' : Tor} {N : ℕ} (hN : 0 < N) (hd : ∀ i, N ∣ n' i) [∀ i, NeZero (n' i / N)]
    (S : Finset (Cube.CS n' N)) (x : Link n' → ℝ) (hx : XS N S x) :
    Cube.Adm N Finset.univ S x := by
  have h : ∀ i, n' i = N * (cn n' N) i := fun i => (Nat.mul_div_cancel' (hd i)).symm
  have hn : ∀ i, 0 < (cn n' N) i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨fun c _ μ s hs hsj => ?_, fun c _ hc l hl => hx.2 c hc l hl⟩
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  apply hx.1
  set p := iota N c (Function.update s μ (k : ℤ)) with hp
  have hrm : ∀ j, rm N p j = if j = μ then k else 0 := by
    intro j
    have hInCC : InCC N c p (fun i => (Function.update s μ (k : ℤ) i).toNat) := by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · by_cases hi : i = μ
        · subst hi; simp; omega
        · simp only [Function.update_of_ne hi]
          rcases hsj i hi with h0 | h0 <;> rw [h0] <;> simp
      · simp only [hp, iota]
        have : 0 ≤ Function.update s μ (k : ℤ) i := by
          by_cases hi : i = μ
          · subst hi; simp
          · simp only [Function.update_of_ne hi]; rcases hsj i hi with h0 | h0 <;> rw [h0] <;> omega
        have e : (((N * (c i).val : ℕ) : ℤ) + Function.update s μ (k : ℤ) i) =
            ((N * (c i).val + (Function.update s μ (k : ℤ) i).toNat : ℕ) : ℤ) := by
          push_cast; omega
        rw [e]; simp only [Int.cast_natCast]
    have := (cc_digit (n := cn n' N) N hN h hn c p _ hInCC j).1
    rw [this]
    by_cases hj : j = μ
    · subst hj; simp [Nat.mod_eq_of_lt hk']
    · simp only [Function.update_of_ne hj, if_neg hj]
      rcases hsj j hj with h0 | h0 <;> rw [h0] <;> simp
  by_cases hkN : k + 1 < N
  · intro hf; apply hf.1
    refine ⟨fun j hj => ?_, ?_⟩
    · simp only at hj ⊢; rw [hrm j]; rw [if_neg (ne_of_gt hj)]
    · simp only; rw [hrm μ, if_pos rfl]; exact hkN
  · intro hf; apply hf.2
    refine ⟨fun j hj => ?_, ?_⟩
    · simp only at hj ⊢; rw [hrm j, if_neg hj]
    · simp only; rw [hrm μ, if_pos rfl]; omega

end Blk
end Lat3
end UVLean
