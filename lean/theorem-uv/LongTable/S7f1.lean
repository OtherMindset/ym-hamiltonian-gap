/- Section 7, job F (part 1): finitely supported functions on `ℤ³`, differences, line sums.
   No `sorry`. -/
import LongTable.S7e22

open Finset UVLean.Lat3.Cube7

namespace UVLean
namespace Lat3
namespace SymF
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- support in the box of radius `R` -/
def Sp (R : ℕ) (f : ZP → ℝ) : Prop := ∀ x, x ∉ Bx R → f x = 0
/-- sup-norm bound -/
def Bd (B : ℝ) (f : ZP → ℝ) : Prop := ∀ x, |f x| ≤ B

/-- the difference `f(x+u) - f(x)` -/
def dl (u : ZP) (f : ZP → ℝ) : ZP → ℝ := fun x => f (x + u) - f x

theorem dl_add (u : ZP) (f g : ZP → ℝ) : dl u (f + g) = dl u f + dl u g := by
  funext x; simp [dl]; ring

theorem dl_sub (u : ZP) (f g : ZP → ℝ) : dl u (f - g) = dl u f - dl u g := by
  funext x; simp [dl]; ring

theorem dl_neg (u : ZP) (f : ZP → ℝ) : dl u (-f) = -dl u f := by
  funext x; simp [dl]; ring

theorem dl_smul (u : ZP) (c : ℝ) (f : ZP → ℝ) : dl u (c • f) = c • dl u f := by
  funext x; simp [dl]; ring

theorem dl_zero (u : ZP) : dl u (0 : ZP → ℝ) = 0 := by
  funext x; simp [dl]

theorem dl_comm (u v : ZP) (f : ZP → ℝ) : dl u (dl v f) = dl v (dl u f) := by
  funext x; simp only [dl]; rw [show x + u + v = x + v + u by abel]; ring

theorem sp_mono {R R' : ℕ} (h : R ≤ R') {f : ZP → ℝ} (hf : Sp R f) : Sp R' f := by
  intro x hx
  apply hf
  intro hx'
  apply hx
  rw [mem_Bx] at hx' ⊢
  intro k
  have := hx' k
  constructor <;> omega

theorem bd_mono {B B' : ℝ} (h : B ≤ B') {f : ZP → ℝ} (hf : Bd B f) : Bd B' f :=
  fun x => (hf x).trans h

theorem sp_zero (R : ℕ) : Sp R (0 : ZP → ℝ) := fun _ _ => rfl
theorem bd_zero {B : ℝ} (hB : 0 ≤ B) : Bd B (0 : ZP → ℝ) := fun x => by simpa using hB

theorem sp_add {R : ℕ} {f g : ZP → ℝ} (hf : Sp R f) (hg : Sp R g) : Sp R (f + g) :=
  fun x hx => by simp [hf x hx, hg x hx]
theorem sp_sub {R : ℕ} {f g : ZP → ℝ} (hf : Sp R f) (hg : Sp R g) : Sp R (f - g) :=
  fun x hx => by simp [hf x hx, hg x hx]
theorem sp_neg {R : ℕ} {f : ZP → ℝ} (hf : Sp R f) : Sp R (-f) :=
  fun x hx => by simp [hf x hx]
theorem sp_smul {R : ℕ} (c : ℝ) {f : ZP → ℝ} (hf : Sp R f) : Sp R (c • f) :=
  fun x hx => by simp [hf x hx]

theorem bd_add {B C : ℝ} {f g : ZP → ℝ} (hf : Bd B f) (hg : Bd C g) : Bd (B + C) (f + g) :=
  fun x => by simpa using (abs_add_le (f x) (g x)).trans (add_le_add (hf x) (hg x))
theorem bd_sub {B C : ℝ} {f g : ZP → ℝ} (hf : Bd B f) (hg : Bd C g) : Bd (B + C) (f - g) :=
  fun x => by simpa using (abs_sub (f x) (g x)).trans (add_le_add (hf x) (hg x))
theorem bd_neg {B : ℝ} {f : ZP → ℝ} (hf : Bd B f) : Bd B (-f) :=
  fun x => by simpa using hf x
theorem bd_smul {B : ℝ} (c : ℝ) {f : ZP → ℝ} (hf : Bd B f) : Bd (|c| * B) (c • f) :=
  fun x => by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg c)

theorem sp_dl {R : ℕ} {u : ZP} (hu : supNorm u ≤ 1) {f : ZP → ℝ} (hf : Sp R f) :
    Sp (R + 1) (dl u f) := by
  intro x hx
  have h1 : f (x + u) = 0 := by
    apply hf
    intro h
    apply hx
    rw [mem_Bx] at h ⊢
    intro k
    have hk : |u k| ≤ 1 := by
      have : (u k).natAbs ≤ supNorm u := by
        unfold supNorm
        exact Finset.le_sup (f := fun i => (u i).natAbs) (Finset.mem_univ k)
      have h2 : (u k).natAbs ≤ 1 := this.trans hu
      rcases abs_cases (u k) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
    have := h k
    simp only [Pi.add_apply] at this
    rw [abs_le] at hk
    constructor <;> push_cast <;> omega
  have h2 : f x = 0 := by
    apply hf
    intro h
    apply hx
    rw [mem_Bx] at h ⊢
    intro k
    have := h k
    constructor <;> push_cast <;> omega
  simp [dl, h1, h2]

theorem bd_dl {B : ℝ} (u : ZP) {f : ZP → ℝ} (hf : Bd B f) : Bd (2 * B) (dl u f) := by
  intro x
  have := bd_sub (hf) hf
  simpa [dl, two_mul] using this (x) |>.trans_eq' rfl |> fun h => by
    have h' := (abs_sub (f (x + u)) (f x)).trans (add_le_add (hf (x + u)) (hf x))
    simpa [dl, two_mul] using h'

end SymF
end Lat3
end UVLean
