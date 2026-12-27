/- Reply 16, Step A (part 1): finitely supported sums on ℤ³, difference operators on one cell
   (base point 0), the identity (1). No `sorry`, no axiom. -/
import LongTable.Lemma64

open Finset

namespace UVLean
namespace Cube
open LemP

noncomputable section

/-- link field on one cell: `X μ s` is the value on the link `(s, μ)` -/
abbrev Fld := Fin 3 → Site → ℝ

/-- finite support -/
def FS (f : Site → ℝ) : Prop := (Function.support f).Finite

theorem FS.of_sub {f : Site → ℝ} {T : Set Site} (hT : T.Finite) (h : ∀ s, f s ≠ 0 → s ∈ T) : FS f :=
  hT.subset (fun s hs => h s hs)

theorem FS.add {f g : Site → ℝ} (hf : FS f) (hg : FS g) : FS (fun s => f s + g s) :=
  FS.of_sub (hf.union hg) (fun s hs => by
    by_contra hn
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
    exact hs (by rw [hn.1, hn.2]; ring))

theorem FS.sub {f g : Site → ℝ} (hf : FS f) (hg : FS g) : FS (fun s => f s - g s) :=
  FS.of_sub (hf.union hg) (fun s hs => by
    by_contra hn
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
    exact hs (by rw [hn.1, hn.2]; ring))

theorem FS.neg {f : Site → ℝ} (hf : FS f) : FS (fun s => - f s) :=
  FS.of_sub hf (fun s hs => by simpa [Function.mem_support] using hs)

theorem FS.mul_left {f : Site → ℝ} (g : Site → ℝ) (hf : FS f) : FS (fun s => f s * g s) :=
  FS.of_sub hf (fun s hs => by
    intro h; exact hs (by simp [h]))

theorem FS.mul_right (f : Site → ℝ) {g : Site → ℝ} (hg : FS g) : FS (fun s => f s * g s) :=
  FS.of_sub hg (fun s hs => by
    intro h; exact hs (by simp [h]))

theorem FS.shift {f : Site → ℝ} (hf : FS f) (v : Site) : FS (fun s => f (s + v)) :=
  hf.preimage (Equiv.addRight v).injective.injOn

theorem FS.zero : FS (fun _ => (0 : ℝ)) := by
  unfold FS; simp

theorem FS.const_mul {f : Site → ℝ} (c : ℝ) (hf : FS f) : FS (fun s => c * f s) :=
  FS.of_sub hf (fun s hs => by
    intro h; exact hs (by simp [h]))

theorem FS.sq {f : Site → ℝ} (hf : FS f) : FS (fun s => f s ^ 2) :=
  FS.of_sub hf (fun s hs => by simpa [Function.mem_support] using hs)

theorem FS.sum {ι : Type*} (S : Finset ι) (f : ι → Site → ℝ) (h : ∀ i ∈ S, FS (f i)) :
    FS (fun x => ∑ i ∈ S, f i x) := by
  refine FS.of_sub (Set.Finite.biUnion S.finite_toSet (fun i hi => h i hi)) (fun x hx => ?_)
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact Set.mem_biUnion hi hne

theorem fsum_shift (f : Site → ℝ) (v : Site) : ∑ᶠ s, f (s + v) = ∑ᶠ s, f s :=
  finsum_comp_equiv (Equiv.addRight v)

/-- the box of sites `{0..N}³` -/
def Vf (N : ℕ) : Finset Site := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (0 : ℤ) N)

theorem mem_Vf {N : ℕ} {s : Site} : s ∈ Vf N ↔ ∀ i, 0 ≤ s i ∧ s i ≤ N := by
  simp [Vf, Fintype.mem_piFinset]

/-- support of a link field: only links of the cell -/
def SupL (N : ℕ) (X : Fld) : Prop := ∀ μ s, X μ s ≠ 0 → s ∈ Vf N ∧ s μ < N

theorem SupL.fs {N : ℕ} {X : Fld} (h : SupL N X) (μ : Fin 3) : FS (X μ) :=
  FS.of_sub (Vf N).finite_toSet (fun s hs => by exact_mod_cast (h μ s hs).1)

/-- forward difference -/
def F (ν : Fin 3) (f : Site → ℝ) : Site → ℝ := fun s => f (s + e ν) - f s
/-- forward difference, windowed to `0 ≤ s_ν < N` -/
def Dw (N : ℕ) (ν : Fin 3) (f : Site → ℝ) : Site → ℝ :=
  fun s => if 0 ≤ s ν ∧ s ν < N then f (s + e ν) - f s else 0
/-- backward difference (adjoint of `Dw` on link fields) -/
def Ds (μ : Fin 3) (f : Site → ℝ) : Site → ℝ := fun s => f (s - e μ) - f s

def nsq (f : Site → ℝ) : ℝ := ∑ᶠ s, f s ^ 2
def ip (f g : Site → ℝ) : ℝ := ∑ᶠ s, f s * g s

theorem e_self (μ : Fin 3) (s : Site) : (s + e μ) μ = s μ + 1 := by simp [e]
theorem e_ne {μ ν : Fin 3} (h : μ ≠ ν) (s : Site) : (s + e ν) μ = s μ := by
  simp [e, Pi.single_apply, h]
theorem e_ne' {μ ν : Fin 3} (h : μ ≠ ν) (s : Site) : (s - e ν) μ = s μ := by
  simp [e, Pi.single_apply, h]
theorem e_self' (μ : Fin 3) (s : Site) : (s - e μ) μ = s μ - 1 := by simp [e]

theorem nsq_nonneg (f : Site → ℝ) : 0 ≤ nsq f := finsum_nonneg (fun s => sq_nonneg _)

/-- the plaquette field `d X` for `μ < ν` -/
def dpl (N : ℕ) (X : Fld) (μ ν : Fin 3) : Site → ℝ := fun s => Dw N μ (X ν) s - Dw N ν (X μ) s

/-- `‖dX‖²` -/
def Ener (N : ℕ) (X : Fld) : ℝ := ∑ μ, ∑ ν, if μ < ν then nsq (dpl N X μ ν) else 0
/-- `Σ_{μ≠ν} ‖D_ν X_μ‖²` -/
def Sdif (N : ℕ) (X : Fld) : ℝ := ∑ μ, ∑ ν, if μ ≠ ν then nsq (Dw N ν (X μ)) else 0
/-- `Σ_μ ‖D*_μ X_μ‖²` -/
def Sdiv (X : Fld) : ℝ := ∑ μ, nsq (Ds μ (X μ))
/-- the divergence `Σ_μ D*_μ X_μ` -/
def divF (X : Fld) : Site → ℝ := fun s => ∑ μ, Ds μ (X μ) s

/-- `Dw ν X_μ` has finite support -/
theorem fs_Dw {N : ℕ} {X : Fld} (h : SupL N X) (μ ν : Fin 3) : FS (Dw N ν (X μ)) := by
  have h1 : FS (fun s => X μ (s + e ν)) := (h.fs μ).shift _
  have h2 := h.fs μ
  have := h1.sub h2
  refine FS.of_sub this (fun s hs => ?_)
  intro hz
  apply hs
  simp only [Function.mem_support, not_not] at hz
  simp only [Dw]; split_ifs
  · exact hz
  · rfl

theorem SupL.fs' {N : ℕ} {X : Fld} (h : SupL N X) (μ : Fin 3) : FS (Ds μ (X μ)) := by
  have h1 : FS (fun s => X μ (s + (-(e μ)))) := (h.fs μ).shift _
  have h2 := h1.sub (h.fs μ)
  have h3 : Ds μ (X μ) = fun s => X μ (s + (-(e μ))) - X μ s := by
    funext s; simp [Ds, sub_eq_add_neg]
  rw [h3]; exact h2

theorem fs_Ds {N : ℕ} {X : Fld} (h : SupL N X) (μ : Fin 3) : FS (Ds μ (X μ)) := by
  have h1 : FS (fun s => X μ (s + (-(e μ)))) := (h.fs μ).shift _
  have h2 := h1.sub (h.fs μ)
  have h3 : Ds μ (X μ) = fun s => X μ (s + (-(e μ))) - X μ s := by
    funext s; simp [Ds, sub_eq_add_neg]
  rw [h3]; exact h2


/-! ### sums -/

theorem fsum_add {f g : Site → ℝ} (hf : FS f) (hg : FS g) :
    ∑ᶠ s, (f s + g s) = ∑ᶠ s, f s + ∑ᶠ s, g s := finsum_add_distrib hf hg
theorem fsum_sub {f g : Site → ℝ} (hf : FS f) (hg : FS g) :
    ∑ᶠ s, (f s - g s) = ∑ᶠ s, f s - ∑ᶠ s, g s := finsum_sub_distrib hf hg
theorem fsum_cmul (c : ℝ) (f : Site → ℝ) : ∑ᶠ s, c * f s = c * ∑ᶠ s, f s := (mul_finsum f c).symm

theorem ip_comm (f g : Site → ℝ) : ip f g = ip g f := by
  unfold ip; exact finsum_congr (fun s => mul_comm _ _)

theorem nsq_eq_ip (f : Site → ℝ) : nsq f = ip f f := by
  unfold nsq ip; exact finsum_congr (fun s => sq _)

theorem nsq_sub {f g : Site → ℝ} (hf : FS f) (hg : FS g) :
    nsq (fun s => f s - g s) = nsq f + nsq g - 2 * ip f g := by
  have h1 : (fun s => (f s - g s) ^ 2) = fun s => (f s ^ 2 + g s ^ 2) - 2 * (f s * g s) := by
    funext s; ring
  unfold nsq
  rw [h1, fsum_sub (hf.mul_left f |>.add (hg.mul_left g) |> fun h => by simpa [sq] using h)
      (FS.const_mul 2 (hf.mul_left g)), fsum_add (by simpa [sq] using hf.mul_left f) (by simpa [sq] using hg.mul_left g),
    fsum_cmul]
  rfl

theorem ip_add_left {f g h : Site → ℝ} (hf : FS f) (hg : FS g) (hh : FS h) :
    ip (fun s => f s + g s) h = ip f h + ip g h := by
  unfold ip
  have : (fun s => (f s + g s) * h s) = fun s => f s * h s + g s * h s := by funext s; ring
  rw [this]; exact fsum_add (hf.mul_left h) (hg.mul_left h)

theorem ip_add_right {f g h : Site → ℝ} (hf : FS f) (hg : FS g) (hh : FS h) :
    ip h (fun s => f s + g s) = ip h f + ip h g := by
  rw [ip_comm, ip_add_left hf hg hh, ip_comm f, ip_comm g]

theorem nsq_add3 {f g h : Site → ℝ} (hf : FS f) (hg : FS g) (hh : FS h) :
    nsq (fun s => f s + g s + h s) = nsq f + nsq g + nsq h + 2 * ip f g + 2 * ip f h + 2 * ip g h := by
  have hfg := hf.add hg
  have hF := hfg.add hh
  rw [nsq_eq_ip, ip_add_left hfg hh hF, ip_add_left hf hg hF, ip_add_right hfg hh hf,
    ip_add_right hfg hh hg, ip_add_right hfg hh hh, ip_add_right hf hg hf, ip_add_right hf hg hg,
    ip_add_right hf hg hh, nsq_eq_ip f, nsq_eq_ip g, nsq_eq_ip h, ip_comm g f, ip_comm h f, ip_comm h g]
  ring


/-! ### adjointness and commutation -/

/-- `f` lives in the window `0 ≤ s_μ < N` -/
def LiveIn (N : ℕ) (μ : Fin 3) (f : Site → ℝ) : Prop := ∀ s, f s ≠ 0 → 0 ≤ s μ ∧ s μ < N

theorem SupL.live {N : ℕ} {X : Fld} (h : SupL N X) (μ : Fin 3) : LiveIn N μ (X μ) := by
  intro s hs
  have := h μ s hs
  exact ⟨(mem_Vf.mp this.1 μ).1, this.2⟩

theorem ip_Dw_adj {N : ℕ} {μ : Fin 3} {f φ : Site → ℝ} (hf : FS f) (hl : LiveIn N μ f) (hφ : FS φ) :
    ip f (Dw N μ φ) = ip (Ds μ f) φ := by
  unfold ip
  have h1 : ∀ s, f s * Dw N μ φ s = f s * φ (s + e μ) - f s * φ s := by
    intro s
    by_cases hs : f s = 0
    · simp [hs]
    · have := hl s hs
      simp only [Dw, if_pos this]; ring
  have h2 : ∀ s, Ds μ f s * φ s = f (s - e μ) * φ s - f s * φ s := by
    intro s; simp only [Ds]; ring
  have a1 : FS (fun s => f s * φ (s + e μ)) := hf.mul_left _
  have a2 : FS (fun s => f s * φ s) := hf.mul_left _
  have a3 : FS (fun s => f (s - e μ) * φ s) := FS.mul_right (fun s => f (s - e μ)) hφ
  simp_rw [h1, h2]
  rw [fsum_sub a1 a2, fsum_sub a3 a2]
  congr 1
  have := fsum_shift (fun s => f (s - e μ) * φ s) (e μ)
  simpa using this

theorem Ds_Dw_comm {N : ℕ} {μ ν : Fin 3} (h : μ ≠ ν) (f : Site → ℝ) :
    Ds μ (Dw N ν f) = Dw N ν (Ds μ f) := by
  funext s
  have hw : (0 ≤ (s - e μ) ν ∧ (s - e μ) ν < N) ↔ (0 ≤ s ν ∧ s ν < N) := by
    rw [e_ne' h.symm]
  have hs : s - e μ + e ν = s + e ν - e μ := by abel
  by_cases w : (0 ≤ s ν ∧ s ν < N)
  · simp only [Ds, Dw, if_pos w, if_pos (hw.mpr w), hs]; ring
  · simp only [Ds, Dw, if_neg w, if_neg (fun h' => w (hw.mp h'))]; ring

theorem live_Dw {N : ℕ} {μ ν : Fin 3} (h : μ ≠ ν) {f : Site → ℝ} (hl : LiveIn N μ f) :
    LiveIn N μ (Dw N ν f) := by
  intro s hs
  simp only [Dw] at hs
  split_ifs at hs with hw
  · by_cases h0 : f s = 0
    · have h1 : f (s + e ν) ≠ 0 := by
        intro h1; apply hs; rw [h1, h0]; ring
      have := hl _ h1
      rwa [e_ne h] at this
    · exact hl s h0
  · exact absurd rfl hs

theorem live_Ds {N : ℕ} {μ ν : Fin 3} (h : μ ≠ ν) {f : Site → ℝ} (hl : LiveIn N μ f) :
    LiveIn N μ (Ds ν f) := by
  intro s hs
  simp only [Ds] at hs
  by_cases h0 : f s = 0
  · have h1 : f (s - e ν) ≠ 0 := by
      intro h1; apply hs; rw [h1, h0]; ring
    have := hl _ h1
    rwa [e_ne' h] at this
  · exact hl s h0

/-- cross term: `⟨D_ν X_μ, D_μ X_ν⟩ = ⟨D*_μ X_μ, D*_ν X_ν⟩` -/
theorem cross {N : ℕ} {X : Fld} (hX : SupL N X) {μ ν : Fin 3} (h : μ ≠ ν) :
    ip (Dw N ν (X μ)) (Dw N μ (X ν)) = ip (Ds μ (X μ)) (Ds ν (X ν)) := by
  have step1 : ip (Dw N ν (X μ)) (Dw N μ (X ν)) = ip (Ds μ (Dw N ν (X μ))) (X ν) :=
    ip_Dw_adj (fs_Dw hX μ ν) (live_Dw h (hX.live μ)) (hX.fs ν)
  rw [step1, Ds_Dw_comm h, ip_comm,
    ip_Dw_adj (hX.fs ν) (hX.live ν) (fs_Ds hX μ), ip_comm]


/-! ### the identity (1) -/

theorem nsq_dpl {N : ℕ} {X : Fld} (hX : SupL N X) {μ ν : Fin 3} (h : μ ≠ ν) :
    nsq (dpl N X μ ν) = nsq (Dw N μ (X ν)) + nsq (Dw N ν (X μ)) - 2 * ip (Ds μ (X μ)) (Ds ν (X ν)) := by
  have := nsq_sub (fs_Dw hX ν μ) (fs_Dw hX μ ν)
  have h2 : dpl N X μ ν = fun s => Dw N μ (X ν) s - Dw N ν (X μ) s := rfl
  rw [h2, this, ip_comm (Dw N μ (X ν)), cross hX h]

theorem divF_eq (X : Fld) : divF X = fun s => Ds 0 (X 0) s + Ds 1 (X 1) s + Ds 2 (X 2) s := by
  funext s; simp [divF, Fin.sum_univ_three]

theorem identity1 {N : ℕ} {X : Fld} (hX : SupL N X) :
    Sdif N X + Sdiv X = Ener N X + nsq (divF X) := by
  have h01 := nsq_dpl hX (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := nsq_dpl hX (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := nsq_dpl hX (show (1 : Fin 3) ≠ 2 by decide)
  have hd := nsq_add3 (hX.fs' 0) (hX.fs' 1) (hX.fs' 2)
  rw [divF_eq, hd]
  simp only [Sdif, Sdiv, Ener, Fin.sum_univ_three]
  simp [h01, h02, h12]
  linarith

end
end Cube
end UVLean
