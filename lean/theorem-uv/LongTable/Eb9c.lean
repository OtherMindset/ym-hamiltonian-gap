/- Job Eb9, part 3: the local term of a slab as a function of `(U, θ, F)`, and its locality. No `sorry`. -/
import LongTable.Eb9b

open Finset Filter Topology UVLean.QuadBound UVLean.Curl2 UVLean.Lat3 MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt UVLean.Stmt2 UVLean.Cluster UVLean.Signed

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G) {L : ℕ} [NeZero L]

/-- the numbers of a slab -/
structure Par where
  c : ℝ
  τ : ℝ
  j : ℕ
  m : ℕ

variable (P : Par)

noncomputable def Par.κ (Lg : LieData G) (P : Par) : ℝ := P.c ^ 2 / Lg.ρ ^ 2

variable (U : Link L → G) (θ : EE L L Lg.𝔤) (F : FF L L Lg.𝔤)

/-- `f_p` -/
noncomputable def pfr (q : Sites L) (x : Link L → (Fin P.j → G)) : ℝ :=
  Bfac D Lg U P.j P.m (P.κ Lg) θ F P.c P.τ (swapU x) q
    * ∏ e ∈ linksOf (a := L) (b := L) q,
        Real.sqrt (Afac D Lg U P.j P.m (P.κ Lg) θ F (P.τ / (P.j + 1 : ℕ)) P.τ (swapU x) e) - 1

/-- the local term of the cluster expansion -/
noncomputable def ploc (p : Sites L) (k : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, TE (fun _ : Link L => br1 D (P.τ / (P.j + 1 : ℕ)) P.τ P.j)
    (pfr D Lg P U θ F) p (boxP p k) t

/-- `r_e` -/
noncomputable def prE (l : Link L) : ℝ :=
  1 / (2 * P.τ) * (1 / ((P.j + 1 : ℕ) : ℝ) * ∑ i ∈ range (P.j + 1),
    (‖xiF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i l‖ ^ 2
      - ‖θ l + ((P.j + 1 : ℕ) : ℝ) • (wU Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F (i + 1) l
          - wU Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i l)‖ ^ 2))

/-- `r_p` -/
noncomputable def prP (p : Sites L) : ℝ :=
  P.c ^ 2 / P.τ * (1 / ((P.j + 1 : ℕ) : ℝ) * Sp (P.j + 1) fun i =>
    D.f (holS (xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i) p)
      - 1 / Lg.ρ ^ 2 * ‖PhiF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i p‖ ^ 2)

/-- **the local term of a slab** -/
noncomputable def pterm (k : ℕ) (p : Sites L) : ℝ :=
  -(ploc D Lg P U θ F p k - T1abs D Lg (P.τ / (P.j + 1 : ℕ)) P.τ (P.κ Lg) P.j k)
    + (∑ μ : Fin 2, prE Lg P U θ F (p, μ)) + prP D Lg P U θ F p
    + eps Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F p / P.τ

/-- the term of a step is the term of its fields -/
theorem slabT_eq (s : Step G L) (k : ℕ) (p : Sites L) :
    slabT D Lg s k p = pterm D Lg ⟨s.c, s.τ, s.j, s.m⟩ s.U (s.θ Lg) (s.F Lg) k p := rfl

/-! ## locality -/

/-- the fields agree within `K` of `p` -/
def AgreeW (p : Sites L) (K : ℕ) (U' : Link L → G) (θ' : EE L L Lg.𝔤) (F' : FF L L Lg.𝔤) : Prop :=
  AllW p K (fun l => U l = U' l ∧ θ l = θ' l ∧ F l.1 = F' l.1)

variable {U θ F} {U' : Link L → G} {θ' : EE L L Lg.𝔤} {F' : FF L L Lg.𝔤}

theorem AgreeW.shift {p : Sites L} {K k : ℕ} (h : AgreeW Lg U θ F p K U' θ' F') (z0 : Z2)
    (h1 : |z0.1| ≤ (k : ℤ)) (h2 : |z0.2| ≤ (k : ℤ)) {K' : ℕ} (hK : K' + k ≤ K) :
    AgreeW Lg U θ F (p + pt L z0) K' U' θ' F' := by
  intro z z1 z2 μ
  have e : p + pt L z0 + pt L z = p + pt L (z0 + z) := by rw [pt_add, add_assoc]
  rw [e]
  have t1 := abs_add_le z0.1 z.1
  have t2 := abs_add_le z0.2 z.2
  refine h (z0 + z) ?_ ?_ μ
  · show |z0.1 + z.1| ≤ (K : ℤ)
    omega
  · show |z0.2 + z.2| ≤ (K : ℤ)
    omega

/-- what agreement on a window gives on the balls and at the plaquette itself -/
theorem agree_data {p : Sites L} {K n : ℕ} (hK : n + 3 ≤ K) (h : AgreeW Lg U θ F p K U' θ' F') :
    (∀ e ∈ linksOf (a := L) (b := L) p, ∀ l ∈ Ball (a := L) (b := L) e n,
        (θ l = θ' l ∧ U l = U' l ∧ ∀ q ∈ plaqOf (a := L) (b := L) l, F q = F' q))
    ∧ (∀ i ≤ P.j + 1, ∀ e ∈ linksOf (a := L) (b := L) p,
        wU Lg U (P.j + 1) n (P.κ Lg) θ F i e = wU Lg U' (P.j + 1) n (P.κ Lg) θ' F' i e)
    ∧ (∀ l ∈ linksOf (a := L) (b := L) p, U l = U' l ∧ θ l = θ' l)
    ∧ F p = F' p := by
  have plq : ∀ e ∈ linksOf (a := L) (b := L) p, ∀ l ∈ Ball (a := L) (b := L) e n,
      (θ l = θ' l ∧ U l = U' l ∧ ∀ q ∈ plaqOf (a := L) (b := L) l, F q = F' q) := by
    intro e he l hl
    obtain ⟨y, ey, y1, y2⟩ := ball_win p e he n l hl
    have el : l = (p + pt L y, l.2) := Prod.ext ey rfl
    have a := h y (by omega) (by omega) l.2
    rw [← el] at a
    refine ⟨a.2.1, a.1, fun q hq => ?_⟩
    have hq' : q ∈ plaqOf (a := L) (b := L) (p + pt L y, l.2) := by rw [← el]; exact hq
    obtain ⟨y', e', b1, b2⟩ := plaq_win p y l.2 n y1 y2 q hq'
    have c := (h y' (by omega) (by omega) 0).2.2
    have e'' : q = p + pt L y' := e'
    rw [e'']; exact c
  have self : ∀ l : Link L, l ∈ Ball (a := L) (b := L) l 0 := fun l => mem_singleton_self l
  refine ⟨plq, fun i hi e he => ?_, fun l hl => ?_, ?_⟩
  · exact w_local Lg U U' (P.j + 1) (P.κ Lg) θ θ' F F' e n (plq e he) n 0 (by omega) e (self e) i hi
  · have a := plq l hl l (ball_mono l (Nat.zero_le _) (self l))
    exact ⟨a.2.1, a.1⟩
  · have a := (h (0, 0) (by simp) (by simp) 0).2.2
    have o : p + pt L (0, 0) = p := by simp [pt, Prod.ext_iff]
    simpa only [o] using a

theorem zF_agree {p : Sites L} {K : ℕ} (hK : P.m + 1 + 3 ≤ K) (h : AgreeW Lg U θ F p K U' θ' F')
    (i : ℕ) (hi : i ≤ P.j + 1) (l : Link L) (hl : l ∈ linksOf (a := L) (b := L) p) :
    zF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i l = zF Lg U' (P.j + 1) (P.m + 1) (P.κ Lg) θ' F' i l := by
  obtain ⟨-, w, pl, -⟩ := agree_data Lg P hK h
  unfold zF
  simp only [PiLp.add_apply, PiLp.smul_apply]
  rw [(pl l hl).2, w i hi l hl]

theorem xF_agree {p : Sites L} {K : ℕ} (hK : P.m + 1 + 3 ≤ K) (h : AgreeW Lg U θ F p K U' θ' F')
    (i : ℕ) (hi : i ≤ P.j + 1) (l : Link L) (hl : l ∈ linksOf (a := L) (b := L) p) :
    xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i l = xF Lg U' (P.j + 1) (P.m + 1) (P.κ Lg) θ' F' i l := by
  obtain ⟨-, -, pl, -⟩ := agree_data Lg P hK h
  unfold xF
  rw [(pl l hl).1, zF_agree Lg P hK h i hi l hl]

theorem xiF_agree {p : Sites L} {K : ℕ} (hK : P.m + 1 + 3 ≤ K) (h : AgreeW Lg U θ F p K U' θ' F')
    (i : ℕ) (hi : i < P.j + 1) (l : Link L) (hl : l ∈ linksOf (a := L) (b := L) p) :
    xiF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i l = xiF Lg U' (P.j + 1) (P.m + 1) (P.κ Lg) θ' F' i l := by
  unfold xiF
  rw [xF_agree Lg P hK h i hi.le l hl, xF_agree Lg P hK h (i + 1) hi l hl]

theorem PhiF_agree {p : Sites L} {K : ℕ} (hK : P.m + 1 + 3 ≤ K) (h : AgreeW Lg U θ F p K U' θ' F')
    (n i : ℕ) (hn : n + 3 ≤ K) (hi : i ≤ P.j + 1) :
    PhiF Lg U (P.j + 1) n (P.κ Lg) θ F i p = PhiF Lg U' (P.j + 1) n (P.κ Lg) θ' F' i p := by
  obtain ⟨-, w, pl, Fp⟩ := agree_data Lg P hn h
  unfold PhiF
  have c1 : curlU Lg U θ p = curlU Lg U' θ' p :=
    curl_congr Lg U U' _ _ p (fun l hl => (pl l hl).1) (fun l hl => (pl l hl).2)
  have c2 : curlU Lg U (wG (curlU Lg U) (P.j + 1) n (P.κ Lg) θ F i) p
      = curlU Lg U' (wG (curlU Lg U') (P.j + 1) n (P.κ Lg) θ' F' i) p :=
    curl_congr Lg U U' _ _ p (fun l hl => (pl l hl).1) (fun l hl => w i hi l hl)
  simp only [PiLp.add_apply, PiLp.smul_apply]
  rw [Fp, c1, c2]

theorem pfr_agree {p : Sites L} {K : ℕ} (hK : P.m + 1 + 3 ≤ K) (h : AgreeW Lg U θ F p K U' θ' F') :
    pfr D Lg P U θ F p = pfr D Lg P U' θ' F' p := by
  obtain ⟨-, w, pl, -⟩ := agree_data Lg P hK h
  funext x
  have hA : ∀ l ∈ linksOf (a := L) (b := L) p,
      Afac D Lg U P.j P.m (P.κ Lg) θ F (P.τ / (P.j + 1 : ℕ)) P.τ (swapU x) l
        = Afac D Lg U' P.j P.m (P.κ Lg) θ' F' (P.τ / (P.j + 1 : ℕ)) P.τ (swapU x) l := by
    intro l hl
    have e1 : ∀ i ∈ range (P.j + 1),
        xiF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i l = xiF Lg U' (P.j + 1) (P.m + 1) (P.κ Lg) θ' F' i l :=
      fun i hi => xiF_agree Lg P hK h i (mem_range.1 hi) l hl
    have e2 : LamE Lg U P.j P.m (P.κ Lg) θ F P.τ (swapU x) l
        = LamE Lg U' P.j P.m (P.κ Lg) θ' F' P.τ (swapU x) l := by
      unfold LamE
      refine congrArg _ (sum_congr rfl fun i hi => ?_)
      have hi' := mem_Ioo.1 hi
      rw [w (i + 1) (by omega) l hl, w i (by omega) l hl, w (i - 1) (by omega) l hl]
    unfold Afac
    rw [e2]
    refine congr (congrArg _ (prod_congr rfl fun i hi => by rw [e1 i hi])) (congrArg _ ?_)
    refine congrArg (· - _) (congrArg _ (congrArg _ (sum_congr rfl fun i hi => by rw [e1 i hi])))
  have hB : Bfac D Lg U P.j P.m (P.κ Lg) θ F P.c P.τ (swapU x) p
      = Bfac D Lg U' P.j P.m (P.κ Lg) θ' F' P.c P.τ (swapU x) p := by
    have hol1 : ∀ i ≤ P.j + 1, ∀ y : Link L → G,
        holS (xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i * y) p
          = holS (xF Lg U' (P.j + 1) (P.m + 1) (P.κ Lg) θ' F' i * y) p := by
      intro i hi y
      have q : ∀ l ∈ linksOf (a := L) (b := L) p,
          (xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i * y) l
            = (xF Lg U' (P.j + 1) (P.m + 1) (P.κ Lg) θ' F' i * y) l :=
        fun l hl => by rw [Pi.mul_apply, Pi.mul_apply, xF_agree Lg P hK h i hi l hl]
      unfold holS
      rw [q (p, 0) (by simp [linksOf]), q (p + e0, 1) (by simp [linksOf]),
        q (p + e1, 0) (by simp [linksOf]), q (p, 1) (by simp [linksOf])]
    have hol2 : ∀ i ≤ P.j + 1,
        holS (xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i) p
          = holS (xF Lg U' (P.j + 1) (P.m + 1) (P.κ Lg) θ' F' i) p := by
      intro i hi
      have := hol1 i hi 1
      rwa [mul_one, mul_one] at this
    have eL : LamP Lg U P.j P.m (P.κ Lg) θ F P.τ (swapU x) p
        = LamP Lg U' P.j P.m (P.κ Lg) θ' F' P.τ (swapU x) p := by
      unfold LamP Sp
      refine congrArg _ (congrArg _ (sum_congr rfl fun i hi => ?_))
      have hi' := mem_range.1 hi
      beta_reduce
      rw [PhiF_agree Lg P hK h P.m i (by omega) (by omega),
        curl_congr Lg U U' _ _ p (fun l hl => (pl l hl).1) (fun l _ => rfl)]
    unfold Bfac Sp
    rw [eL]
    refine congrArg Real.exp (congrArg (· + _) (congrArg _ (congrArg _ (sum_congr rfl fun i hi => ?_))))
    have hi' := mem_range.1 hi
    beta_reduce
    rw [hol1 i (by omega), hol2 i (by omega)]
  unfold pfr
  rw [hB, prod_congr rfl fun l hl => by rw [hA l hl]]

open Classical in
theorem TE_eqOn {I P' : Type} [Fintype I] {α : I → Type} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f g : P' → (∀ i, α i) → ℝ) (p : P') (S : Finset P') (s : ℝ)
    (hp : f p = g p) (hS : ∀ q ∈ S, f q = g q) : TE μ f p S s = TE μ g p S s := by
  unfold TE ZE
  refine congr (congrArg _ ?_) ?_
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [hp, prod_congr rfl fun q hq => by rw [hS q ((Finset.mem_erase.1 hq).2)]]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [prod_congr rfl fun q hq => by rw [hS q hq]]

theorem ploc_agree {p : Sites L} {K k : ℕ} (hK : k + P.m + 1 + 3 ≤ K) (h : AgreeW Lg U θ F p K U' θ' F') :
    ploc D Lg P U θ F p k = ploc D Lg P U' θ' F' p k := by
  have H : ∀ q ∈ boxP p k, pfr D Lg P U θ F q = pfr D Lg P U' θ' F' q := by
    intro q hq
    obtain ⟨a, b, ha, hb, e⟩ := (mem_boxP p q k).1 hq
    have eq : q = p + pt L (((a : ℤ) - k), ((b : ℤ) - k)) := by
      rw [e]; unfold pt
      refine Prod.ext ?_ ?_
      · show p.1 + (a : ZMod L) - (k : ZMod L) = p.1 + (((a : ℤ) - k : ℤ) : ZMod L)
        push_cast; ring
      · show p.2 + (b : ZMod L) - (k : ZMod L) = p.2 + (((b : ℤ) - k : ℤ) : ZMod L)
        push_cast; ring
    rw [eq]
    refine pfr_agree D Lg P (K := K - k) (by omega) (h.shift Lg _ (k := k) ?_ ?_ (by omega))
    · show |(a : ℤ) - k| ≤ (k : ℤ)
      rw [abs_le]; omega
    · show |(b : ℤ) - k| ≤ (k : ℤ)
      rw [abs_le]; omega
  have pm : p ∈ boxP p k := by
    refine (mem_boxP p p k).2 ⟨k, k, by omega, by omega, ?_⟩
    refine Prod.ext ?_ ?_ <;> simp
  unfold ploc
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact TE_eqOn _ _ _ _ _ _ (H p pm) H

theorem pterm_agree {p : Sites L} {K k : ℕ} (hK : k + P.m + 1 + 3 ≤ K) (h : AgreeW Lg U θ F p K U' θ' F') :
    pterm D Lg P U θ F k p = pterm D Lg P U' θ' F' k p := by
  have h3 : P.m + 1 + 3 ≤ K := by omega
  obtain ⟨-, w, pl, -⟩ := agree_data Lg P h3 h
  have hE : ∀ μ : Fin 2, prE Lg P U θ F (p, μ) = prE Lg P U' θ' F' (p, μ) := by
    intro μ
    have hl : ((p, μ) : Link L) ∈ linksOf (a := L) (b := L) p := by fin_cases μ <;> simp [linksOf]
    unfold prE
    refine congrArg _ (congrArg _ (sum_congr rfl fun i hi => ?_))
    have hi' := mem_range.1 hi
    rw [xiF_agree Lg P h3 h i hi' _ hl, (pl _ hl).2, w (i + 1) (by omega) _ hl, w i (by omega) _ hl]
  have hP' : prP D Lg P U θ F p = prP D Lg P U' θ' F' p := by
    unfold prP Sp
    refine congrArg _ (congrArg _ (sum_congr rfl fun i hi => ?_))
    have hi' := mem_range.1 hi
    have q : ∀ l ∈ linksOf (a := L) (b := L) p,
        xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i l = xF Lg U' (P.j + 1) (P.m + 1) (P.κ Lg) θ' F' i l :=
      fun l hl => xF_agree Lg P h3 h i (by omega) l hl
    have eh : holS (xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i) p
        = holS (xF Lg U' (P.j + 1) (P.m + 1) (P.κ Lg) θ' F' i) p := by
      unfold holS
      rw [q (p, 0) (by simp [linksOf]), q (p + e0, 1) (by simp [linksOf]),
        q (p + e1, 0) (by simp [linksOf]), q (p, 1) (by simp [linksOf])]
    beta_reduce
    rw [eh, PhiF_agree Lg P h3 h (P.m + 1) i (by omega) (by omega)]
  unfold pterm
  rw [ploc_agree D Lg P hK h, sum_congr rfl fun μ _ => hE μ, hP',
    eps_local Lg U U' (P.j + 1) (P.m + 1) (P.κ Lg) θ θ' F F' p K (by omega) h]

end
end UVLean.Eb
