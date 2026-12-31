/- Job Eb9, part 7: the local term on a small torus equals the term of the pulled-back fields on a
larger one. No `sorry`. -/
import LongTable.Eb9f

open Finset Filter Topology UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3 MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt UVLean.Stmt2 UVLean.Cluster UVLean.Signed

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G) {M N : ℕ} [NeZero M] [NeZero N]

/-- reduction of sites modulo the smaller period -/
def rr (h : N ∣ M) : Sites M →+ Sites N :=
  (ZMod.castHom h (ZMod N)).toAddMonoidHom.prodMap (ZMod.castHom h (ZMod N)).toAddMonoidHom

/-- the covering map on sites, followed by a translation -/
def ra (h : N ∣ M) (t : Sites N) (q : Sites M) : Sites N := rr h q + t

/-- the same on links -/
def rl (h : N ∣ M) (t : Sites N) (l : Link M) : Link N := (ra h t l.1, l.2)

theorem rr_e0 (h : N ∣ M) : rr h (e0 : Sites M) = e0 := by
  refine Prod.ext ?_ ?_
  · exact map_one (ZMod.castHom h (ZMod N))
  · exact map_zero (ZMod.castHom h (ZMod N))

theorem rr_e1 (h : N ∣ M) : rr h (e1 : Sites M) = e1 := by
  refine Prod.ext ?_ ?_
  · exact map_zero (ZMod.castHom h (ZMod N))
  · exact map_one (ZMod.castHom h (ZMod N))

theorem rr_pt (h : N ∣ M) (z : Z2) : rr h (pt M z) = pt N z := by
  refine Prod.ext ?_ ?_
  · exact map_intCast (ZMod.castHom h (ZMod N)) z.1
  · exact map_intCast (ZMod.castHom h (ZMod N)) z.2

theorem ra_e0 (h : N ∣ M) (t : Sites N) (q : Sites M) : ra h t (q + e0) = ra h t q + e0 := by
  unfold ra; rw [map_add, rr_e0, add_right_comm]

theorem ra_e1 (h : N ∣ M) (t : Sites N) (q : Sites M) : ra h t (q + e1) = ra h t q + e1 := by
  unfold ra; rw [map_add, rr_e1, add_right_comm]

theorem ra_s0 (h : N ∣ M) (t : Sites N) (q : Sites M) : ra h t (q - e0) = ra h t q - e0 := by
  unfold ra; rw [map_sub, rr_e0, sub_add_eq_add_sub]

theorem ra_s1 (h : N ∣ M) (t : Sites N) (q : Sites M) : ra h t (q - e1) = ra h t q - e1 := by
  unfold ra; rw [map_sub, rr_e1, sub_add_eq_add_sub]

theorem ra_pt (h : N ∣ M) (t : Sites N) (q : Sites M) (z : Z2) :
    ra h t (q + pt M z) = ra h t q + pt N z := by
  unfold ra; rw [map_add, rr_pt, add_right_comm]

theorem pt_inj {K : ℕ} (hN : 2 * K < N) (z z' : Z2) (h1 : |z.1| ≤ (K : ℤ)) (h2 : |z.2| ≤ (K : ℤ))
    (h1' : |z'.1| ≤ (K : ℤ)) (h2' : |z'.2| ≤ (K : ℤ)) (e : pt N z = pt N z') : z = z' := by
  have key : ∀ a b : ℤ, |a| ≤ (K : ℤ) → |b| ≤ (K : ℤ) → (a : ZMod N) = (b : ZMod N) → a = b := by
    intro a b ha hb h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    have : |b - a| < (N : ℤ) := by
      have := abs_sub b a
      have : (2 * K : ℤ) < N := by exact_mod_cast hN
      omega
    have := Int.eq_zero_of_abs_lt_dvd h this
    omega
  exact Prod.ext (key _ _ h1 h1' (congrArg Prod.fst e)) (key _ _ h2 h2' (congrArg Prod.snd e))

/-- the covering as a symmetry -/
noncomputable def coverSym (hd : N ∣ M) (t : Sites N) (hN : 1 < N) (U : Link N → G) : Sym D Lg U (M := M) where
  lk := rl hd t
  r := ra hd t
  Φ _ := LinearIsometryEquiv.refl ℝ _
  Ψ _ := LinearIsometryEquiv.refl ℝ _
  σ _ u := u
  h _ := MonoidHom.id G
  σ_mul _ _ _ := rfl
  h_cont _ := continuous_id
  h_expo _ _ := rfl
  h_p _ _ _ := rfl
  h_f y p := by
    have e : holS (fun l => y (rl hd t l)) p = holS y (ra hd t p) := by
      simp only [holS, rl, ra_e0, ra_e1]
    exact congrArg D.f e
  h_prod g p := by
    have : Fact (1 < N) := ⟨hN⟩
    have e : linksOf (a := N) (b := N) (ra hd t p) = (linksOf (a := M) (b := M) p).image (rl hd t) := by
      simp only [linksOf, image_insert, image_singleton, rl, ra_e0, ra_e1]
    have n0 : (e0 : Sites N) ≠ 0 := fun h => one_ne_zero (α := ZMod N) (congrArg Prod.fst h)
    have n1 : (e1 : Sites N) ≠ 0 := fun h => one_ne_zero (α := ZMod N) (congrArg Prod.snd h)
    rw [e, prod_image]
    intro a ha b hb hab
    have h1 : ra hd t a.1 = ra hd t b.1 := (Prod.ext_iff.1 hab).1
    have h2 : a.2 = b.2 := (Prod.ext_iff.1 hab).2
    simp only [linksOf, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | exact absurd h2 (show (0 : Fin 2) ≠ 1 by decide)
      | exact absurd h2 (show (1 : Fin 2) ≠ 0 by decide)
      | (simp only [ra_e0, ra_e1] at h1
         first
         | exact absurd (left_eq_add.1 h1) n0
         | exact absurd (left_eq_add.1 h1) n1
         | exact absurd (add_eq_left.1 h1) n0
         | exact absurd (add_eq_left.1 h1) n1)
  curl v := by
    ext p
    show curlU Lg (fun l => U (rl hd t l)) (pbE Lg (rl hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) v) p
      = curlU Lg U v (ra hd t p)
    show Lg.Ad (U (rl hd t (p, 0))) (v (rl hd t (p, 0)))
        + Lg.Ad (U (rl hd t (p, 0)) * U (rl hd t (p + e0, 1))) (v (rl hd t (p + e0, 1)))
        - Lg.Ad (U (rl hd t (p, 0)) * U (rl hd t (p + e0, 1))) (v (rl hd t (p + e1, 0)))
        - Lg.Ad (U (rl hd t (p, 0)) * U (rl hd t (p + e0, 1)) * (U (rl hd t (p + e1, 0)))⁻¹)
            (v (rl hd t (p, 1)))
      = Lg.Ad (U (ra hd t p, 0)) (v (ra hd t p, 0))
        + Lg.Ad (U (ra hd t p, 0) * U (ra hd t p + e0, 1)) (v (ra hd t p + e0, 1))
        - Lg.Ad (U (ra hd t p, 0) * U (ra hd t p + e0, 1)) (v (ra hd t p + e1, 0))
        - Lg.Ad (U (ra hd t p, 0) * U (ra hd t p + e0, 1) * (U (ra hd t p + e1, 0))⁻¹) (v (ra hd t p, 1))
    simp only [rl, ra_e0, ra_e1]
  adj w := by
    have e : ∀ {L : ℕ} [NeZero L] (V : Link L → G) (w : FF L L Lg.𝔤) (l : Link L),
        Ls (curlU Lg V) w l
          = adjFn (fun y => Lg.Ad (V (y, 0))) (fun y => Lg.Ad (V (y, 0) * V (y + e0, 1)))
              (fun y => Lg.Ad (V (y, 0) * V (y + e0, 1)))
              (fun y => Lg.Ad (V (y, 0) * V (y + e0, 1) * (V (y + e1, 0))⁻¹)) w l := by
      intro L _ V w l
      unfold curlU
      rw [Ls_eq]
    ext l
    rw [e]
    show _ = Ls (curlU Lg U) w (rl hd t l)
    rw [e]
    unfold adjFn
    have h2 : (rl hd t l).2 = l.2 := rfl
    have h1 : (rl hd t l).1 = ra hd t l.1 := rfl
    rw [h1, h2]
    have pb : ∀ q, (pbF Lg (ra hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) w) q = w (ra hd t q) :=
      fun _ => rfl
    by_cases h : l.2 = 0
    · rw [ite_eq_left h, ite_eq_left h]
      simp only [pb, ad_symm, rl, ra_e0, ra_e1, ra_s0, ra_s1]
    · rw [ite_eq_right h, ite_eq_right h]
      simp only [pb, ad_symm, rl, ra_e0, ra_e1, ra_s0, ra_s1]

/-- `pfr` reads only the bridges of the four links of its plaquette -/
theorem pfr_dep (P : Par) (U : Link M → G) (θ : EE M M Lg.𝔤) (F : FF M M Lg.𝔤) (q : Sites M)
    (x y : Link M → (Fin P.j → G)) (h : ∀ e ∈ linksOf (a := M) (b := M) q, x e = y e) :
    pfr D Lg P U θ F q x = pfr D Lg P U θ F q y := by
  have hu : ∀ e ∈ linksOf (a := M) (b := M) q, ∀ i : ℕ, uext (swapU x) i e = uext (swapU y) i e := by
    intro e he i
    cases i with
    | zero => rfl
    | succ n =>
      simp only [uext]
      split
      · show x e _ = y e _
        rw [h e he]
      · rfl
  have m0 : (q, (0 : Fin 2)) ∈ linksOf (a := M) (b := M) q := by simp [linksOf]
  have m1 : (q + e0, (1 : Fin 2)) ∈ linksOf (a := M) (b := M) q := by simp [linksOf]
  have m2 : (q + e1, (0 : Fin 2)) ∈ linksOf (a := M) (b := M) q := by simp [linksOf]
  have m3 : (q, (1 : Fin 2)) ∈ linksOf (a := M) (b := M) q := by simp [linksOf]
  have hA : ∀ e ∈ linksOf (a := M) (b := M) q,
      Afac D Lg U P.j P.m (P.κ Lg) θ F (P.τ / (P.j + 1 : ℕ)) P.τ (swapU x) e
        = Afac D Lg U P.j P.m (P.κ Lg) θ F (P.τ / (P.j + 1 : ℕ)) P.τ (swapU y) e := by
    intro e he
    have hy : ∀ i, yF Lg (swapU x) i e = yF Lg (swapU y) i e := fun i =>
      congrArg Lg.Log (hu e he i)
    unfold Afac LamE
    refine congr (congrArg _ (prod_congr rfl fun i _ => by rw [hu e he, hu e he])) ?_
    refine congrArg _ (congrArg _ (congrArg _ (sum_congr rfl fun i _ => ?_)))
    beta_reduce
    rw [hy]
  have hB : Bfac D Lg U P.j P.m (P.κ Lg) θ F P.c P.τ (swapU x) q
      = Bfac D Lg U P.j P.m (P.κ Lg) θ F P.c P.τ (swapU y) q := by
    have hhol : ∀ (V : Link M → G) (i : ℕ),
        holS (V * uext (swapU x) i) q = holS (V * uext (swapU y) i) q := by
      intro V i
      unfold holS
      simp only [Pi.mul_apply, hu _ m0, hu _ m1, hu _ m2, hu _ m3]
    have hc : ∀ i, curlU Lg U (yF Lg (swapU x) i) q = curlU Lg U (yF Lg (swapU y) i) q := by
      intro i
      refine curl_congr Lg U U _ _ q (fun _ _ => rfl) (fun e he => ?_)
      exact congrArg Lg.Log (hu e he i)
    unfold Bfac LamP Sp
    refine congrArg Real.exp (congr (congrArg _ (congrArg _ (congrArg _
      (sum_congr rfl fun i _ => ?_)))) (congrArg _ (congrArg _ (sum_congr rfl fun i _ => ?_))))
    · beta_reduce
      rw [hhol]
    · beta_reduce
      rw [hc]
  unfold pfr
  rw [hB, prod_congr rfl fun e he => by rw [hA e he]]

theorem T2_cover (hd : N ∣ M) (t : Sites N) (U : Link N → G) (x : Sites M) (d : Z2) :
    T2 (fun l => U (rl hd t l)) x d = T2 U (ra hd t x) d := by
  have sg : ∀ (w : Sites M) (μ : Fin 2) (k : ℤ),
      seg2 (fun l => U (rl hd t l)) w μ k = seg2 U (ra hd t w) μ k := by
    intro w μ k
    have e : rr hd (eμ μ : Sites M) = eμ μ := by
      unfold eμ
      split
      · exact rr_e0 hd
      · exact rr_e1 hd
    have e1 : ∀ j : ℕ, ra hd t (w + j • eμ μ) = ra hd t w + j • eμ μ := fun j => by
      unfold ra; rw [map_add, map_nsmul, e, add_right_comm]
    have e2 : ∀ j : ℕ, ra hd t (w - j • eμ μ) = ra hd t w - j • eμ μ := fun j => by
      unfold ra; rw [map_sub, map_nsmul, e, sub_add_eq_add_sub]
    unfold seg2
    simp only [rl, e1, e2]
  have rw2 : ∀ (x : Sites M) (d : Z2), raw2 (fun l => U (rl hd t l)) x d = raw2 U (ra hd t x) d := by
    intro x d
    unfold raw2
    rw [sg, sg, ra_pt]
  unfold T2
  rw [rw2, rw2, ra_pt]

/-- **the price `ε` pulls back** -/
theorem eps_cover (hd : N ∣ M) (t : Sites N) (hN : 1 < N) (U : Link N → G) (S n : ℕ) (κ : ℝ)
    (θ : EE N N Lg.𝔤) (F : FF N N Lg.𝔤) (D : Gauge G) (p : Sites M) :
    eps Lg (fun l => U (rl hd t l)) S n κ (pbE Lg (rl hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) θ)
        (pbF Lg (ra hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) F) p
      = eps Lg U S n κ θ F (ra hd t p) := by
  let A := coverSym D Lg hd t hN U
  have w : ∀ i l, wU Lg (fun l => U (rl hd t l)) S n κ
        (pbE Lg (rl hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) θ)
        (pbF Lg (ra hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) F) i l
      = wU Lg U S n κ θ F i (rl hd t l) := fun i l =>
    congrArg (fun v : EE M M Lg.𝔤 => v l) (A.w θ F S n κ i)
  have vt : ∀ i l, vT Lg (fun l => U (rl hd t l)) S n κ
        (pbE Lg (rl hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) θ)
        (pbF Lg (ra hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) F) i l
      = vT Lg U S n κ θ F i (rl hd t l) := fun i l => by
    unfold vT
    rw [w, w]
    rfl
  have pt' : ∀ i p, pT Lg (fun l => U (rl hd t l)) S n κ
        (pbE Lg (rl hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) θ)
        (pbF Lg (ra hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) F) i p
      = pT Lg U S n κ θ F i (ra hd t p) := fun i p => by
    have e : ((i : ℝ) / S) • (pbE Lg (rl hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) θ)
          + wU Lg (fun l => U (rl hd t l)) S n κ
              (pbE Lg (rl hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) θ)
              (pbF Lg (ra hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) F) i
        = pbE Lg (rl hd t) (fun _ => LinearIsometryEquiv.refl ℝ _)
            (((i : ℝ) / S) • θ + wU Lg U S n κ θ F i) := by
      rw [map_add, map_smul]
      refine congrArg _ ?_
      ext l
      exact w i l
    unfold pT
    rw [e]
    have c := congrArg (fun v : FF M M Lg.𝔤 => v p)
      (A.curl (((i : ℝ) / S) • θ + wU Lg U S n κ θ F i))
    exact congrArg (F (ra hd t p) + ·) c
  have qq : qd Lg (fun l => U (rl hd t l)) S n κ
        (pbE Lg (rl hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) θ)
        (pbF Lg (ra hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) F) p
      = qd Lg U S n κ θ F (ra hd t p) := by
    unfold qd
    refine congr (congrArg _ (congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun μ _ => ?_)))
      (congrArg _ (congrArg (Sp S) (funext fun i => by rw [pt'])))
    rw [vt]
    rfl
  have bb : ∀ I J x d, br Lg (fun l => U (rl hd t l))
        (pbE Lg (rl hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) θ)
        (pbF Lg (ra hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) F) I J x d
      = br Lg U θ F I J (ra hd t x) d := fun I J x d => by
    have f : ∀ x I, fI Lg (fun l => U (rl hd t l))
        (pbE Lg (rl hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) θ)
        (pbF Lg (ra hd t) (fun _ => LinearIsometryEquiv.refl ℝ _) F) x I
        = fI Lg U θ F (ra hd t x) I := by
      intro x I
      fin_cases I <;> rfl
    unfold br
    rw [f, f, T2_cover, ra_pt]
  unfold eps kp
  rw [qq]
  simp only [bb, ra_pt]

end
end UVLean.Eb

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt UVLean.Stmt2 UVLean.Cluster UVLean.Signed

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G) {M N : ℕ} [NeZero M] [NeZero N]

/-- **the cluster term pulls back** -/
theorem ploc_cover (hd : N ∣ M) (t₀ : Sites N) (P : Par) (U : Link N → G) (θ : EE N N Lg.𝔤) (F : FF N N Lg.𝔤)
    (hA : AdMeas Lg) (hK : KernelFacts D) (hf : Continuous D.f)
    (hfc : ∀ g h : G, D.f (h * g * h⁻¹) = D.f g) (hτ : 0 < P.τ) (p : Sites M) (k : ℕ)
    (hN : 2 * (k + 1) < N) :
    ploc D Lg P (fun l => U (rl hd t₀ l))
        (pbE Lg (rl hd t₀) (fun _ => LinearIsometryEquiv.refl ℝ _) θ)
        (pbF Lg (ra hd t₀) (fun _ => LinearIsometryEquiv.refl ℝ _) F) p k
      = ploc D Lg P U θ F (ra hd t₀ p) k := by
  classical
  have hN1 : 1 < N := by omega
  set V : Link M → G := fun l => U (rl hd t₀ l) with hV
  set θ' := pbE Lg (rl hd t₀) (fun _ => LinearIsometryEquiv.refl ℝ _) θ with hθ'
  set F' := pbF Lg (ra hd t₀) (fun _ => LinearIsometryEquiv.refl ℝ _) F with hF'
  have hδ : 0 < P.τ / ((P.j + 1 : ℕ) : ℝ) := by positivity
  have hτ' : P.τ = ((P.j + 1 : ℕ) : ℝ) * (P.τ / ((P.j + 1 : ℕ) : ℝ)) := by field_simp
  have := br1_prob (j := P.j) hK hδ (τ := P.τ) hτ'
  set ν := br1 D (P.τ / (P.j + 1 : ℕ)) P.τ P.j with hν
  let W : Finset (Link M) := ((Win (k + 1)).image fun z => p + pt M z) ×ˢ (univ : Finset (Fin 2))
  let ιM : W → Link M := Subtype.val
  let ιN : W → Link N := fun l => rl hd t₀ l.1
  have mW : ∀ l : Link M, l ∈ W ↔ ∃ z : Z2, |z.1| ≤ ((k + 1 : ℕ) : ℤ) ∧ |z.2| ≤ ((k + 1 : ℕ) : ℤ)
      ∧ l.1 = p + pt M z := by
    intro l
    simp only [W, mem_product, mem_image, mem_univ, and_true, mem_Win]
    constructor
    · rintro ⟨z, ⟨a, b⟩, e⟩
      exact ⟨z, a, b, e.symm⟩
    · rintro ⟨z, a, b, e⟩
      exact ⟨z, ⟨a, b⟩, e.symm⟩
  have injN : Function.Injective ιN := by
    intro a b h
    obtain ⟨z, z1, z2, ez⟩ := (mW a.1).1 a.2
    obtain ⟨z', z1', z2', ez'⟩ := (mW b.1).1 b.2
    have h1 : ra hd t₀ a.1.1 = ra hd t₀ b.1.1 := (Prod.ext_iff.1 h).1
    have h2 : a.1.2 = b.1.2 := (Prod.ext_iff.1 h).2
    rw [ez, ez', ra_pt, ra_pt, add_left_cancel_iff] at h1
    have := pt_inj (K := k + 1) hN z z' z1 z2 z1' z2' h1
    exact Subtype.ext (Prod.ext (by rw [ez, ez', this]) h2)
  have box : ∀ q ∈ boxP p k, ∀ e ∈ linksOf (a := M) (b := M) q, e ∈ W := by
    intro q hq e he
    obtain ⟨a, b, ha, hb, eq⟩ := (mem_boxP p q k).1 hq
    have eq' : q = p + pt M (((a : ℤ) - k), ((b : ℤ) - k)) := by
      rw [eq]; unfold pt
      refine Prod.ext ?_ ?_
      · show p.1 + (a : ZMod M) - (k : ZMod M) = p.1 + (((a : ℤ) - k : ℤ) : ZMod M)
        push_cast; ring
      · show p.2 + (b : ZMod M) - (k : ZMod M) = p.2 + (((b : ℤ) - k : ℤ) : ZMod M)
        push_cast; ring
    obtain ⟨z, ez, z1, z2⟩ := self_links q e he
    refine (mW e).2 ⟨(((a : ℤ) - k), ((b : ℤ) - k)) + z, ?_, ?_, ?_⟩
    · have := abs_add_le ((a : ℤ) - k) z.1
      have : |(a : ℤ) - k| ≤ k := by rw [abs_le]; omega
      show |(a : ℤ) - k + z.1| ≤ _
      push_cast; omega
    · have := abs_add_le ((b : ℤ) - k) z.2
      have : |(b : ℤ) - k| ≤ k := by rw [abs_le]; omega
      show |(b : ℤ) - k + z.2| ≤ _
      push_cast; omega
    · rw [ez, pt_add, ← add_assoc, ← eq']
  let ext : (W → (Fin P.j → G)) → (Link M → (Fin P.j → G)) :=
    fun z l => if h : l ∈ W then z ⟨l, h⟩ else fun _ => 1
  have mext : Measurable ext := by
    refine measurable_pi_iff.2 fun l => ?_
    by_cases h : l ∈ W
    · simp only [ext, dif_pos h]
      exact measurable_pi_apply _
    · simp only [ext, dif_neg h]
      exact measurable_const
  let P0 := boxP p k
  let f0 : P0 → (W → (Fin P.j → G)) → ℝ := fun q z => pfr D Lg P V θ' F' q.1 (ext z)
  have mf0 : ∀ q, Measurable (f0 q) := fun q =>
    m_pfr D Lg P hA hK hf hτ (U := fun _ => V) (θ := fun _ => θ') (F := fun _ => F')
      measurable_const (fun _ => measurable_const) (fun _ => measurable_const) mext q.1
  have fM : ∀ (q : P0) (y : Link M → (Fin P.j → G)),
      pfr D Lg P V θ' F' q.1 y = f0 q (y ∘ ιM) := by
    intro q y
    refine pfr_dep D Lg P V θ' F' q.1 _ _ fun e he => ?_
    simp only [ext, dif_pos (box q.1 q.2 e he)]
    rfl
  let A := coverSym D Lg hd t₀ hN1 U
  have fN : ∀ (q : P0) (x : Link N → (Fin P.j → G)),
      pfr D Lg P U θ F (ra hd t₀ q.1) x = f0 q (x ∘ ιN) := by
    intro q x
    have t := A.pfr_eq P θ F hfc (A.xi_of P θ F fun _ _ _ => rfl) x (fun _ _ => rfl) q.1
    have t' : pfr D Lg P V θ' F' q.1 (fun l => x (rl hd t₀ l)) = pfr D Lg P U θ F (ra hd t₀ q.1) x := t
    rw [← t']
    refine pfr_dep D Lg P V θ' F' q.1 _ _ fun e he => ?_
    simp only [ext, dif_pos (box q.1 q.2 e he)]
    rfl
  have pm : p ∈ boxP p k := self_mem_boxP p k
  let p0 : P0 := ⟨p, pm⟩
  have imM : (univ : Finset P0).image (fun q => q.1) = boxP p k := by
    ext q
    simp only [P0, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨a, e⟩ => e ▸ a.2, fun h => ⟨⟨q, h⟩, rfl⟩⟩
  have imN : (univ : Finset P0).image (fun q => ra hd t₀ q.1) = boxP (ra hd t₀ p) k := by
    have e : boxP (ra hd t₀ p) k = (boxP p k).image (ra hd t₀) := by
      unfold boxP
      rw [image_image]
      refine image_congr fun m _ => ?_
      refine Prod.ext ?_ ?_
      · show (ZMod.castHom hd (ZMod N)) p.1 + t₀.1 + (m.1 : ZMod N) - k
          = (ZMod.castHom hd (ZMod N)) (p.1 + (m.1 : ZMod M) - k) + t₀.1
        rw [map_sub, map_add, map_natCast, map_natCast]; ring
      · show (ZMod.castHom hd (ZMod N)) p.2 + t₀.2 + (m.2 : ZMod N) - k
          = (ZMod.castHom hd (ZMod N)) (p.2 + (m.2 : ZMod M) - k) + t₀.2
        rw [map_sub, map_add, map_natCast, map_natCast]; ring
    rw [e, ← imM, image_image]
    rfl
  have injφN : Function.Injective fun q : P0 => ra hd t₀ q.1 := by
    intro a b h
    have key : ∀ q ∈ boxP p k, ∃ z : Z2, |z.1| ≤ ((k + 1 : ℕ) : ℤ) ∧ |z.2| ≤ ((k + 1 : ℕ) : ℤ)
        ∧ q = p + pt M z := by
      intro q hq
      have : (q, (0 : Fin 2)) ∈ linksOf (a := M) (b := M) q := by simp [linksOf]
      exact (mW (q, 0)).1 (box q hq _ this)
    obtain ⟨z, z1, z2, ez⟩ := key a.1 a.2
    obtain ⟨z', z1', z2', ez'⟩ := key b.1 b.2
    have h' : ra hd t₀ a.1 = ra hd t₀ b.1 := h
    rw [ez, ez', ra_pt, ra_pt, add_left_cancel_iff] at h'
    have := pt_inj (K := k + 1) hN z z' z1 z2 z1' z2' h'
    exact Subtype.ext (by rw [ez, ez', this])
  unfold ploc
  refine intervalIntegral.integral_congr fun t _ => ?_
  have eM := TE_relabel (ν := ν) ιM Subtype.val_injective (fun q : P0 => q.1) Subtype.val_injective
    (fun q => pfr D Lg P V θ' F' q) f0 mf0 fM p0 univ t
  have eN := TE_relabel (ν := ν) ιN injN (fun q : P0 => ra hd t₀ q.1) injφN
    (fun q => pfr D Lg P U θ F q) f0 mf0 fN p0 univ t
  have eM' : TE (fun _ : Link M => ν) (fun q => pfr D Lg P V θ' F' q) p (boxP p k) t
      = TE (fun _ : W => ν) f0 p0 univ t := by
    convert eM using 2
    convert imM.symm
  have eN' : TE (fun _ : Link N => ν) (fun q => pfr D Lg P U θ F q) (ra hd t₀ p) (boxP (ra hd t₀ p) k) t
      = TE (fun _ : W => ν) f0 p0 univ t := by
    convert eN using 2
    convert imN.symm
  exact eM'.trans eN'.symm

/-- **the local term pulls back** -/
theorem pterm_cover (hd : N ∣ M) (t₀ : Sites N) (P : Par) (U : Link N → G) (θ : EE N N Lg.𝔤) (F : FF N N Lg.𝔤)
    (hA : AdMeas Lg) (hK : KernelFacts D) (hf : Continuous D.f)
    (hfc : ∀ g h : G, D.f (h * g * h⁻¹) = D.f g) (hτ : 0 < P.τ) (p : Sites M) (k : ℕ)
    (hN : 2 * (k + 1) < N) :
    pterm D Lg P (fun l => U (rl hd t₀ l))
        (pbE Lg (rl hd t₀) (fun _ => LinearIsometryEquiv.refl ℝ _) θ)
        (pbF Lg (ra hd t₀) (fun _ => LinearIsometryEquiv.refl ℝ _) F) k p
      = pterm D Lg P U θ F k (ra hd t₀ p) := by
  have hN1 : 1 < N := by omega
  let A := coverSym D Lg hd t₀ hN1 U
  have hξ : A.XiOK P θ F := A.xi_of P θ F fun _ _ _ => rfl
  have h1 := ploc_cover D Lg hd t₀ P U θ F hA hK hf hfc hτ p k hN
  have h2 : ∀ l, prE Lg P (fun l => U (rl hd t₀ l))
      (pbE Lg (rl hd t₀) (fun _ => LinearIsometryEquiv.refl ℝ _) θ)
      (pbF Lg (ra hd t₀) (fun _ => LinearIsometryEquiv.refl ℝ _) F) l = prE Lg P U θ F (rl hd t₀ l) :=
    fun l => A.prE_eq P θ F hξ l
  have h3 : prP D Lg P (fun l => U (rl hd t₀ l))
      (pbE Lg (rl hd t₀) (fun _ => LinearIsometryEquiv.refl ℝ _) θ)
      (pbF Lg (ra hd t₀) (fun _ => LinearIsometryEquiv.refl ℝ _) F) p = prP D Lg P U θ F (ra hd t₀ p) :=
    A.prP_eq P θ F p
  unfold pterm
  rw [h1, h3, sum_congr rfl fun μ _ => h2 (p, μ), eps_cover Lg hd t₀ hN1 U _ _ _ θ F D p]
  rfl

end
end UVLean.Eb
