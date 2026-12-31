/- Job Eb9, part 4: one transport lemma for gauge transformations, conjugation and pull-backs.
No `sorry`. -/
import LongTable.Eb9c

open Finset Filter Topology UVLean.QuadBound UVLean.QuadMin UVLean.Curl2 UVLean.Lat3 MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace UVLean.Eb
set_option linter.unusedSectionVars false
open UVLean.Rp UVLean.Stmt UVLean.Stmt2 UVLean.Cluster UVLean.Signed

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (D : Gauge G) (Lg : LieData G) {M N : ℕ} [NeZero M] [NeZero N]

/-- pull back a link field along `lk`, turning each value by `Φ` -/
noncomputable def pbE (lk : Link M → Link N) (Φ : Link M → (Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)) :
    EE N N Lg.𝔤 →ₗ[ℝ] EE M M Lg.𝔤 where
  toFun v := WithLp.toLp 2 fun l => Φ l (v (lk l))
  map_add' x y := by ext l; simp
  map_smul' c x := by ext l; simp

/-- the same for plaquette fields -/
noncomputable def pbF (r : Sites M → Sites N) (Ψ : Sites M → (Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)) :
    FF N N Lg.𝔤 →ₗ[ℝ] FF M M Lg.𝔤 where
  toFun w := WithLp.toLp 2 fun p => Ψ p (w (r p))
  map_add' x y := by ext l; simp
  map_smul' c x := by ext l; simp

/-- a symmetry from the configuration `U` on the torus `N` to the torus `M` -/
structure Sym (U : Link N → G) where
  lk : Link M → Link N
  r : Sites M → Sites N
  Φ : Link M → (Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)
  Ψ : Sites M → (Lg.𝔤 ≃ₗᵢ[ℝ] Lg.𝔤)
  σ : Link M → G → G
  h : Link M → G →* G
  σ_mul : ∀ l a b, σ l (a * b) = σ l a * h l b
  h_cont : ∀ l, Continuous (h l)
  h_expo : ∀ l v, h l (Lg.expo v) = Lg.expo (Φ l v)
  h_p : ∀ l t g, D.p t (h l g) = D.p t g
  h_f : ∀ (y : Link N → G) (p : Sites M), D.f (holS (fun l => σ l (y (lk l))) p) = D.f (holS y (r p))
  h_prod : ∀ (g : Link N → ℝ) (p : Sites M),
    ∏ e ∈ linksOf (a := M) (b := M) p, g (lk e) = ∏ e ∈ linksOf (a := N) (b := N) (r p), g e
  curl : ∀ v, curlU Lg (fun l => σ l (U (lk l))) (pbE Lg lk Φ v) = pbF Lg r Ψ (curlU Lg U v)
  adj : ∀ w, Ls (curlU Lg (fun l => σ l (U (lk l)))) (pbF Lg r Ψ w) = pbE Lg lk Φ (Ls (curlU Lg U) w)

variable {D Lg} {U : Link N → G} (A : Sym D Lg U (M := M))

/-- the transported configuration -/
def Sym.V : Link M → G := fun l => A.σ l (U (A.lk l))

/-- the transported bridges -/
def Sym.T {j : ℕ} (x : Link N → (Fin j → G)) : Link M → (Fin j → G) := fun l i => A.h l (x (A.lk l) i)

variable (P : Par) (θ : EE N N Lg.𝔤) (F : FF N N Lg.𝔤)

theorem Sym.w (S n : ℕ) (κ : ℝ) (i : ℕ) :
    wU Lg A.V S n κ (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i = pbE Lg A.lk A.Φ (wU Lg U S n κ θ F i) := by
  have h := wG_comb (curlU Lg A.V) (curlU Lg U) (Finset.univ : Finset Unit)
    (fun _ => pbE Lg A.lk A.Φ) (fun _ => pbF Lg A.r A.Ψ) (fun _ v => A.curl v) (fun _ w => A.adj w)
    S κ (fun _ => θ) (fun _ => F) n i
  simpa [wU] using h

theorem Sym.xx (S n : ℕ) (κ : ℝ) (i : ℕ) (l : Link M) :
    xF Lg A.V S n κ (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i l
      = A.σ l (xF Lg U S n κ θ F i (A.lk l)) := by
  have z : zF Lg A.V S n κ (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i l
      = A.Φ l (zF Lg U S n κ θ F i (A.lk l)) := by
    unfold zF
    rw [A.w]
    show ((i : ℝ) / S) • A.Φ l (θ (A.lk l)) + A.Φ l (wU Lg U S n κ θ F i (A.lk l))
      = A.Φ l (((i : ℝ) / S) • θ (A.lk l) + wU Lg U S n κ θ F i (A.lk l))
    rw [map_add, map_smul]
  unfold xF
  rw [z, A.σ_mul, A.h_expo]
  rfl

theorem Sym.phi (S n : ℕ) (κ : ℝ) (i : ℕ) :
    PhiF Lg A.V S n κ (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i
      = pbF Lg A.r A.Ψ (PhiF Lg U S n κ θ F i) := by
  have e : wG (curlU Lg A.V) S n κ (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i
      = pbE Lg A.lk A.Φ (wG (curlU Lg U) S n κ θ F i) := A.w θ F S n κ i
  have c : ∀ v, curlU Lg A.V (pbE Lg A.lk A.Φ v) = pbF Lg A.r A.Ψ (curlU Lg U v) := A.curl
  unfold PhiF
  rw [e, c, c, map_add, map_add, map_smul]

/-- the hypothesis on `ξ` -/
def Sym.XiOK : Prop := ∀ i < P.j + 1, ∀ l : Link M,
  xiF Lg A.V (P.j + 1) (P.m + 1) (P.κ Lg) (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i l
    = A.Φ l (xiF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i (A.lk l))

/-- the hypothesis on the bridges -/
def Sym.YOK {j : ℕ} (x : Link N → (Fin j → G)) : Prop := ∀ i : ℕ, ∀ l : Link M,
  Lg.Log (A.h l (uext (swapU x) i (A.lk l))) = A.Φ l (Lg.Log (uext (swapU x) i (A.lk l)))

theorem Sym.uu {j : ℕ} (x : Link N → (Fin j → G)) (i : ℕ) (l : Link M) :
    uext (swapU (A.T x)) i l = A.h l (uext (swapU x) i (A.lk l)) := by
  cases i with
  | zero => show (1 : G) = A.h l 1; rw [map_one]
  | succ n =>
    simp only [uext]
    split
    · rfl
    · show (1 : G) = A.h l 1
      rw [map_one]

theorem Sym.yy {j : ℕ} (x : Link N → (Fin j → G)) (hy : A.YOK x) (i : ℕ) :
    yF Lg (swapU (A.T x)) i = pbE Lg A.lk A.Φ (yF Lg (swapU x) i) := by
  ext l
  show Lg.Log (uext (swapU (A.T x)) i l) = A.Φ l (Lg.Log (uext (swapU x) i (A.lk l)))
  rw [A.uu, hy i l]

theorem Sym.afac (hξ : A.XiOK P θ F) (x : Link N → (Fin P.j → G)) (hy : A.YOK x) (l : Link M) :
    Afac D Lg A.V P.j P.m (P.κ Lg) (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) (P.τ / (P.j + 1 : ℕ)) P.τ
        (swapU (A.T x)) l
      = Afac D Lg U P.j P.m (P.κ Lg) θ F (P.τ / (P.j + 1 : ℕ)) P.τ (swapU x) (A.lk l) := by
  have uq : ∀ i : ℕ, uext (swapU (A.T x)) (i + 1) l * (uext (swapU (A.T x)) i l)⁻¹
      = A.h l (uext (swapU x) (i + 1) (A.lk l) * (uext (swapU x) i (A.lk l))⁻¹) := by
    intro i
    rw [A.uu, A.uu, map_mul, map_inv]
  have e2 : LamE Lg A.V P.j P.m (P.κ Lg) (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) P.τ (swapU (A.T x)) l
      = LamE Lg U P.j P.m (P.κ Lg) θ F P.τ (swapU x) (A.lk l) := by
    unfold LamE
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [A.yy x hy]
    simp only [A.w]
    show ⟪((P.j + 1 : ℕ) : ℝ) ^ 2 • (A.Φ l _ - (2 : ℝ) • A.Φ l _ + A.Φ l _), A.Φ l _⟫ = _
    rw [← map_smul (A.Φ l) (2 : ℝ), ← map_sub, ← map_add, ← map_smul,
      LinearIsometryEquiv.inner_map_map]
  unfold Afac
  rw [e2]
  have e1 : ∀ i ∈ range (P.j + 1),
      xiF Lg A.V (P.j + 1) (P.m + 1) (P.κ Lg) (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i l
        = A.Φ l (xiF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i (A.lk l)) :=
    fun i hi => hξ i (mem_range.1 hi) l
  have pr : ∀ i ∈ range (P.j + 1),
      D.p (P.τ / (P.j + 1 : ℕ)) (Lg.expo ((1 / ((P.j + 1 : ℕ) : ℝ)) •
            xiF Lg A.V (P.j + 1) (P.m + 1) (P.κ Lg) (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i l)
          * (uext (swapU (A.T x)) (i + 1) l * (uext (swapU (A.T x)) i l)⁻¹))
        / D.p (P.τ / (P.j + 1 : ℕ)) (uext (swapU (A.T x)) (i + 1) l * (uext (swapU (A.T x)) i l)⁻¹)
      = D.p (P.τ / (P.j + 1 : ℕ)) (Lg.expo ((1 / ((P.j + 1 : ℕ) : ℝ)) •
            xiF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i (A.lk l))
          * (uext (swapU x) (i + 1) (A.lk l) * (uext (swapU x) i (A.lk l))⁻¹))
        / D.p (P.τ / (P.j + 1 : ℕ)) (uext (swapU x) (i + 1) (A.lk l) * (uext (swapU x) i (A.lk l))⁻¹) := by
    intro i hi
    rw [uq, e1 i hi, ← map_smul, ← A.h_expo, ← map_mul, A.h_p, A.h_p]
  have nn : ∑ i ∈ range (P.j + 1),
        ‖xiF Lg A.V (P.j + 1) (P.m + 1) (P.κ Lg) (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i l‖ ^ 2
      = ∑ i ∈ range (P.j + 1), ‖xiF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i (A.lk l)‖ ^ 2 :=
    sum_congr rfl fun i hi => by rw [e1 i hi, LinearIsometryEquiv.norm_map]
  rw [prod_congr rfl pr, nn]

theorem Sym.bfac (hfc : ∀ g h : G, D.f (h * g * h⁻¹) = D.f g) (x : Link N → (Fin P.j → G))
    (hy : A.YOK x) (q : Sites M) :
    Bfac D Lg A.V P.j P.m (P.κ Lg) (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) P.c P.τ (swapU (A.T x)) q
      = Bfac D Lg U P.j P.m (P.κ Lg) θ F P.c P.τ (swapU x) (A.r q) := by
  have prodE : ∀ i : ℕ,
      (xF Lg A.V (P.j + 1) (P.m + 1) (P.κ Lg) (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i
          * uext (swapU (A.T x)) i)
        = fun l => A.σ l ((xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i * uext (swapU x) i) (A.lk l)) := by
    intro i
    funext l
    rw [Pi.mul_apply, Pi.mul_apply, A.xx, A.uu, A.σ_mul]
  have h1 : ∀ i : ℕ,
      D.f (holS (xF Lg A.V (P.j + 1) (P.m + 1) (P.κ Lg) (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i
          * uext (swapU (A.T x)) i) q)
        = D.f (holS (xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i * uext (swapU x) i) (A.r q)) :=
    fun i => by rw [prodE]; exact A.h_f _ _
  have h2 : ∀ i : ℕ,
      D.f (holS (xF Lg A.V (P.j + 1) (P.m + 1) (P.κ Lg) (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i) q)
        = D.f (holS (xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i) (A.r q)) := fun i => by
    have e : xF Lg A.V (P.j + 1) (P.m + 1) (P.κ Lg) (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i
        = fun l => A.σ l (xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i (A.lk l)) :=
      funext fun l => A.xx θ F _ _ _ i l
    rw [e]; exact A.h_f _ _
  have eL : LamP Lg A.V P.j P.m (P.κ Lg) (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) P.τ (swapU (A.T x)) q
      = LamP Lg U P.j P.m (P.κ Lg) θ F P.τ (swapU x) (A.r q) := by
    unfold LamP Sp
    refine congrArg _ (congrArg _ (sum_congr rfl fun i _ => ?_))
    beta_reduce
    have c : ∀ v, curlU Lg A.V (pbE Lg A.lk A.Φ v) = pbF Lg A.r A.Ψ (curlU Lg U v) := A.curl
    rw [A.phi, A.yy x hy, c]
    exact congrArg _ (LinearIsometryEquiv.inner_map_map (A.Ψ q) _ _)
  unfold Bfac Sp
  rw [eL]
  refine congrArg Real.exp (congrArg (· + _) (congrArg _ (congrArg _ (sum_congr rfl fun i _ => ?_))))
  beta_reduce
  rw [h1, h2]

/-- **the transport of `f_p`** -/
theorem Sym.pfr_eq (hfc : ∀ g h : G, D.f (h * g * h⁻¹) = D.f g) (hξ : A.XiOK P θ F)
    (x : Link N → (Fin P.j → G)) (hy : A.YOK x) (q : Sites M) :
    pfr D Lg P A.V (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) q (A.T x) = pfr D Lg P U θ F (A.r q) x := by
  unfold pfr
  rw [A.bfac P θ F hfc x hy q, prod_congr rfl fun e _ => by rw [A.afac P θ F hξ x hy e]]
  rw [A.h_prod (fun e => Real.sqrt (Afac D Lg U P.j P.m (P.κ Lg) θ F (P.τ / (P.j + 1 : ℕ)) P.τ
    (swapU x) e)) q]

theorem Sym.prE_eq (hξ : A.XiOK P θ F) (l : Link M) :
    prE Lg P A.V (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) l = prE Lg P U θ F (A.lk l) := by
  unfold prE
  refine congrArg _ (congrArg _ (sum_congr rfl fun i hi => ?_))
  rw [hξ i (mem_range.1 hi) l, LinearIsometryEquiv.norm_map, A.w, A.w]
  show _ - ‖A.Φ l (θ (A.lk l)) + ((P.j + 1 : ℕ) : ℝ) • (A.Φ l _ - A.Φ l _)‖ ^ 2 = _
  rw [← map_sub, ← map_smul, ← map_add, LinearIsometryEquiv.norm_map]

theorem Sym.prP_eq (p : Sites M) :
    prP D Lg P A.V (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) p = prP D Lg P U θ F (A.r p) := by
  unfold prP Sp
  refine congrArg _ (congrArg _ (sum_congr rfl fun i _ => ?_))
  beta_reduce
  have e : xF Lg A.V (P.j + 1) (P.m + 1) (P.κ Lg) (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i
      = fun l => A.σ l (xF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i (A.lk l)) :=
    funext fun l => A.xx θ F _ _ _ i l
  have e' : ‖PhiF Lg A.V (P.j + 1) (P.m + 1) (P.κ Lg) (pbE Lg A.lk A.Φ θ) (pbF Lg A.r A.Ψ F) i p‖
      = ‖PhiF Lg U (P.j + 1) (P.m + 1) (P.κ Lg) θ F i (A.r p)‖ := by
    rw [A.phi]
    exact LinearIsometryEquiv.norm_map (A.Ψ p) _
  rw [e, e', A.h_f]

end
end UVLean.Eb
