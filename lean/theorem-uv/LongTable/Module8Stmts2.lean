/- Reply 14, section 3: the rewritten statements of module 8 (theorem 8a), as NEW definitions
   (`Module8Stmts` is cleaned in reply 15: only shared definitions remain). Names with `2` replace the old ones.

   Fixes: envelopes are fixed once in `Env` and indexed by the level (`InLevel`, with equalities);
   `TailFor2` is satisfiable (`tail_exists`, in `TailExists.lean`; the old `TailFor` is refuted there);
   the level-1 data are chosen before the torus (`Lev1Data`) and only `Approx` for the level-1 measures
   depends on the torus (`Lev1Meas`); `q` is gone; `Nc` is gone. -/
import LongTable.Module8Stmts

open MeasureTheory Set Filter Topology

namespace UVLean
namespace Stmt2
open UVLean.Stmt
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section Main2
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

/-- Class parameters of level `i`, chosen once: `κ_i, R_i, p_i` as functions of `a`. -/
structure Env where
  κ : ℕ → ℝ → ℝ
  R : ℕ → ℝ → ℕ
  p : ℕ → ℝ → ℝ

/-- `x` is a datum of level `i`: the class parameters are exactly those of the envelope. -/
def InLevel (E : Env) (a : ℝ) (i : ℕ) (x : Datum Lg) : Prop :=
  x.κ = E.κ i a ∧ x.R = E.R i a ∧ x.p = E.p i a ∧ x.g = Params.gg a i

/-- Polylog bounds, `κ_i ≥ 1`, `p_i ≥ 1`, for the levels `i ≤ k_max`. -/
def EnvOK (E : Env) : Prop :=
  ∀ i ≤ kmax, IsPolylog (E.κ i) ∧ IsPolylog (fun a => (E.R i a : ℝ)) ∧ IsPolylog (E.p i) ∧
    (∀ᶠ a in 𝓝[>] (0 : ℝ), 1 ≤ E.κ i a ∧ 1 ≤ E.p i a)

/-- Everything chosen once (before the torus). `a = τ_j`; `l0 = λ₀`. -/
structure Choice2 where
  E : Env
  /-- block step at level `i` (`1 ≤ i < k`): block size `N`, parameters from `E` -/
  nxt : ℝ → ℕ → Datum Lg → Datum Lg
  /-- constant `c'` per coarse cell of the step -/
  cstep : ℝ → ℕ → Datum Lg → ℝ
  /-- level-1 data of theory `θ` and their constant per cell of level 1 -/
  dat1 : Bool → ℝ → ℕ → Datum Lg
  c1 : Bool → ℝ → ℕ → ℝ
  /-- for the chain of theory I below level 1: `p_{1/2}` and the noise variances -/
  phalf : ℝ → ℝ
  s : ℝ → ℕ → Fin 3 → ℝ

/-- The tail: `N_i = N` for `i + 1 < k`, `N_i = 1` for `i + 1 ≥ k` (`m i` is the torus of level `i+1`). -/
def TailFor2 (a : ℝ) (tl : Chain.Tail) : Prop :=
  ∀ i, tl.N i = if i + 1 < Params.kk a then Params.NN a else 1

/-- The chain of theory `θ`. Level `i+1` lives on `tl.m i`; the good sets use `p_i = E.p i a`, `g_i`. -/
noncomputable def chain2 (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K L₀ M₀ : ℕ) (c l0 : ℝ)
    (j : ℕ) (ch : Choice2 Lg) (θ : Bool) {tl : Chain.Tail} (hd : Chain.Head tl) (i : ℕ) :
    Measure (Lat3.Conf (tl.m i) G) :=
  Chain.theoryChain Lg D θ hd (ch.s l0 j) (ch.E.p 0 (tau c l0 j)) (g0 θ (tau c l0 j))
    (ch.phalf (tau c l0 j)) (Params.gg (tau c l0 j) 1) (fun i => ch.E.p i (tau c l0 j))
    (Params.gg (tau c l0 j)) (nuZero D hK hP K L₀ M₀ c l0 j θ hd) i

/-- `S`: one block step at the levels `1 ≤ i < k`; the same `nxt` and `cstep` for all levels, both theories,
all tori. `Approx` on `𝒟(p_i)` ⟹ `Approx` on `𝒟(p_{i+1})` for the pushed-forward measure. -/
def S (K : ℕ) (ch : Choice2 Lg) : Prop :=
  ∃ P : ℝ → ℝ, IsPolylog P ∧ ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ a, 0 < a → a < a₀ → ∀ i : ℕ, 1 ≤ i → i < Params.kk a → ∀ x : Datum Lg,
      InLevel Lg ch.E a i x → HypH Lg a (Params.NN a) x →
        InLevel Lg ch.E a (i + 1) (ch.nxt a i x) ∧
        (ch.nxt a i x).η ≤ P a * x.η + (Params.NN a : ℝ) ^ 700 * x.g + (Params.NN a : ℝ) ^ 700 * x.η ^ 2 ∧
        ∀ (n' n : Lat3.Tor) [∀ k, NeZero (n' k)] [∀ k, NeZero (n k)] (h : ∀ k, n' k = Params.NN a * n k),
          TorusOK a (Params.NN a) n' n →
          ∀ (ν : Measure (Lat3.Conf n' G)) [IsFiniteMeasure ν] (c_in ε_in : ℝ),
            Approx (Lat3.eta n' G) ν (Lat3.Dgood Lg n' (ch.E.p i a) x.g)
                (fun U => c_in * cells n' + x.act Lg n' U) ε_in →
            Approx (Lat3.eta n G) (Chain.levelStep Lg (Params.NN a) h (ch.E.p i a) x.g ν)
                (Lat3.Dgood Lg n (ch.E.p (i + 1) a) (Params.gg a (i + 1)))
                (fun V => ((Params.NN a : ℝ) ^ 3 * c_in + ch.cstep a i x) * cells n +
                  (ch.nxt a i x).act Lg n V) (ε_in + a ^ K)

/-- `Sc`: the step is Lipschitz with a polylog constant (data of the same level, hence same `κ, R, p, g`). -/
def Sc (ch : Choice2 Lg) : Prop :=
  ∃ P : ℝ → ℝ, IsPolylog P ∧ ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ a, 0 < a → a < a₀ → ∀ i : ℕ, 1 ≤ i → i < Params.kk a → ∀ x y : Datum Lg,
      InLevel Lg ch.E a i x → InLevel Lg ch.E a i y → HypH Lg a (Params.NN a) x →
      HypH Lg a (Params.NN a) y → ∀ ζ : ℝ, 0 ≤ ζ → x.near Lg y ζ →
        (ch.nxt a i x).near Lg (ch.nxt a i y) (P a * ζ)

/-- `Lev1`, data part (no torus): both level-1 data lie in the class of level 1 and are close. -/
def Lev1Data (c : ℝ) (ch : Choice2 Lg) : Prop :=
  ∃ P : ℝ → ℝ, IsPolylog P ∧ ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ →
      (∀ θ : Bool, InLevel Lg ch.E (tau c l0 j) 1 (ch.dat1 θ l0 j) ∧
        (ch.dat1 θ l0 j).η ≤ (Params.N1 (tau c l0 j) : ℝ) ^ 702 * Real.sqrt (tau c l0 j)) ∧
      (ch.dat1 false l0 j).near Lg (ch.dat1 true l0 j)
        (P (tau c l0 j) / Params.N1 (tau c l0 j) +
          4 * (Params.N1 (tau c l0 j) : ℝ) ^ 702 * Real.sqrt (tau c l0 j))

/-- `Lev1`, measure part: `ν₁^θ` is `Approx` the Gibbs measure of the level-1 datum, error `3 a^K`. -/
def Lev1Meas (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K : ℕ) (c : ℝ) (ch : Choice2 Lg) : Prop :=
  ∀ L₀ M₀ : ℕ, 0 < L₀ → 0 < M₀ → Even L₀ → Even M₀ → ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ → ∀ θ : Bool,
    ∀ (tl : Chain.Tail) (hd : Chain.Head tl), TailFor2 (tau c l0 j) tl → HeadFor c l0 L₀ M₀ j θ hd →
      Approx (Lat3.eta (tl.m 0) G) (chain2 Lg D hK hP K L₀ M₀ c l0 j ch θ hd 0)
        (Lat3.Dgood Lg (tl.m 0) (ch.E.p 1 (tau c l0 j)) (Params.gg (tau c l0 j) 1))
        (fun U => ch.c1 θ l0 j * cells (tl.m 0) + (ch.dat1 θ l0 j).act Lg (tl.m 0) U)
        (3 * (tau c l0 j) ^ K)

/-- `Tgood` with the corrected tail: `(1 - a^K) ν₀(all) ≤ ν_k(𝒟_k(p_k)) ≤ ν₀(all)`. -/
def Tgood2 (D : Gauge G) (hK : KernelFacts D) (hP : PlaqFacts D) (K : ℕ) (c : ℝ) (ch : Choice2 Lg) : Prop :=
  ∀ L₀ M₀ : ℕ, 0 < L₀ → 0 < M₀ → Even L₀ → Even M₀ → ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ l0 ∈ Icc (1 : ℝ) 4, ∀ j : ℕ, tau c l0 j < a₀ → ∀ θ : Bool,
    ∀ (tl : Chain.Tail) (hd : Chain.Head tl), TailFor2 (tau c l0 j) tl → HeadFor c l0 L₀ M₀ j θ hd →
      ENNReal.ofReal (1 - (tau c l0 j) ^ K) * nuZero D hK hP K L₀ M₀ c l0 j θ hd Set.univ ≤
        chain2 Lg D hK hP K L₀ M₀ c l0 j ch θ hd (Params.kk (tau c l0 j) - 1)
          (Lat3.Dgood Lg (tl.m (Params.kk (tau c l0 j) - 1)) (ch.E.p (Params.kk (tau c l0 j)) (tau c l0 j))
            (Params.gg (tau c l0 j) (Params.kk (tau c l0 j)))) ∧
      chain2 Lg D hK hP K L₀ M₀ c l0 j ch θ hd (Params.kk (tau c l0 j) - 1)
          (Lat3.Dgood Lg (tl.m (Params.kk (tau c l0 j) - 1)) (ch.E.p (Params.kk (tau c l0 j)) (tau c l0 j))
            (Params.gg (tau c l0 j) (Params.kk (tau c l0 j)))) ≤ nuZero D hK hP K L₀ M₀ c l0 j θ hd Set.univ

/-- The old `TailFor` is false for `0 < a < 1` (regression test for reply 14, item 1). -/
theorem TailFor_old_false (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ¬ ∃ tl : Chain.Tail, ∀ i, tl.N i = Params.NN a := by
  rintro ⟨tl, h⟩
  have hN : 2 ≤ Params.NN a := by
    have := Params.rr_pos ha ha1
    unfold Params.NN
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Params.rr a := Nat.pow_le_pow_right (by norm_num) this
  have key : ∀ i, tl.m 0 0 = Params.NN a ^ i * tl.m i 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [ih, tl.h i 0, h i, pow_succ]; ring
  have hpos : ∀ i, 0 < tl.m i 0 := fun i => (tl.ne i 0).out.bot_lt |> fun _ => Nat.pos_of_ne_zero (tl.ne i 0).out
  have h1 : ∀ i, 2 ^ i ≤ tl.m 0 0 := by
    intro i
    rw [key i]
    calc 2 ^ i ≤ Params.NN a ^ i := Nat.pow_le_pow_left hN i
      _ = Params.NN a ^ i * 1 := (mul_one _).symm
      _ ≤ Params.NN a ^ i * tl.m i 0 := Nat.mul_le_mul_left _ (hpos i)
  have := h1 (tl.m 0 0)
  exact absurd this (not_le.2 (Nat.lt_two_pow_self))

end Main2
end Stmt2
end UVLean
