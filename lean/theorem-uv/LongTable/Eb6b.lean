/- Job Eb6 (part 2): decay (6d), change of family (6e), and the two bounds for the insertion
   sum (6f).  No `sorry`. -/
import LongTable.Eb6a

open Finset Relation Classical

namespace UVLean
namespace Signed
open Cluster
set_option linter.unusedSectionVars false

section
variable {P : Type*} [Fintype P] {adj : P → P → Prop}
variable {w w' v v' : Finset P → ℝ} {u d e : ℝ}

/-- `S` and `S'` contain the same points within distance `k` of `p` -/
def Agree (adj : P → P → Prop) (k : ℕ) (p : P) (S S' : Finset P) : Prop :=
  ∀ q, Reach adj k p q → (q ∈ S ↔ q ∈ S')

/-- one term of the two sums: the connected set `X`, inside `A`, with the `Z` ratio on `T` -/
noncomputable def term (adj : P → P → Prop) (w v : Finset P → ℝ) (A T X : Finset P) : ℝ :=
  if X ⊆ A then v X * (Z w (T \ Ncl adj X) / Z w T) else 0

/-- the insertion sum: `Σ_X v(X) Z(S ∖ N[X]) / Z(S)` over connected `X ∋ p` inside `S` -/
noncomputable def Tc (adj : P → P → Prop) (w v : Finset P → ℝ) (p : P) (S : Finset P) : ℝ :=
  ∑ X ∈ univ.filter (fun X => Conn adj p X), term adj w v S S X

/-- closeness of two families of weights -/
def Close (w w' : Finset P → ℝ) (u d : ℝ) : Prop :=
  ∀ A : Finset P, |w A - w' A| ≤ A.card * u ^ (A.card - 1) * d

variable (hsym : ∀ a b, adj a b → adj b a) (hirr : ∀ a b, adj a b → a ≠ b)
  (hnb : ∀ s, (Nb adj s).card ≤ 4)
include hsym hirr hnb

theorem reach_of_conn {p : P} {X : Finset P} (hX : Conn adj p X) :
    (∀ x ∈ X, Reach adj X.card p x) ∧ ∀ q ∈ Ncl adj X, Reach adj X.card p q := by
  have h0 : 0 < X.card := card_pos.2 ⟨p, hX.1⟩
  obtain ⟨j, hj⟩ : ∃ j, X.card = j + 1 := ⟨X.card - 1, by omega⟩
  have r := (conn_walk hsym hirr j p X hX hj).2
  rw [hj]
  have h1 : ∀ x ∈ X, Reach adj (j + 1) p x := fun x hx => Reach_mono adj (by omega) (r x hx)
  refine ⟨h1, fun q hq => ?_⟩
  rcases mem_Ncl.1 hq with h | ⟨y, hy, hyq⟩
  · exact h1 q h
  · exact Or.inr ⟨y, r y hy, hyq⟩

omit hsym hirr in
theorem term_abs (hw : ∀ T, Good w T) (hv : SW adj v u) (hu0 : 0 ≤ u) (A T X : Finset P) :
    |term adj w v A T X| ≤ (32 * u) ^ X.card := by
  unfold term
  split_ifs
  · rw [abs_mul, mul_comm 32 u, mul_pow]
    have h2 : (2 : ℝ) ^ (Ncl adj X).card ≤ 32 ^ X.card := by
      calc (2 : ℝ) ^ (Ncl adj X).card ≤ 2 ^ (5 * X.card) :=
            pow_le_pow_right₀ (by norm_num) (card_Ncl_le hnb X)
        _ = 32 ^ X.card := by rw [pow_mul]; norm_num
    exact mul_le_mul (hv.bound X) (((hw T).ratio_le _).trans h2) (abs_nonneg _) (by positivity)
  · rw [abs_zero]; positivity

/-- the common estimate behind 6d and 6f -/
theorem sum_decay (hw : ∀ T, Good w T) (hv : SW adj v u) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2 ^ 14)
    (p : P) (k : ℕ) {A A' T T' : Finset P} (hA : Agree adj k p A A') (hT : Agree adj k p T T')
    (ih : ∀ m, m < k → ∀ (S S' : Finset P) (q : P), Agree adj m q S S' →
      |rat w q S - rat w q S'| ≤ (1 / 2) ^ m) :
    |(∑ X ∈ univ.filter (fun X => Conn adj p X), term adj w v A T X) -
      ∑ X ∈ univ.filter (fun X => Conn adj p X), term adj w v A' T' X| ≤ (1 / 2) ^ k := by
  rw [← sum_sub_distrib]
  refine le_trans (sum_conn_le hsym hirr hnb p _ (fun n => 12 * (1 / 2) ^ k * ((n : ℝ) * (64 * u) ^ n))
    (fun n _ => by positivity) ?_) ?_
  · intro X hX
    have hn : 1 ≤ X.card := card_pos.2 ⟨p, hX.1⟩
    have hnr : (1 : ℝ) ≤ X.card := by exact_mod_cast hn
    have hr := reach_of_conn hsym hirr hnb hX
    set n := X.card with hndef
    have big : (64 * u) ^ n * (1 / 2) ^ n = (32 * u) ^ n := by
      rw [← mul_pow]; congr 1; ring
    have hb0 : (0 : ℝ) ≤ (64 * u) ^ n := by positivity
    have finish : ∀ c : ℝ, 0 ≤ c → c ≤ 12 * (n : ℝ) → c * (64 * u) ^ n * (1 / 2) ^ k
        ≤ 12 * (1 / 2) ^ k * ((n : ℝ) * (64 * u) ^ n) := by
      intro c _ hc
      have h0 : (0 : ℝ) ≤ (64 * u) ^ n * (1 / 2) ^ k := by positivity
      have := mul_le_mul_of_nonneg_right hc h0
      linear_combination this
    by_cases hnk : n ≤ k
    · have hiff : X ⊆ A ↔ X ⊆ A' := by
        have key : ∀ x ∈ X, (x ∈ A ↔ x ∈ A') := fun x hx => hA x (Reach_mono adj hnk (hr.1 x hx))
        exact ⟨fun h x hx => (key x hx).1 (h hx), fun h x hx => (key x hx).2 (h hx)⟩
      by_cases hXA : X ⊆ A
      · have hXA' := hiff.1 hXA
        have hratio : |Z w (T \ Ncl adj X) / Z w T - Z w (T' \ Ncl adj X) / Z w T'|
            ≤ 2 * (Ncl adj X).card * 2 ^ (Ncl adj X).card * (1 / 2) ^ (k - n) := by
          refine (hw T).ratio_sub (hw T') (by positivity) (Ncl adj X) ?_ _ Subset.rfl
          intro E _ q hq
          refine ih (k - n) (by omega) _ _ q (fun x hx => ?_)
          have h1 : Reach adj k p x := by
            have := Reach_trans adj (hr.2 q hq) (k - n) hx
            rwa [Nat.add_sub_cancel' hnk] at this
          simp only [mem_sdiff, hT x h1]
        have hN : (Ncl adj X).card ≤ 5 * n := card_Ncl_le hnb X
        have hratio' : |Z w (T \ Ncl adj X) / Z w T - Z w (T' \ Ncl adj X) / Z w T'|
            ≤ 10 * n * 32 ^ n * (1 / 2) ^ (k - n) := by
          refine hratio.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          have h2 : (2 : ℝ) ^ (Ncl adj X).card ≤ 32 ^ n := by
            calc (2 : ℝ) ^ (Ncl adj X).card ≤ 2 ^ (5 * n) := pow_le_pow_right₀ (by norm_num) hN
              _ = 32 ^ n := by rw [pow_mul]; norm_num
          have h3 : (2 : ℝ) * (Ncl adj X).card ≤ 10 * n := by
            have : ((Ncl adj X).card : ℝ) ≤ 5 * n := by exact_mod_cast hN
            linarith
          exact mul_le_mul h3 h2 (by positivity) (by positivity)
        unfold term
        rw [if_pos hXA, if_pos hXA', ← mul_sub, abs_mul]
        refine le_trans (mul_le_mul (hv.bound X) hratio' (abs_nonneg _) (by positivity)) ?_
        have e1 : (32 : ℝ) ^ n * (1 / 2) ^ (k - n) = 64 ^ n * (1 / 2) ^ k := by
          have e2 : (1 / 2 : ℝ) ^ k = (1 / 2) ^ n * (1 / 2) ^ (k - n) := by
            rw [← pow_add, Nat.add_sub_cancel' hnk]
          have e3 : (64 : ℝ) ^ n * (1 / 2) ^ n = 32 ^ n := by rw [← mul_pow]; norm_num
          rw [e2, ← e3]; ring
        have := finish (10 * n) (by positivity) (by linarith)
        refine le_trans (le_of_eq ?_) this
        rw [mul_pow (64 : ℝ) u]
        linear_combination (10 * (n : ℝ) * u ^ n) * e1
      · unfold term
        rw [if_neg hXA, if_neg (fun h => hXA (hiff.2 h)), sub_zero, abs_zero]
        positivity
    · have h1 := term_abs hnb hw hv hu0 A T X
      have h2 := term_abs hnb hw hv hu0 A' T' X
      rw [← hndef] at h1 h2
      refine le_trans (abs_sub _ _) ?_
      have h3 : (32 * u) ^ n ≤ (64 * u) ^ n * (1 / 2) ^ k := by
        rw [← big]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hb0
      have := finish 2 (by norm_num) (by linarith)
      linarith
  · have e : ∀ n ∈ Ico 1 (Fintype.card P + 1),
        (16 : ℝ) ^ (n - 1) * (12 * (1 / 2) ^ k * ((n : ℝ) * (64 * u) ^ n))
          = (3 / 4 * (1 / 2) ^ k) * ((n : ℝ) * (1024 * u) ^ n) := by
      intro n hn
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := (mem_Ico.1 hn).1; omega⟩
      rw [Nat.add_sub_cancel, show 1024 * u = 16 * (64 * u) by ring, mul_pow 16, pow_succ (16 : ℝ)]
      ring
    rw [sum_congr rfl e, ← mul_sum]
    have hy : (0 : ℝ) ≤ 1024 * u := by positivity
    have hy' : 1024 * u ≤ 1 / 16 := by linarith
    have h1 := sum_ngeom_le hy (by linarith : 1024 * u < 1) (Ico 1 (Fintype.card P + 1))
    have h2 : 1024 * u / (1 - 1024 * u) ^ 2 ≤ 1 := by
      have h3 : (15 / 16 : ℝ) ^ 2 ≤ (1 - 1024 * u) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [div_le_one (lt_of_lt_of_le (by norm_num) h3)]
      linarith [show (1 / 16 : ℝ) ≤ (15 / 16) ^ 2 by norm_num]
    have h4 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    have := mul_le_mul_of_nonneg_left (h1.trans h2) (show (0 : ℝ) ≤ 3 / 4 * (1 / 2) ^ k by positivity)
    linarith

/-- **6d (decay of the ratios)** -/
theorem rat_decay (hw : SW adj w u) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2 ^ 14) :
    ∀ (k : ℕ) (S S' : Finset P) (p : P), Agree adj k p S S' →
      |rat w p S - rat w p S'| ≤ (1 / 2) ^ k := by
  have G := good hsym hirr hnb hw hu0 hu
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S S' p h
    have hp : p ∈ S ↔ p ∈ S' := h p (Reach_mono adj (Nat.zero_le k) rfl)
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have h1 := (G S _ Subset.rfl).2 p
      have h2 := (G S' _ Subset.rfl).2 p
      rw [pow_zero, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    by_cases hpS : p ∈ S
    · have hpS' := hp.1 hpS
      rw [rat_eq hw hpS ((G (S.erase p) _ Subset.rfl).1).ne',
        rat_eq hw hpS' ((G (S'.erase p) _ Subset.rfl).1).ne', add_sub_add_left_eq_sub]
      have hT : Agree adj k p (S.erase p) (S'.erase p) := fun q hq => by
        simp only [mem_erase, h q hq]
      exact sum_decay hsym hirr hnb G hw hu0 hu p k h hT ih
    · have hpS' : p ∉ S' := fun x => hpS (hp.2 x)
      have h1 := ((G S _ Subset.rfl).1).ne'
      have h2 := ((G S' _ Subset.rfl).1).ne'
      unfold rat
      rw [erase_eq_of_notMem hpS, erase_eq_of_notMem hpS', div_self h1, div_self h2, sub_self, abs_zero]
      positivity

/-- **6f, decay** -/
theorem Tc_decay (hw : SW adj w u) (hv : SW adj v u) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2 ^ 14)
    (k : ℕ) (S S' : Finset P) (p : P) (h : Agree adj k p S S') :
    |Tc adj w v p S - Tc adj w v p S'| ≤ (1 / 2) ^ k :=
  sum_decay hsym hirr hnb (good hsym hirr hnb hw hu0 hu) hv hu0 hu p k h h
    (fun m _ => rat_decay hsym hirr hnb hw hu0 hu m)

/-- **6f, size** -/
theorem Tc_bound (hw : SW adj w u) (hv : SW adj v u) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2 ^ 14)
    (p : P) (S : Finset P) : |Tc adj w v p S| ≤ 40 * u := by
  have G := good hsym hirr hnb hw hu0 hu
  refine le_trans (sum_conn_le hsym hirr hnb p _ (fun n => (32 * u) ^ n) (fun n _ => by positivity)
    (fun X _ => term_abs hnb G hv hu0 S S X)) ?_
  have e : ∀ n ∈ Ico 1 (Fintype.card P + 1),
      (16 : ℝ) ^ (n - 1) * (32 * u) ^ n = (1 / 16) * (512 * u) ^ n := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := (mem_Ico.1 hn).1; omega⟩
    rw [Nat.add_sub_cancel, show 512 * u = 16 * (32 * u) by ring, mul_pow 16, pow_succ (16 : ℝ)]
    ring
  rw [sum_congr rfl e, ← mul_sum]
  have hy : (0 : ℝ) ≤ 512 * u := by positivity
  have hy' : 512 * u ≤ 1 / 32 := by linarith
  have h1 := sum_geom_le hy (by linarith : 512 * u < 1) (Fintype.card P + 1)
  have h2 : 512 * u / (1 - 512 * u) ≤ 640 * u := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith [h1.trans h2]

/-- the common estimate behind 6e and the last part of 6f -/
theorem sum_change (hw' : ∀ T, Good w' T) (hw : ∀ T, Good w T) (hv : SW adj v u) (hv' : SW adj v' u)
    (hcl : Close v v' u d) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2 ^ 14) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hr : ∀ (S : Finset P) (q : P), |rat w q S - rat w' q S| ≤ e) (p : P) (A T : Finset P) :
    |(∑ X ∈ univ.filter (fun X => Conn adj p X), term adj w v A T X) -
      ∑ X ∈ univ.filter (fun X => Conn adj p X), term adj w' v' A T X| ≤ 35 * d + e / 40 := by
  rw [← sum_sub_distrib]
  refine le_trans (sum_conn_le hsym hirr hnb p _
    (fun n => (n : ℝ) * u ^ (n - 1) * d * 32 ^ n + u ^ n * (10 * n * 32 ^ n * e))
    (fun n _ => by positivity) ?_) ?_
  · intro X _
    set n := X.card with hndef
    unfold term
    split_ifs
    · set a := Z w (T \ Ncl adj X) / Z w T
      set a' := Z w' (T \ Ncl adj X) / Z w' T
      have hN : (Ncl adj X).card ≤ 5 * n := card_Ncl_le hnb X
      have h2 : (2 : ℝ) ^ (Ncl adj X).card ≤ 32 ^ n := by
        calc (2 : ℝ) ^ (Ncl adj X).card ≤ 2 ^ (5 * n) := pow_le_pow_right₀ (by norm_num) hN
          _ = 32 ^ n := by rw [pow_mul]; norm_num
      have ha : |a| ≤ 32 ^ n := ((hw T).ratio_le _).trans h2
      have haa : |a - a'| ≤ 10 * n * 32 ^ n * e := by
        have := (hw T).ratio_sub (hw' T) he (Ncl adj X) (fun E _ q _ => hr (T \ E) q) _ Subset.rfl
        refine this.trans (mul_le_mul_of_nonneg_right ?_ he)
        have h3 : (2 : ℝ) * (Ncl adj X).card ≤ 10 * n := by
          have : ((Ncl adj X).card : ℝ) ≤ 5 * n := by exact_mod_cast hN
          linarith
        exact mul_le_mul h3 h2 (by positivity) (by positivity)
      have key : v X * a - v' X * a' = (v X - v' X) * a + v' X * (a - a') := by ring
      rw [key]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (hndef ▸ hcl X) ha (abs_nonneg _) (by positivity))
        (mul_le_mul (hndef ▸ hv'.bound X) haa (abs_nonneg _) (by positivity))
    · rw [sub_zero, abs_zero]; positivity
  · have e1 : ∀ n ∈ Ico 1 (Fintype.card P + 1),
        (16 : ℝ) ^ (n - 1) * ((n : ℝ) * u ^ (n - 1) * d * 32 ^ n + u ^ n * (10 * n * 32 ^ n * e))
          ≤ (1024 * d) * ((n : ℝ) * (1 / 32) ^ n) + (5 / 8 * e) * ((n : ℝ) * (1 / 32) ^ n) := by
      intro n hn
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := (mem_Ico.1 hn).1; omega⟩
      rw [Nat.add_sub_cancel]
      have hy : 512 * u ≤ 1 / 32 := by linarith
      have h1 : (512 * u) ^ j ≤ (1 / 32) ^ j := pow_le_pow_left₀ (by positivity) hy j
      have h2 : (512 * u) ^ (j + 1) ≤ (1 / 32) ^ (j + 1) := pow_le_pow_left₀ (by positivity) hy _
      have e2 : (16 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ) * u ^ j * d * 32 ^ (j + 1) +
            u ^ (j + 1) * (10 * ((j + 1 : ℕ) : ℝ) * 32 ^ (j + 1) * e))
          = (32 * d * ((j + 1 : ℕ) : ℝ)) * (512 * u) ^ j
            + (5 / 8 * e * ((j + 1 : ℕ) : ℝ)) * (512 * u) ^ (j + 1) := by
        have a1 : (512 * u : ℝ) ^ j = 16 ^ j * 32 ^ j * u ^ j := by
          rw [← mul_pow, ← mul_pow]; norm_num
        rw [pow_succ (512 * u), a1, pow_succ (32 : ℝ), pow_succ u]
        ring
      rw [e2]
      have e3 : (1024 * d) * (((j + 1 : ℕ) : ℝ) * (1 / 32) ^ (j + 1))
          = (32 * d * ((j + 1 : ℕ) : ℝ)) * (1 / 32) ^ j := by
        rw [pow_succ (1 / 32 : ℝ)]; ring
      rw [e3, ← mul_assoc (5 / 8 * e)]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    refine le_trans (sum_le_sum e1) ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have h1 := sum_ngeom_le (y := 1 / 32) (by norm_num) (by norm_num) (Ico 1 (Fintype.card P + 1))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1024 * d by positivity)
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 5 / 8 * e by positivity)
    norm_num at h2 h3 ⊢
    linarith

/-- **6e (change of family)** -/
theorem rat_change (hw : SW adj w u) (hw' : SW adj w' u) (hcl : Close w w' u d) (hu0 : 0 ≤ u)
    (hu : u ≤ 1 / 2 ^ 14) (hd : 0 ≤ d) (S : Finset P) (p : P) :
    |rat w p S - rat w' p S| ≤ 50 * d := by
  have G := good hsym hirr hnb hw hu0 hu
  have G' := good hsym hirr hnb hw' hu0 hu
  set F : Finset P × P → ℝ := fun x => |rat w x.2 x.1 - rat w' x.2 x.1| with hF
  have ne : (univ : Finset (Finset P × P)).Nonempty := ⟨(S, p), mem_univ _⟩
  set D := univ.sup' ne F with hD
  have le_D : ∀ (T : Finset P) (q : P), |rat w q T - rat w' q T| ≤ D :=
    fun T q => le_sup' F (mem_univ (T, q))
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (le_D S p)
  have step : D ≤ 35 * d + D / 40 := by
    refine sup'_le _ _ (fun x _ => ?_)
    obtain ⟨T, q⟩ := x
    simp only [hF]
    by_cases hq : q ∈ T
    · rw [rat_eq hw hq ((G (T.erase q) _ Subset.rfl).1).ne',
        rat_eq hw' hq ((G' (T.erase q) _ Subset.rfl).1).ne', add_sub_add_left_eq_sub]
      exact sum_change hsym hirr hnb G' G hw hw' hcl hu0 hu hd hD0 le_D q T (T.erase q)
    · have h1 := ((G T _ Subset.rfl).1).ne'
      have h2 := ((G' T _ Subset.rfl).1).ne'
      unfold rat
      rw [erase_eq_of_notMem hq, div_self h1, div_self h2, sub_self, abs_zero]
      positivity
  have : D ≤ 50 * d := by linarith
  exact (le_D S p).trans this

/-- **6f, change of family** -/
theorem Tc_change (hw : SW adj w u) (hw' : SW adj w' u) (hv : SW adj v u) (hv' : SW adj v' u)
    (hcw : Close w w' u d) (hcv : Close v v' u d) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2 ^ 14) (hd : 0 ≤ d)
    (p : P) (S : Finset P) : |Tc adj w v p S - Tc adj w' v' p S| ≤ 50 * d := by
  have G := good hsym hirr hnb hw hu0 hu
  have G' := good hsym hirr hnb hw' hu0 hu
  refine le_trans (sum_change hsym hirr hnb G' G hv hv' hcv hu0 hu hd
    (show 0 ≤ 50 * d by positivity)
    (fun S q => rat_change hsym hirr hnb hw hw' hcw hu0 hu hd S q) p S S) ?_
  linarith

end

end Signed
end UVLean
