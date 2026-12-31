/- Job Eb7, part 7: `r_e` and `r_p` are local (7d). No `sorry`. -/
import LongTable.Eb7f

open Finset UVLean.QuadBound UVLean.Curl2 UVLean.Lat3

namespace UVLean.Eb
set_option linter.unusedSectionVars false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable {D : Gauge G} {Lg : LieData G}
variable {L : ℕ} [NeZero L] {s t : Step G L}

/-- balls compose -/
theorem ball_add {e l l' : Link L} {r n : ℕ} (h : l ∈ Ball (a := L) (b := L) e r)
    (h' : l' ∈ Ball (a := L) (b := L) l n) : l' ∈ Ball (a := L) (b := L) e (r + n) := by
  induction n generalizing l' with
  | zero =>
    simp only [Ball, mem_singleton] at h'
    subst h'
    exact h
  | succ n ih =>
    simp only [Ball, mem_biUnion] at h'
    obtain ⟨m, hm, p, hp, hl⟩ := h'
    exact ball_step (ih hm) hp hl

/-- two steps with the same numbers, whose two configurations agree within `N` of `e` -/
structure Agree (s t : Step G L) (e : Link L) (N : ℕ) : Prop where
  c : s.c = t.c
  τ : s.τ = t.τ
  j : s.j = t.j
  m : s.m = t.m
  U : ∀ l ∈ Ball (a := L) (b := L) e N, s.U l = t.U l
  U' : ∀ l ∈ Ball (a := L) (b := L) e N, s.U' l = t.U' l

theorem Agree.θF {e : Link L} {N n : ℕ} (A : Agree s t e N) (hn : n + 1 ≤ N) :
    ∀ l ∈ Ball (a := L) (b := L) e n,
      s.θ Lg l = t.θ Lg l ∧ s.U l = t.U l ∧ ∀ p ∈ plaqOf l, s.F Lg p = t.F Lg p := by
  intro l hl
  have hl' : l ∈ Ball (a := L) (b := L) e N := ball_mono e (by omega) hl
  refine ⟨?_, A.U l hl', fun p hp => ?_⟩
  · show Lg.Log ((s.U l)⁻¹ * s.U' l) = Lg.Log ((t.U l)⁻¹ * t.U' l)
    rw [A.U l hl', A.U' l hl']
  · show Lg.Log (holS s.U p) = Lg.Log (holS t.U p)
    have h : ∀ k ∈ linksOf p, s.U k = t.U k := fun k hk =>
      A.U k (ball_mono e hn (ball_step hl hp hk))
    have h1 := h (p, 0) (by simp [linksOf])
    have h2 := h (p + e0, 1) (by simp [linksOf])
    have h3 := h (p + e1, 0) (by simp [linksOf])
    have h4 := h (p, 1) (by simp [linksOf])
    unfold holS
    rw [h1, h2, h3, h4]

theorem Agree.num {e : Link L} {N : ℕ} (A : Agree s t e N) :
    s.S = t.S ∧ s.κ Lg = t.κ Lg := by
  unfold Step.S Step.κ
  rw [A.j, A.c]
  exact ⟨rfl, rfl⟩

/-- `w_i` near `e` -/
theorem wS_local {e : Link L} {N n r : ℕ} (A : Agree s t e N) (hn : n + 1 ≤ N)
    (hr : r + (s.m + 1) ≤ n) (l : Link L) (hl : l ∈ Ball (a := L) (b := L) e r)
    (i : ℕ) (hi : i ≤ s.S) : wS Lg s i l = wS Lg t i l := by
  have h := w_local Lg s.U t.U s.S (s.κ Lg) (s.θ Lg) (t.θ Lg) (s.F Lg) (t.F Lg) e n
    (A.θF hn) (s.m + 1) r hr l hl i hi
  unfold wS
  rw [h, ← A.m, ← (A.num (Lg := Lg)).1, ← (A.num (Lg := Lg)).2]

theorem xF_local {e : Link L} {N n r : ℕ} (A : Agree s t e N) (hn : n + 1 ≤ N)
    (hr : r + (s.m + 1) ≤ n) (l : Link L) (hl : l ∈ Ball (a := L) (b := L) e r)
    (i : ℕ) (hi : i ≤ s.S) :
    xF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i l
      = xF Lg t.U t.S (t.m + 1) (t.κ Lg) (t.θ Lg) (t.F Lg) i l := by
  have hln : l ∈ Ball (a := L) (b := L) e n := ball_mono e (by omega) hl
  have hw := wS_local (Lg := Lg) A hn hr l hl i hi
  unfold wS at hw
  obtain ⟨h1, h2, -⟩ := A.θF (Lg := Lg) hn l hln
  have ez : ∀ u : Step G L, xF Lg u.U u.S (u.m + 1) (u.κ Lg) (u.θ Lg) (u.F Lg) i l
      = u.U l * Lg.expo (((i : ℝ) / u.S) • u.θ Lg l
          + wU Lg u.U u.S (u.m + 1) (u.κ Lg) (u.θ Lg) (u.F Lg) i l) := fun u => rfl
  rw [ez s, ez t, h1, h2, hw, (A.num (Lg := Lg)).1]

/-- **7d, `r_e` is local**: radius `m+2` around the link -/
theorem rE_local {e : Link L} (A : Agree s t e (s.m + 2)) : rE Lg s e = rE Lg t e := by
  have he : e ∈ Ball (a := L) (b := L) e 0 := by simp [Ball]
  have hr : 0 + (s.m + 1) ≤ s.m + 1 := by omega
  have hn : s.m + 1 + 1 ≤ s.m + 2 := le_rfl
  obtain ⟨hθ, -, -⟩ := A.θF (Lg := Lg) hn e (ball_mono e (Nat.zero_le _) he)
  unfold rE
  rw [← A.τ, ← (A.num (Lg := Lg)).1]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  have hi1 : i + 1 ≤ s.S := by have := mem_range.1 hi; omega
  have hi0 : i ≤ s.S := by omega
  have hξ : s.ξ Lg i e = t.ξ Lg i e := by
    show ((s.S : ℝ)) • Lg.Log (_⁻¹ * _) = ((t.S : ℝ)) • Lg.Log (_⁻¹ * _)
    rw [xF_local A hn hr e he i hi0, xF_local A hn hr e he (i + 1) hi1,
      (A.num (Lg := Lg)).1]
  rw [hξ, hθ, wS_local A hn hr e he i hi0, wS_local A hn hr e he (i + 1) hi1]

/-- **7d, `r_p` is local**: radius `m+3` around the first link of the plaquette -/
theorem rP_local {p : Sites L} (A : Agree s t ((p, 0) : Link L) (s.m + 3)) :
    rP D Lg s p = rP D Lg t p := by
  set e : Link L := (p, 0) with he
  have he0 : e ∈ Ball (a := L) (b := L) e 0 := by simp [Ball]
  have h1 : ∀ l ∈ linksOf (a := L) (b := L) p, l ∈ Ball (a := L) (b := L) e 1 := by
    intro l hl
    refine ball_step he0 ?_ hl
    rw [he]; unfold plaqOf; simp
  have hr : 1 + (s.m + 1) ≤ s.m + 2 := by omega
  have hn : s.m + 2 + 1 ≤ s.m + 3 := le_rfl
  have hF : s.F Lg p = t.F Lg p := by
    refine (A.θF (Lg := Lg) hn e (ball_mono e (Nat.zero_le _) he0)).2.2 p ?_
    rw [he]; unfold plaqOf; simp
  unfold rP
  rw [← A.c, ← A.τ, ← (A.num (Lg := Lg)).1]
  congr 2
  unfold Sp
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ s.S := by have := mem_range.1 hi; omega
  have hx : holS (xF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i) p
      = holS (xF Lg t.U s.S (t.m + 1) (t.κ Lg) (t.θ Lg) (t.F Lg) i) p := by
    have h : ∀ l ∈ linksOf (a := L) (b := L) p,
        xF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i l
          = xF Lg t.U s.S (t.m + 1) (t.κ Lg) (t.θ Lg) (t.F Lg) i l := by
      intro l hl
      have := xF_local (Lg := Lg) A hn hr l (h1 l hl) i hi'
      rwa [← (A.num (Lg := Lg)).1] at this
    have a1 := h (p, 0) (by simp [linksOf])
    have a2 := h (p + e0, 1) (by simp [linksOf])
    have a3 := h (p + e1, 0) (by simp [linksOf])
    have a4 := h (p, 1) (by simp [linksOf])
    unfold holS
    rw [a1, a2, a3, a4]
  have hΦ : PhiF Lg s.U s.S (s.m + 1) (s.κ Lg) (s.θ Lg) (s.F Lg) i p
      = PhiF Lg t.U s.S (t.m + 1) (t.κ Lg) (t.θ Lg) (t.F Lg) i p := by
    have eP : ∀ (u : Step G L) (S : ℕ),
        PhiF Lg u.U S (u.m + 1) (u.κ Lg) (u.θ Lg) (u.F Lg) i p
          = u.F Lg p + curlU Lg u.U (((i : ℝ) / S) • u.θ Lg
              + wU Lg u.U S (u.m + 1) (u.κ Lg) (u.θ Lg) (u.F Lg) i) p := by
      intro u S
      unfold PhiF wU
      rw [map_add, map_smul, add_assoc]
      rfl
    rw [eP s s.S, eP t s.S, hF]
    congr 1
    refine curl_congr Lg _ _ _ _ p (fun l hl => ?_) (fun l hl => ?_)
    · exact A.U l (ball_mono e (by omega) (h1 l hl))
    · have hθ := (A.θF (Lg := Lg) hn l (ball_mono e (by omega) (h1 l hl))).1
      have hw := wS_local (Lg := Lg) A hn hr l (h1 l hl) i hi'
      unfold wS at hw
      rw [← (A.num (Lg := Lg)).1] at hw
      have ez : ∀ u : Step G L, (((i : ℝ) / s.S) • u.θ Lg
          + wU Lg u.U s.S (u.m + 1) (u.κ Lg) (u.θ Lg) (u.F Lg) i) l
          = ((i : ℝ) / s.S) • u.θ Lg l
            + wU Lg u.U s.S (u.m + 1) (u.κ Lg) (u.θ Lg) (u.F Lg) i l := fun u => rfl
      rw [ez s, ez t, hθ, hw]
  beta_reduce
  rw [hx, hΦ]

end
end UVLean.Eb
