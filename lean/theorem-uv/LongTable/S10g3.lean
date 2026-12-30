/- Reply 22, A6 (second half), part 6: `Σ|x_e|² ≤ C N^{10} ‖L⁰x‖²` for a general `V`. No `sorry`. -/
import LongTable.S10g2

namespace UVLean
namespace Lat3
namespace Blk
open Cube7

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

section
variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)]

theorem sum_shift_x_le (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i)
    (x : Link n' → Lg.𝔤) (p : ZP × Fin 3) (μ ν : Fin 3) :
    ∑ q : Site n, ‖x (shift μ (embSite N n' q + dsp n' p.1), ν)‖ ^ 2 ≤ ∑ l : Link n', ‖x l‖ ^ 2 := by
  have inj : Function.Injective (fun q : Site n => shift μ (embSite N n' q + dsp n' p.1)) := by
    intro a b hab
    have : embSite N n' a + dsp n' p.1 = embSite N n' b + dsp n' p.1 := add_right_cancel hab
    exact embSite_inj N hN h hn (add_right_cancel this)
  calc ∑ q : Site n, ‖x (shift μ (embSite N n' q + dsp n' p.1), ν)‖ ^ 2
      = ∑ w ∈ Finset.univ.image (fun q : Site n => shift μ (embSite N n' q + dsp n' p.1)), ‖x (w, ν)‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ hab => inj hab)]
    _ ≤ ∑ w : Site n', ‖x (w, ν)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ ∑ l : Link n', ‖x l‖ ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        exact Finset.single_le_sum (f := fun ν => ∑ w : Site n', ‖x (w, ν)‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ ν)

theorem sum_Mq2_le (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (c : ℝ)
    (v : Conf n' G) (x : Link n' → Lg.𝔤) :
    ∑ q : Site n, Mq2 Lg N q c v x ≤
      (Pset N).card * (2 * Cov.sq (Ext.L0 Lg v x) + 8 * c ^ 2 * ∑ l : Link n', ‖x l‖ ^ 2) := by
  unfold Mq2
  rw [Finset.sum_comm]
  have key : ∀ p ∈ Pset N, ∑ q : Site n, (2 * ‖Ext.L0 Lg v x (embSite N n' q + dsp n' p.1) p.2‖ ^ 2 +
      4 * c ^ 2 * (‖x (shift (planeDirs p.2).1 (embSite N n' q + dsp n' p.1), (planeDirs p.2).2)‖ ^ 2 +
        ‖x (shift (planeDirs p.2).2 (embSite N n' q + dsp n' p.1), (planeDirs p.2).1)‖ ^ 2)) ≤
      2 * Cov.sq (Ext.L0 Lg v x) + 8 * c ^ 2 * ∑ l : Link n', ‖x l‖ ^ 2 := by
    intro p _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    have f1 := sum_SqC_le Lg N hN h hn (Ext.L0 Lg v x)
    have s1 := sum_shift_x_le Lg N hN h hn x p (planeDirs p.2).1 (planeDirs p.2).2
    have s2 := sum_shift_x_le Lg N hN h hn x p (planeDirs p.2).2 (planeDirs p.2).1
    have inj : Function.Injective (fun q : Site n => embSite N n' q + dsp n' p.1) :=
      fun a b hab => embSite_inj N hN h hn (add_right_cancel hab)
    have s0 : ∑ q : Site n, ‖Ext.L0 Lg v x (embSite N n' q + dsp n' p.1) p.2‖ ^ 2 ≤ Cov.sq (Ext.L0 Lg v x) := by
      calc ∑ q : Site n, ‖Ext.L0 Lg v x (embSite N n' q + dsp n' p.1) p.2‖ ^ 2
          = ∑ w ∈ Finset.univ.image (fun q : Site n => embSite N n' q + dsp n' p.1), ‖Ext.L0 Lg v x w p.2‖ ^ 2 := by
            rw [Finset.sum_image (fun a _ b _ hab => inj hab)]
        _ ≤ ∑ w : Site n', ‖Ext.L0 Lg v x w p.2‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
        _ ≤ Cov.sq (Ext.L0 Lg v x) :=
            Finset.sum_le_sum fun w _ => Finset.single_le_sum (f := fun I => ‖Ext.L0 Lg v x w I‖ ^ 2)
              (fun _ _ => by positivity) (Finset.mem_univ p.2)
    have c0 : 0 ≤ c ^ 2 := sq_nonneg c
    nlinarith
  calc _ ≤ ∑ p ∈ Pset N, (2 * Cov.sq (Ext.L0 Lg v x) + 8 * c ^ 2 * ∑ l : Link n', ‖x l‖ ^ 2) :=
        Finset.sum_le_sum key
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end

section
variable [T2Space G] [SecondCountableTopology G] [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)]

/-- **A6, second half, general `V`.**  If for every coarse cell `q` there is a gauge `k` in which the
twelve links of the box `q + {0,1}³` of `V^k` have `dist1 ≤ t`, and `t` is small, then
`Σ_l |x_l|² ≤ 36 (8πρ)² N⁷ (N+1)³ ‖L⁰x‖²` for `x` supported on free links. -/
theorem sum_x_sq_gen (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (V : Conf n G) (x : Link n' → Lg.𝔤)
    (hx : ∀ l, ¬ isFree N l → x l = 0) (t : ℝ) (ht : 0 ≤ t)
    (hgauge : ∀ q : Site n, ∃ k : Site n → G, ∀ (u : Fin 3 → ℕ) (μ : Fin 3), (∀ i, u i ≤ 1) → u μ = 0 →
      Lg.dist1 (gact k V (fun i => q i + ((u i : ℕ) : ZMod (n i)), μ)) ≤ t)
    (hsmall : 144 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (E.C * t) ^ 2 ≤ 1) :
    ∑ l : Link n', ‖x l‖ ^ 2 ≤
      36 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 *
        Cov.sq (Ext.L0 Lg (Ucfg N (1 : Link n' → G) V) x) := by
  choose k hk using hgauge
  set v := Ucfg N (1 : Link n' → G) V with hvd
  set X := ∑ l : Link n', ‖x l‖ ^ 2 with hX
  set S := Cov.sq (Ext.L0 Lg v x) with hSd
  set c := E.C * t with hc
  set K2 := (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 2 with hK2
  have hK0 : 0 ≤ K2 := by positivity
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hM0 : ∀ q : Site n, 0 ≤ Mq2 Lg N q c v x := fun q => Finset.sum_nonneg fun _ _ => by positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => by positivity
  have step1 : X ≤ 3 * (K2 * ∑ z : Site n', Mq2 Lg N (csS (n := n) N z) c v x) := by
    calc X ≤ ∑ l : Link n', K2 * Mq2 Lg N (csS (n := n) N l.1) c v x :=
          Finset.sum_le_sum fun l _ => cell_bound Lg E E3 hρ N hN h hn V x hx (csS (n := n) N l.1) t ht
            (k (csS (n := n) N l.1)) (hk _) l rfl
      _ = _ := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          push_cast; ring
  have step2 := sum_fiber_le N hN h hn (fun q => Mq2 Lg N q c v x) hM0
  have step3 := sum_Mq2_le Lg N hN h hn c v x
  have hP : ((Pset N).card : ℝ) ≤ 3 * ((N : ℝ) + 1) ^ 3 := by exact_mod_cast card_Pset N
  have hP0 : (0 : ℝ) ≤ (Pset N).card := Nat.cast_nonneg _
  set P : ℝ := ((Pset N).card : ℝ)
  set Y := 3 * K2 * (N : ℝ) ^ 3 with hY
  have hY0 : 0 ≤ Y := by positivity
  have h2 : X ≤ Y * (P * (2 * S + 8 * c ^ 2 * X)) := by
    calc X ≤ 3 * (K2 * ((N : ℝ) ^ 3 * ∑ q : Site n, Mq2 Lg N q c v x)) := by
          refine step1.trans ?_
          gcongr
      _ ≤ 3 * (K2 * ((N : ℝ) ^ 3 * (P * (2 * S + 8 * c ^ 2 * X)))) := by gcongr
      _ = _ := by rw [hY]; ring
  have hB : 8 * Y * P * c ^ 2 ≤ 1 / 2 := by
    have : 8 * Y * P * c ^ 2 ≤ 8 * Y * (3 * ((N : ℝ) + 1) ^ 3) * c ^ 2 := by gcongr
    have e : 8 * Y * (3 * ((N : ℝ) + 1) ^ 3) * c ^ 2 =
        72 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * (E.C * t) ^ 2 := by
      rw [hY, hK2, hc]; ring
    rw [e] at this
    linarith
  have h3 : X ≤ 2 * Y * P * S + 8 * Y * P * c ^ 2 * X := by nlinarith
  have h4 : X ≤ 4 * Y * P * S := by nlinarith
  have h5 : 4 * Y * P * S ≤ 4 * Y * (3 * ((N : ℝ) + 1) ^ 3) * S := by gcongr
  calc X ≤ 4 * Y * (3 * ((N : ℝ) + 1) ^ 3) * S := h4.trans h5
    _ = _ := by rw [hY, hK2]; ring

end

end Blk
end Lat3
end UVLean
