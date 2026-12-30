/- Reply 22, A6 (second half), part 3: `Σ|x_e|² ≤ C N^{10} ‖L⁰x‖²` for `V = 1`. No `sorry`. -/
import LongTable.S10f2
import LongTable.S8m2

open MeasureTheory

namespace UVLean
namespace Lat3
namespace Blk
open Cube7

variable {n n' : Tor}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable (Lg : LieData G)

/-- injectivity of the embedding of the coarse sites -/
theorem embSite_inj [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i)
    (hn : ∀ i, 0 < n i) : Function.Injective (embSite N n' : Site n → Site n') := by
  intro q q' hq
  funext i
  have hi := congrFun hq i
  haveI : NeZero (n i) := ⟨(hn i).ne'⟩
  haveI : NeZero (n' i) := ⟨by rw [h]; exact (Nat.mul_pos hN (hn i)).ne'⟩
  have lt : ∀ r : Site n, N * (r i).val < n' i := by
    intro r
    rw [h i]
    have h1 := ZMod.val_lt (r i)
    have : N * ((r i).val + 1) ≤ N * n i := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add] at this
    omega
  have := congrArg ZMod.val hi
  simp only [embSite] at this
  rw [ZMod.val_natCast_of_lt (lt q), ZMod.val_natCast_of_lt (lt q')] at this
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hN this)

open Classical in
/-- the finite set of plaquettes `(z, I)` of the closed cell -/
noncomputable def Pset (N : ℕ) : Finset (ZP × Fin 3) :=
  ((Fintype.piFinset fun _ : Fin 3 => Finset.Icc (0 : ℤ) N) ×ˢ (Finset.univ : Finset (Fin 3))).filter
    fun p => PlaqIn (N : ℤ) p.1 p.2

theorem mem_Pset (N : ℕ) (p : ZP × Fin 3) : p ∈ Pset N ↔ PlaqIn (N : ℤ) p.1 p.2 := by
  classical
  unfold Pset
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ,
    and_true]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨fun i => h.1 i, h⟩

theorem card_Pset (N : ℕ) : (Pset N).card ≤ 3 * (N + 1) ^ 3 := by
  classical
  unfold Pset
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Fintype.card_piFinset]
  simp [Finset.prod_const]
  omega

/-- the sum of squares of `f` over the closed cell of `q` -/
noncomputable def SqC [∀ i, NeZero (n' i)] (N : ℕ) (q : Site n) (f : Site n' → Fin 3 → Lg.𝔤) : ℝ :=
  ∑ p ∈ Pset N, ‖f (embSite N n' q + dsp n' p.1) p.2‖ ^ 2

theorem sum_SqC_le [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i)
    (hn : ∀ i, 0 < n i) (f : Site n' → Fin 3 → Lg.𝔤) :
    ∑ q : Site n, SqC Lg N q f ≤ (Pset N).card * Cov.sq f := by
  unfold SqC
  rw [Finset.sum_comm]
  have : ∀ p : ZP × Fin 3, ∑ q : Site n, ‖f (embSite N n' q + dsp n' p.1) p.2‖ ^ 2 ≤
      ∑ w : Site n', ∑ I : Fin 3, ‖f w I‖ ^ 2 := by
    intro p
    have inj : Function.Injective (fun q : Site n => embSite N n' q + dsp n' p.1) :=
      fun a b hab => embSite_inj N hN h hn (add_right_cancel hab)
    calc ∑ q : Site n, ‖f (embSite N n' q + dsp n' p.1) p.2‖ ^ 2
        = ∑ w ∈ Finset.univ.image (fun q : Site n => embSite N n' q + dsp n' p.1), ‖f w p.2‖ ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ hab => inj hab)]
      _ ≤ ∑ w : Site n', ‖f w p.2‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ ∑ w : Site n', ∑ I : Fin 3, ‖f w I‖ ^ 2 :=
          Finset.sum_le_sum fun w _ => Finset.single_le_sum (f := fun I => ‖f w I‖ ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ p.2)
  calc _ ≤ ∑ p ∈ Pset N, ∑ w : Site n', ∑ I : Fin 3, ‖f w I‖ ^ 2 := Finset.sum_le_sum fun p _ => this p
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; rfl

theorem sum_fiber_le [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i)
    (hn : ∀ i, 0 < n i) (F : Site n → ℝ) (hF : ∀ q, 0 ≤ F q) :
    ∑ z : Site n', F (csS (n := n) N z) ≤ (N : ℝ) ^ 3 * ∑ q : Site n, F q := by
  haveI : NeZero N := ⟨hN.ne'⟩
  let φ : Site n' → Site n × (Fin 3 → Fin N) := fun z => (csS (n := n) N z, fun i => ⟨rm N z i, rm_lt N hN z i⟩)
  have inj : Function.Injective φ := by
    intro z z' hz
    have h1 : csS (n := n) N z = csS (n := n) N z' := congrArg Prod.fst hz
    have h2 : rmv N z = rmv N z' := by
      funext i
      have := congrFun (congrArg Prod.snd hz) i
      simp only [rmv]
      exact_mod_cast congrArg Fin.val this
    rw [site_decomp N hN h hn z, site_decomp N hN h hn z', h1, h2]
  calc ∑ z : Site n', F (csS (n := n) N z)
      = ∑ y ∈ Finset.univ.image φ, F y.1 := by
        rw [Finset.sum_image (fun a _ b _ hab => inj hab)]
    _ ≤ ∑ y : Site n × (Fin 3 → Fin N), F y.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hF y.1)
    _ = (N : ℝ) ^ 3 * ∑ q : Site n, F q := by
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]

section
variable [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [T2Space G] [SecondCountableTopology G]

theorem x_sq_le (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (x : Link n' → Lg.𝔤) (hx : ∀ l, ¬ isFree N l → x l = 0)
    (l : Link n') :
    ‖x l‖ ^ 2 ≤ (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 2 * SqC Lg N (csS (n := n) N l.1) (Ext.L0 Lg (1 : Conf n' G) x) := by
  set q := csS (n := n) N l.1
  set S := SqC Lg N q (Ext.L0 Lg (1 : Conf n' G) x) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have := free_bound_one Lg E E3 hρ N hN h hn x hx q (Real.sqrt S) (Real.sqrt_nonneg _) (fun z I hzI => by
    have hp : (z, I) ∈ Pset N := (mem_Pset N (z, I)).2 hzI
    have h1 : ‖Ext.L0 Lg (1 : Conf n' G) x (embSite N n' q + dsp n' z) I‖ ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun p : ZP × Fin 3 => ‖Ext.L0 Lg (1 : Conf n' G) x (embSite N n' q + dsp n' p.1) p.2‖ ^ 2)
        (fun _ _ => by positivity) hp
    exact (Real.le_sqrt (norm_nonneg _) hS0).2 h1) l rfl
  calc ‖x l‖ ^ 2 ≤ (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2 * Real.sqrt S) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hS0]

/-- **A6, second half, `V = 1`.** `Σ_l |x_l|² ≤ 9 (8πρ)² N⁷ (N+1)³ ‖L⁰x‖²` for `x` supported on free links. -/
theorem sum_x_sq_le (E : LieEst Lg) (E3 : LieEst3 Lg) (hρ : 1 ≤ Lg.ρ) (N : ℕ) (hN : 0 < N)
    (h : ∀ i, n' i = N * n i) (hn : ∀ i, 0 < n i) (x : Link n' → Lg.𝔤) (hx : ∀ l, ¬ isFree N l → x l = 0) :
    ∑ l : Link n', ‖x l‖ ^ 2 ≤
      9 * (8 * Real.pi * Lg.ρ) ^ 2 * (N : ℝ) ^ 7 * ((N : ℝ) + 1) ^ 3 * Cov.sq (Ext.L0 Lg (1 : Conf n' G) x) := by
  set f := Ext.L0 Lg (1 : Conf n' G) x
  set K2 := (8 * Real.pi * Lg.ρ * (N : ℝ) ^ 2) ^ 2 with hK2
  have hK0 : 0 ≤ K2 := by positivity
  have hF : ∀ q : Site n, 0 ≤ SqC Lg N q f := fun q => Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ l : Link n', ‖x l‖ ^ 2
      ≤ ∑ l : Link n', K2 * SqC Lg N (csS (n := n) N l.1) f := Finset.sum_le_sum fun l _ => x_sq_le Lg E E3 hρ N hN h hn x hx l
    _ = 3 * (K2 * ∑ z : Site n', SqC Lg N (csS (n := n) N z) f) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        push_cast
        ring
    _ ≤ 3 * (K2 * ((N : ℝ) ^ 3 * ∑ q : Site n, SqC Lg N q f)) := by
        gcongr
        exact sum_fiber_le N hN h hn (fun q => SqC Lg N q f) hF
    _ ≤ 3 * (K2 * ((N : ℝ) ^ 3 * ((Pset N).card * Cov.sq f))) := by
        gcongr
        exact sum_SqC_le Lg N hN h hn f
    _ ≤ 3 * (K2 * ((N : ℝ) ^ 3 * ((3 * ((N : ℝ) + 1) ^ 3) * Cov.sq f))) := by
        have hc : ((Pset N).card : ℝ) ≤ 3 * ((N : ℝ) + 1) ^ 3 := by exact_mod_cast card_Pset N
        have hsq : 0 ≤ Cov.sq f := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        gcongr
    _ = _ := by rw [hK2]; ring

end

end Blk
end Lat3
end UVLean
