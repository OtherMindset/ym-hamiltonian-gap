/- Reply 24, job B1 steps 3 to 5 for `V = 1` and scalar fields: weighted bound `Σ w² x² ≤ C Σ w² j²`.
No `sorry`. -/
import LongTable.S11g1
import LongTable.S11d1
import LongTable.S11d2
import LongTable.S11b2
import LongTable.S11b3
import LongTable.Decay5

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

theorem arith_chain {a b d e f c1 c2 K κ : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hκ : 0 ≤ κ)
    (h1 : a ≤ 4 * c2 * K ^ 2 * b) (h2 : b ≤ 64 * κ ^ 4 * d) (h3 : d ≤ 16 * κ ^ 2 * e)
    (h4 : e ≤ 4 * c1 * c2 * K ^ 2 * f) :
    a ≤ 16384 * κ ^ 6 * c1 * c2 ^ 2 * K ^ 4 * f := by
  have hA : 0 ≤ 4 * c2 * K ^ 2 := by positivity
  have hB : 0 ≤ 64 * κ ^ 4 := by positivity
  have hC : 0 ≤ 16 * κ ^ 2 := by positivity
  have e1 : b ≤ 64 * κ ^ 4 * (16 * κ ^ 2 * e) := h2.trans (mul_le_mul_of_nonneg_left h3 hB)
  have e2 : b ≤ 64 * κ ^ 4 * (16 * κ ^ 2 * (4 * c1 * c2 * K ^ 2 * f)) :=
    e1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hC) hB)
  have e3 : a ≤ 4 * c2 * K ^ 2 * (64 * κ ^ 4 * (16 * κ ^ 2 * (4 * c1 * c2 * K ^ 2 * f))) :=
    h1.trans (mul_le_mul_of_nonneg_left e2 hA)
  calc a ≤ _ := e3
    _ = 16384 * κ ^ 6 * c1 * c2 ^ 2 * K ^ 4 * f := by ring

/-- **B1, scalar form (V = 1).** -/
theorem B1_scalar : ∃ C0 : ℝ, 0 < C0 ∧ ∀ (n' : Tor) (N : ℕ) [∀ i, NeZero (n' i)] [∀ i, NeZero (n' i / N)],
    2 ≤ N → (∀ i, N ∣ n' i) → (∀ i, 4 ≤ n' i / N) → ∀ (R : ℕ), 1 ≤ R → R ^ 4 ≤ N →
    ∀ κ : ℝ, 1 ≤ κ → ∀ (S : Finset (Cube.CS n' N)) (m : (Site n' × Fin 3) → (Site n' × Fin 3) → ℝ),
    (∀ u v, m u v = m v u) → (∀ u v, R < dst u.1 v.1 → m u v = 0) →
    (∀ F, κ⁻¹ * Decay.dotP (plaqsY N Finset.univ) F F ≤
        Decay.dotP (plaqsY N Finset.univ) F (Decay.mulP (plaqsY N Finset.univ) m F)) →
    (∀ F, Decay.dotP (plaqsY N Finset.univ) F (Decay.mulP (plaqsY N Finset.univ) m F) ≤
        κ * Decay.dotP (plaqsY N Finset.univ) F F) →
    ∀ K : ℝ, 0 ≤ K →
    (∀ l : Link n', ∀ X ∈ Efree (n' := n') N, ∀ M : ℝ, 0 ≤ M →
      (∀ u ∈ pcell (n' := n') N (csS (n := cn n' N) N l.1), |dT X u| ≤ M) → |X l| ≤ K * M) →
    ∀ x : Link n' → ℝ, XS N S x → ∀ j : Link n' → ℝ,
    (∀ y : Link n' → ℝ, XS N S y →
      Decay.dotP (plaqsY N Finset.univ) (dT y) (Decay.mulP (plaqsY N Finset.univ) m (dT x)) =
        ∑ l, y l * j l) →
    ∀ W : ℝ, C0 * κ ^ 2 * Real.log (2 * N) ≤ W → ∀ w : Site n' → ℝ, WeightOK N W w →
    ∑ l : Link n', w l.1 ^ 2 * x l ^ 2 ≤
      16384 * κ ^ 6 * (3 * ((N : ℝ) + 1) ^ 3) * (3 * (2 * (N : ℝ) + 1) ^ 3) ^ 2 * K ^ 4 *
        ∑ l : Link n', w l.1 ^ 2 * j l ^ 2 := by
  obtain ⟨C0, hC0, hdec⟩ := decay65a
  refine ⟨C0 + 648, by linarith, ?_⟩
  intro n' N _ _ hN2 hd h4 R hR hRN κ hκ S m hsym hrange hlow hup K hK hfb x hx j heq W hW w hw
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := hN0
  have hκ0 : 0 < κ := by linarith
  have hκ2 : 1 ≤ κ ^ 2 := by nlinarith
  have hL1 : 1 ≤ Real.log (2 * N) := log_ge_one hN2
  set L := Real.log (2 * N) with hL
  have hW0' : C0 * κ ^ 2 * L ≤ W := by
    have : 0 ≤ 648 * κ ^ 2 * L := by positivity
    nlinarith
  have hW648 : 648 * κ ^ 2 ≤ W := by nlinarith [mul_le_mul_of_nonneg_left hL1 (by positivity : (0:ℝ) ≤ 648 * κ ^ 2)]
  have hW4 : 4 ≤ W := by nlinarith
  have hW0 : 0 < W := by linarith
  set P := plaqsY N (Finset.univ : Finset (Cube.CS n' N)) with hP
  have hPu : P = Finset.univ := Finset.eq_univ_of_forall (fun u => plaqsY_univ hN0 hd u)
  have hmem : ∀ u, u ∈ P := fun u => by rw [hPu]; exact Finset.mem_univ _
  -- step 3: the vectors σ_l
  choose σ hσs hσ2 hσrep using fun l : Link n' =>
    sigma_exists (n' := n') N (csS (n := cn n' N) N l.1) K hK l (hfb l)
  have hσ1 : ∀ l u, σ l u ^ 2 ≤ K ^ 2 := fun l u =>
    (Finset.single_le_sum (f := fun u => σ l u ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ u)).trans (hσ2 l)
  have hfreeE : ∀ y, XS N S y → y ∈ Efree (n' := n') N := fun y hy => hy.1
  set J' : Site n' × Fin 3 → ℝ := fun u => ∑ l, j l * σ l u with hJ'
  have hkey : ∀ y, XS N S y → ∑ l, y l * j l = Decay.dotP P (dT y) J' := by
    intro y hy
    have e1 : ∀ l, y l = ∑ u, σ l u * dT y u := fun l => hσrep l y (hfreeE y hy)
    unfold Decay.dotP
    rw [hPu]
    calc ∑ l, y l * j l = ∑ l, (∑ u, σ l u * dT y u) * j l := Finset.sum_congr rfl fun l _ => by rw [← e1 l]
      _ = ∑ l, ∑ u, dT y u * (j l * σ l u) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_; ring
      _ = ∑ u, dT y u * ∑ l, j l * σ l u := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.mul_sum]
  -- step 4: J = m⁻¹ J'
  obtain ⟨J, hJ⟩ := Decay.exists_J P m κ hκ0 hlow J'
  have hE : ∀ B, Adm N Finset.univ S B →
      Decay.dotP P (dT B) (Decay.mulP P m (dT x)) = Decay.dotP P (dT B) (Decay.mulP P m J) := by
    intro B hB
    obtain ⟨y, hy1, hy2, hy3⟩ := step2 hN0 hd S B hB
    have hyXS : XS N S y := by
      refine ⟨fun l hl => hy1 l ?_, hy2⟩
      by_contra hcon
      push Not at hcon
      exact hl hcon
    have hdy : dT B = dT y := funext fun u => (hy3 u).symm
    rw [hdy, heq y hyXS, hkey y hyXS]
    unfold Decay.dotP
    exact Finset.sum_congr rfl fun u hu => by rw [hJ u hu]
  have hxAdm : Adm N Finset.univ S x := XS_adm hN0 hd S x hx
  have hmain := hdec n' N hN2 hd h4 R hR hRN κ hκ Finset.univ S m hsym hrange hlow hup x hxAdm J hE W hW0' w hw
  -- step 4b: weighted bound for J
  have hent : ∀ u ∈ P, ∀ v ∈ P, |m u v| ≤ κ := fun u hu v hv => entry_bound P m κ hκ hsym hlow hup hu hv
  obtain ⟨hrow, hcol⟩ := schur_hyp hN1 R hR hRN W κ hκ hW648 hw P m hsym hrange hent
  have hε : 162 * κ / W ≤ 1 / (4 * κ) := by
    rw [div_le_div_iff₀ hW0 (by positivity)]; nlinarith
  have hs := Decay.src_bound P m κ (162 * κ / W) hκ (by positivity) hε hlow (fun u => w u.1)
    (fun u _ => hw.1 _) hrow hcol J
  have hs2 : Decay.dotP P (fun u => w u.1 * J u) (fun u => w u.1 * J u) ≤
      (4 * κ) ^ 2 * Decay.dotP P (fun u => w u.1 * Decay.mulP P m J u) (fun u => w u.1 * Decay.mulP P m J u) := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    unfold Decay.nrmP at h
    rw [mul_pow, Real.sq_sqrt (Decay.dotP_self_nonneg P _),
      Real.sq_sqrt (Decay.dotP_self_nonneg P _)] at h
    exact h
  have hs3 : ∑ u, w u.1 ^ 2 * J u ^ 2 ≤ 16 * κ ^ 2 * ∑ u, w u.1 ^ 2 * J' u ^ 2 := by
    have e1 : Decay.dotP P (fun u => w u.1 * J u) (fun u => w u.1 * J u) = ∑ u, w u.1 ^ 2 * J u ^ 2 := by
      unfold Decay.dotP; rw [hPu]; exact Finset.sum_congr rfl fun u _ => by ring
    have e2 : Decay.dotP P (fun u => w u.1 * Decay.mulP P m J u) (fun u => w u.1 * Decay.mulP P m J u) =
        ∑ u, w u.1 ^ 2 * J' u ^ 2 := by
      unfold Decay.dotP
      rw [Finset.sum_congr rfl (fun u hu => by rw [hJ u hu] : ∀ u ∈ P, w u.1 * Decay.mulP P m J u * (w u.1 * Decay.mulP P m J u) = w u.1 * J' u * (w u.1 * J' u))]
      rw [hPu]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [e1, e2] at hs2; nlinarith [hs2]
  have hmain' : ∑ u, w u.1 ^ 2 * dT x u ^ 2 ≤ 64 * κ ^ 4 * ∑ u, w u.1 ^ 2 * J u ^ 2 := by
    have hm2 : ∑ u ∈ P, w u.1 ^ 2 * dT x u ^ 2 ≤ 64 * κ ^ 4 * ∑ u ∈ P, w u.1 ^ 2 * J u ^ 2 := hmain
    rw [hPu] at hm2; exact hm2
  -- step 5: counting
  set c1 : ℝ := 3 * ((N : ℝ) + 1) ^ 3 with hc1
  set c2 : ℝ := 3 * (2 * (N : ℝ) + 1) ^ 3 with hc2
  have hc20 : 0 ≤ c2 := by positivity
  have hc10 : 0 ≤ c1 := by positivity
  have hAcard : ∀ l : Link n', (((pcell (n' := n') N (csS (n := cn n' N) N l.1)).card : ℕ) : ℝ) ≤ c1 := fun l => by
    have := pcell_card (n' := n') N (csS (n := cn n' N) N l.1)
    have h2 : (((pcell (n' := n') N (csS (n := cn n' N) N l.1)).card : ℕ) : ℝ) ≤ ((3 * (N + 1) ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast this
    simpa [hc1] using h2
  have hdl : ∀ l : Link n', ∀ u ∈ pcell (n' := n') N (csS (n := cn n' N) N l.1), dst u.1 l.1 ≤ N := fun l u hu => by
    have h : ∀ i, n' i = N * (cn n' N) i := fun i => (Nat.mul_div_cancel' (hd i)).symm
    have hn : ∀ i, 0 < (cn n' N) i := fun i => Nat.pos_of_ne_zero (NeZero.ne _)
    exact dst_pcell_link N hN0 h hn h4 _ u hu l rfl
  have hcs := count_src (fun l : Link n' => pcell (n' := n') N (csS (n := cn n' N) N l.1)) σ j
    (fun u => w u.1) (fun l => w l.1) K c1 c2 hc20 hσs hσ1
    (fun l u hu => (w_two hw hN1 hW4 u.1 l.1 (hdl l u hu)).1) (fun u => (hw.1 _).le) hAcard
    (count_links N hN0 hd h4)
  have hsol := count_sol (fun l : Link n' => pcell (n' := n') N (csS (n := cn n' N) N l.1)) σ (dT x)
    (fun u => w u.1) (fun l => w l.1) K c2 hK hσs hσ2
    (fun l u hu => (w_two hw hN1 hW4 u.1 l.1 (hdl l u hu)).2) (fun l => (hw.1 _).le) (count_links N hN0 hd h4)
  have hx_rep : ∀ l, x l = ∑ u, σ l u * dT x u := fun l => hσrep l x (hfreeE x hx)
  have hlhs : ∑ l : Link n', w l.1 ^ 2 * x l ^ 2 = ∑ l : Link n', w l.1 ^ 2 * (∑ u, σ l u * dT x u) ^ 2 :=
    Finset.sum_congr rfl fun l _ => by rw [← hx_rep l]
  rw [hlhs]
  have hJ'sq : ∑ u, w u.1 ^ 2 * J' u ^ 2 ≤ 4 * c1 * c2 * K ^ 2 * ∑ l : Link n', w l.1 ^ 2 * j l ^ 2 := hcs
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg _
  have hK4 : K ^ 4 = K ^ 2 * K ^ 2 := by ring
  have hκ4 : 0 ≤ κ ^ 4 := by positivity
  exact arith_chain hc10 hc20 hκ0.le hsol hmain' hs3 hJ'sq

end Blk
end Lat3
end UVLean
