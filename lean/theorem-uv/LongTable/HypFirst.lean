/- Reply 15, job G: hypothesis (H) for the level-0 data of the first step, from the polylog bounds of `E4`. -/
import LongTable.Torus8b
import LongTable.Poly8a

open MeasureTheory Set Filter Topology UVLean.Poly

namespace UVLean
namespace Stmt2
open UVLean.Stmt

section HF
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
variable (Lg : Lat3.LieData G)

theorem nfirst_ge {a : ℝ} (θ : Bool) : Params.N1 a ≤ Nfirst θ a := by
  unfold Nfirst; cases θ <;> simp <;> omega

theorem nfirst_le {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (θ : Bool) : (Nfirst θ a : ℝ) ≤ 4 * a ^ (-(n1 : ℝ)) := by
  have h := Params.N1_le ha ha1
  have h0 : (0 : ℝ) ≤ Params.N1 a := Nat.cast_nonneg _
  unfold Nfirst; cases θ <;> simp <;> linarith

theorem nfirst_ne_NN {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (h3 : (3 : ℝ) ≤ a ^ (-((n1 : ℝ) - nn))) (θ : Bool) :
    Nfirst θ a ≠ Params.NN a := by
  intro h
  have hN := Params.NN_le ha ha1
  have h1 := Params.N1_ge ha ha1
  have hx : 0 < a ^ (-(nn : ℝ)) := Real.rpow_pos_of_pos ha _
  have e : a ^ (-(n1 : ℝ)) = a ^ (-(nn : ℝ)) * a ^ (-((n1 : ℝ) - nn)) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  have hge : (Params.N1 a : ℝ) ≤ Nfirst θ a := by exact_mod_cast nfirst_ge θ
  have : (Nfirst θ a : ℝ) = Params.NN a := by exact_mod_cast h
  nlinarith

theorem hypH_first {Q : ℝ → ℝ} (hQ : IsPolylog Q) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ → ∀ (θ : Bool) (x : Datum Lg), x.g = g0 θ a →
      x.η ≤ Q a * g0 θ a → HypH Lg a (Nfirst θ a) x := by
  obtain ⟨a1, ha1, h1⟩ := polylog_exists_a0 hQ (t := 1 / 10) (by norm_num)
  obtain ⟨a2, ha2, h2⟩ := Params.rpow_neg_ge (s := 1 / 10) (M := 2 * (4 : ℝ) ^ 2000) (by norm_num)
  obtain ⟨a3, ha3, h3⟩ := Params.rpow_neg_ge (s := (n1 : ℝ) - nn) (M := 3) (by norm_num [n1, nn, eps])
  refine ⟨min (min a1 a2) (min a3 1), by positivity, ?_⟩
  intro a ha haa θ x hg hη
  simp only [lt_min_iff] at haa
  obtain ⟨⟨h1a, h2a⟩, h3a, ha1'⟩ := haa
  have hne := nfirst_ne_NN ha ha1' (h3 a ha h3a) θ
  unfold HypH
  rw [thetaOf, if_neg hne]
  set u : ℝ := a ^ (-(1 / 10 : ℝ)) with hu
  have hu1 : 1 ≤ u := by
    rw [hu, ← Real.rpow_zero a]
    exact Real.rpow_le_rpow_of_exponent_ge ha ha1'.le (by norm_num)
  have hu0 : 0 < u := by linarith
  have hQa : |Q a| ≤ u := h1 a ha h1a
  have hsq : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hg0 : 0 ≤ g0 θ a := Real.sqrt_nonneg _
  have hg1 : g0 θ a ≤ Real.sqrt a := by
    unfold g0; apply Real.sqrt_le_sqrt; cases θ <;> simp <;> linarith
  have hsum : x.g + x.η ≤ 2 * u * Real.sqrt a := by
    have : x.η ≤ u * Real.sqrt a := by
      calc x.η ≤ Q a * g0 θ a := hη
        _ ≤ |Q a| * g0 θ a := mul_le_mul_of_nonneg_right (le_abs_self _) hg0
        _ ≤ u * Real.sqrt a := mul_le_mul hQa hg1 hg0 hu0.le
    have : x.g ≤ u * Real.sqrt a := by
      rw [hg]; calc g0 θ a ≤ Real.sqrt a := hg1
        _ = 1 * Real.sqrt a := by ring
        _ ≤ u * Real.sqrt a := by gcongr
    linarith
  have hN := nfirst_le ha ha1' θ
  have hy : ((a ^ (-(n1 : ℝ))) ^ 2000) = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, hu]; congr 1; norm_num [n1]
  have hNp : ((Nfirst θ a : ℕ) : ℝ) ^ 2000 ≤ (4 : ℝ) ^ 2000 * u := by
    calc ((Nfirst θ a : ℕ) : ℝ) ^ 2000 ≤ (4 * a ^ (-(n1 : ℝ))) ^ 2000 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
      _ = (4 : ℝ) ^ 2000 * u := by rw [mul_pow, hy]
  have e1 : u * u * Real.sqrt a = a ^ (3 / 10 : ℝ) := by
    rw [Real.sqrt_eq_rpow, hu, ← Real.rpow_add ha, ← Real.rpow_add ha]; congr 1; norm_num
  have e2 : a ^ (1 / 5 : ℝ) = a ^ (3 / 10 : ℝ) * u := by
    rw [hu, ← Real.rpow_add ha]; congr 1; norm_num
  have hM : 2 * (4 : ℝ) ^ 2000 ≤ u := h2 a ha h2a
  have hMpos : 0 < (4 : ℝ) ^ 2000 := by positivity
  generalize (4 : ℝ) ^ 2000 = M at hNp hM hMpos
  have hA : 0 ≤ a ^ (3 / 10 : ℝ) := by positivity
  by_cases hnn0 : 0 ≤ x.g + x.η
  swap
  · have : ((Nfirst θ a : ℕ) : ℝ) ^ 2000 * (x.g + x.η) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact this.trans (by positivity)
  calc ((Nfirst θ a : ℕ) : ℝ) ^ 2000 * (x.g + x.η) ≤ (M * u) * (2 * u * Real.sqrt a) := by
        apply mul_le_mul hNp hsum hnn0 (by positivity)
    _ = (2 * M) * (u * u * Real.sqrt a) := by ring
    _ = (2 * M) * a ^ (3 / 10 : ℝ) := by rw [e1]
    _ ≤ u * a ^ (3 / 10 : ℝ) := by gcongr
    _ = a ^ (1 / 5 : ℝ) := by rw [e2]; ring

/-- Hypothesis (H) of the noise step (`N = N₁`) for the middle datum of theory I. -/
theorem hypH_mid :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ → ∀ (x : Datum Lg), x.g = Params.gg a 1 →
      x.η ≤ (Params.N1 a : ℝ) ^ 702 * Real.sqrt a → HypH Lg a (Params.N1 a) x := by
  obtain ⟨a2, ha2, h2⟩ := Params.rpow_neg_ge (s := 1 / 10) (M := (2 : ℝ) ^ 2703) (by norm_num)
  obtain ⟨a3, ha3, h3⟩ := Params.rpow_neg_ge (s := (n1 : ℝ) - nn) (M := 3) (by norm_num [n1, nn, eps])
  refine ⟨min a2 (min a3 1), by positivity, ?_⟩
  intro a ha haa x hg hη
  simp only [lt_min_iff] at haa
  obtain ⟨h2a, h3a, ha1'⟩ := haa
  have hne := nfirst_ne_NN ha ha1' (h3 a ha h3a) false
  have hne' : Params.N1 a ≠ Params.NN a := by simpa [Nfirst] using hne
  unfold HypH
  rw [thetaOf, if_neg hne']
  have hN1 : (1 : ℝ) ≤ Params.N1 a := by
    have : 1 ≤ Params.N1 a := Nat.one_le_two_pow
    exact_mod_cast this
  have hsq : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hN1b := Params.N1_le ha ha1'
  have hg1 : x.g ≤ (Params.N1 a : ℝ) * Real.sqrt a := by
    rw [hg]; unfold Params.gg
    have : Params.mesh a 1 = (Params.N1 a : ℝ) * a := by simp [Params.mesh]
    rw [this, Real.sqrt_mul (by linarith)]
    have : Real.sqrt (Params.N1 a : ℝ) ≤ Params.N1 a := by
      calc Real.sqrt (Params.N1 a : ℝ) ≤ Real.sqrt ((Params.N1 a : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Params.N1 a := Real.sqrt_sq (by linarith)
    exact mul_le_mul_of_nonneg_right this hsq
  have hpow : (Params.N1 a : ℝ) ≤ (Params.N1 a : ℝ) ^ 702 := le_self_pow₀ hN1 (by norm_num)
  have hsum : x.g + x.η ≤ 2 * (Params.N1 a : ℝ) ^ 702 * Real.sqrt a := by
    have : (Params.N1 a : ℝ) * Real.sqrt a ≤ (Params.N1 a : ℝ) ^ 702 * Real.sqrt a :=
      mul_le_mul_of_nonneg_right hpow hsq
    linarith
  by_cases hnn0 : 0 ≤ x.g + x.η
  swap
  · have : ((Params.N1 a : ℕ) : ℝ) ^ 2000 * (x.g + x.η) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact this.trans (by positivity)
  set y : ℝ := a ^ (-(n1 : ℝ)) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos ha _
  have hN2 : ((Params.N1 a : ℕ) : ℝ) ^ 2702 ≤ (2 : ℝ) ^ 2702 * a ^ (-((n1 : ℝ) * 2702)) := by
    calc ((Params.N1 a : ℕ) : ℝ) ^ 2702 ≤ (2 * y) ^ 2702 := pow_le_pow_left₀ (by linarith) hN1b _
      _ = (2 : ℝ) ^ 2702 * a ^ (-((n1 : ℝ) * 2702)) := by
          have hy2 : y ^ 2702 = a ^ (-((n1 : ℝ) * 2702)) := by
            rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; push_cast; ring
          rw [mul_pow, hy2]
  have e1 : a ^ (-((n1 : ℝ) * 2702)) * Real.sqrt a = a ^ (1 / 2 - (n1 : ℝ) * 2702) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha]; congr 1; ring
  have e2 : a ^ (1 / 2 - (n1 : ℝ) * 2702) = a ^ (1 / 5 : ℝ) * a ^ (1 / 2 - (n1 : ℝ) * 2702 - 1 / 5) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  have e3 : a ^ (1 / 2 - (n1 : ℝ) * 2702 - 1 / 5) ≤ a ^ (1 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ha ha1'.le (by norm_num [n1])
  have hM : (2 : ℝ) ^ 2703 ≤ a ^ (-(1 / 10 : ℝ)) := h2 a ha h2a
  have hone : a ^ (1 / 10 : ℝ) * a ^ (-(1 / 10 : ℝ)) = 1 := by
    rw [← Real.rpow_add ha]; simp
  have hA : 0 < a ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos ha _
  have hB : 0 < a ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos ha _
  have hMa : (2 : ℝ) ^ 2703 * a ^ (1 / 10 : ℝ) ≤ 1 := by
    calc (2 : ℝ) ^ 2703 * a ^ (1 / 10 : ℝ) ≤ a ^ (-(1 / 10 : ℝ)) * a ^ (1 / 10 : ℝ) := by gcongr
      _ = 1 := by rw [mul_comm]; exact hone
  have hv : 0 ≤ a ^ (-((n1 : ℝ) * 2702)) := by positivity
  have hpow2 : (2 : ℝ) ^ 2703 = 2 * (2 : ℝ) ^ 2702 := by rw [pow_succ]; ring
  have hN3 : ((Params.N1 a : ℕ) : ℝ) ^ 2000 * ((Params.N1 a : ℕ) : ℝ) ^ 702 =
      ((Params.N1 a : ℕ) : ℝ) ^ 2702 := by rw [← pow_add]
  calc ((Params.N1 a : ℕ) : ℝ) ^ 2000 * (x.g + x.η)
      ≤ ((Params.N1 a : ℕ) : ℝ) ^ 2000 * (2 * (Params.N1 a : ℝ) ^ 702 * Real.sqrt a) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * ((Params.N1 a : ℕ) : ℝ) ^ 2702 * Real.sqrt a := by rw [← hN3]; ring
    _ ≤ 2 * ((2 : ℝ) ^ 2702 * a ^ (-((n1 : ℝ) * 2702))) * Real.sqrt a := by gcongr
    _ = (2 : ℝ) ^ 2703 * (a ^ (-((n1 : ℝ) * 2702)) * Real.sqrt a) := by rw [hpow2]; ring
    _ = (2 : ℝ) ^ 2703 * (a ^ (1 / 5 : ℝ) * a ^ (1 / 2 - (n1 : ℝ) * 2702 - 1 / 5)) := by rw [e1, e2]
    _ ≤ (2 : ℝ) ^ 2703 * (a ^ (1 / 5 : ℝ) * a ^ (1 / 10 : ℝ)) := by gcongr
    _ = a ^ (1 / 5 : ℝ) * ((2 : ℝ) ^ 2703 * a ^ (1 / 10 : ℝ)) := by ring
    _ ≤ a ^ (1 / 5 : ℝ) * 1 := by gcongr
    _ = a ^ (1 / 5 : ℝ) := by ring

end HF
end Stmt2
end UVLean
