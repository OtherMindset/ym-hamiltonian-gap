/- Job Eb7, part 9: everything for `U(1)` and `SU(2)`.  No `sorry`. -/
import LongTable.Eb7h

open UVLean.Rp UVLean.Gauss MeasureTheory UVLean.Lat3 UVLean.QuadBound

namespace UVLean.Eb

/-- **7c**: the flat local term is one number, on every torus and at every plaquette -/
def S7c {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
    (D : Gauge G) (Lg : LieData G) : Prop :=
  ∀ (L : ℕ) [NeZero L] (s : Step G L), 0 < s.τ → ∀ (p : Sites L) (k : ℕ), 2 * k + 1 < L →
    T1 D Lg s p k = T1abs D Lg s.δ s.τ (s.κ Lg) s.j k

theorem eb7_U1 : S7a U1 lieU1 ∧ S7b U1 lieU1 ∧ S7c U1 lieU1 ∧ S7d U1 lieU1 := by
  obtain ⟨hK, hH, hG⟩ := hyps_U1
  obtain ⟨h50a, h50, -, h5a, -, -, -, -, h61⟩ := eb5_U1
  have hρ1 : 1 ≤ lieU1.ρ := le_refl (1 : ℝ)
  have hρ2 : lieU1.ρ ≤ 2 := show (1 : ℝ) ≤ 2 by norm_num
  obtain ⟨C3, C30, h3⟩ := u1_3d
  refine ⟨s7a hK U1_plaq.cont h50a h50 h5a h61,
    s7b' grp_U1 hK U1_plaq.cont hH hG u1_norm_Log_le h50 h5a h61,
    fun L _ s hτ p k hk => T1_eq_abs hK s hτ p k hk,
    s7d (C := 0) chart_U1 C30 h3 grp_U1 hρ1 f_quart_U1 (Log_le_chord hρ2)⟩

theorem eb7_SU2 : S7a SU2 lieSU2 ∧ S7b SU2 lieSU2 ∧ S7c SU2 lieSU2 ∧ S7d SU2 lieSU2 := by
  obtain ⟨hK, hH, hG⟩ := hyps_SU2
  obtain ⟨h50a, h50, -, h5a, -, -, -, -, h61⟩ := eb5_SU2
  have hρ1 : 1 ≤ lieSU2.ρ := show (1 : ℝ) ≤ 2 by norm_num
  have hρ2 : lieSU2.ρ ≤ 2 := le_refl (2 : ℝ)
  obtain ⟨C3, C30, h3⟩ := three_d_curlU_SU2
  obtain ⟨C, hC⟩ := chart_SU2
  exact ⟨s7a hK SU2_plaq.cont h50a h50 h5a h61,
    s7b' grp_SU2 hK SU2_plaq.cont hH hG su2_norm_Log_le h50 h5a h61,
    fun L _ s hτ p k hk => T1_eq_abs hK s hτ p k hk,
    s7d hC C30 h3 grp_SU2 hρ1 f_quart_SU2 (Log_le_chord hρ2)⟩

end UVLean.Eb
