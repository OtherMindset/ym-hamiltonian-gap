import LongTable.Rp22

#print axioms UVLean.Rp.lintegral_triangular
#print axioms UVLean.Rp.link_gauss
#print axioms UVLean.Rp.vol5a_gen
#print axioms UVLean.Rp.vol5a_U1
#print axioms UVLean.Rp.vol5a_SU2
#print axioms UVLean.Rp.tree_fix
#print axioms UVLean.Rp.card_tree_compl
#print axioms UVLean.Rp.vol5b_gen
#print axioms UVLean.Rp.vol5b_U1
#print axioms UVLean.Rp.vol5b_SU2

/-- The hypotheses of 5b can all hold: `f = 1`, `m = 1`, `σ = 1`, sides `2`. -/
example : ∃ C : ℝ, 1 ≤ C ∧ (1 : ℝ) * ((1 : ℝ) ^ 1 / C) ^ (2 * Fintype.card (UVLean.Lat3.Site fun _ => 2) + 1)
    ≤ ∫ _ : UVLean.Lat3.Conf (fun _ => 2) Circle, (1 : ℝ) ∂(UVLean.Lat3.eta (fun _ => 2) Circle) := by
  obtain ⟨C, hC, h⟩ := UVLean.Rp.vol5b_U1
  have : MeasureTheory.IsProbabilityMeasure (UVLean.Lat3.eta (fun _ => 2) Circle) := by
    unfold UVLean.Lat3.eta; infer_instance
  exact ⟨C, hC, h (fun _ => 2) 1 one_pos le_rfl (fun _ => 1) 1 (MeasureTheory.integrable_const _)
    measurable_const (fun _ => zero_le_one) (fun _ _ => rfl) (fun _ _ => le_rfl)⟩
