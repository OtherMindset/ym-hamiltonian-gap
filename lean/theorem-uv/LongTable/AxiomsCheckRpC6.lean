import LongTable.Rp24

#print axioms UVLean.Rp.dec_Th
#print axioms UVLean.Rp.noiseLaw_eq
#print axioms UVLean.Rp.rp_noise
#print axioms UVLean.Rp.rp_noise_U1
#print axioms UVLean.Rp.rp_noise_SU2
#print axioms UVLean.Rp.loss_sum
#print axioms UVLean.Rp.chain_eq_map
#print axioms UVLean.Rp.chain_loss
#print axioms UVLean.Rp.field_comp
#print axioms UVLean.Rp.field_finest

/-- The hypotheses of 6a can all hold: fine torus `4³`, coarse torus `2³`, `N = 2`, `F = 1`. -/
example := UVLean.Rp.rp_noise_U1 4 4 2 (fun _ => 2) (fun i => by fin_cases i <;> rfl) 1 1 one_pos 0
  (fun _ => 1) 1 (fun _ => by norm_num) 0 0 1 rfl (fun _ _ => 1) measurable_const ⟨1, fun _ _ => by simp⟩
  (fun _ _ _ _ _ _ _ => rfl)
