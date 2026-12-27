/- Job B (reply 13), remark 2: orientation check. For the time plaquette at `(x, t)` in the plane `(μ, 3)`,
   `hol U (x,t) = A · X⁻¹ · A⁻¹` with `A = U_t(x, μ)` and `X = A⁻¹ · (U_{t+1})^{h_t}(x, μ)`: the argument of the
   kernel in `w₀`. Since `p_τ` is a symmetric class function, `p_τ(X) = p_τ(hol)`. -/
import LongTable.Chain2

open MeasureTheory Set

namespace UVLean
namespace Chain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

/-- The plane index (`12, 13, 23 ↦ 0, 1, 2`) of the plane `(μ, 3)`, `μ ∈ {1, 2}`. -/
def timePlane (μ : Fin 2) : Fin 3 := if μ = 0 then 1 else 2

theorem shift_space (L Nt : ℕ) (x : Sites L) (t : ZMod Nt) (μ : Fin 2) :
    Lat3.shift (n := n3 L Nt) μ.castSucc (mk3 L Nt x.1 x.2 t) =
      mk3 L Nt (UVLean.shift μ x).1 (UVLean.shift μ x).2 t := by
  funext i
  fin_cases μ <;> fin_cases i
  all_goals simp [Lat3.shift, Lat3.ee, mk3, UVLean.shift]
  all_goals first | exact add_zero _ | rfl

theorem shift_time (L Nt : ℕ) (x : Sites L) (t : ZMod Nt) :
    Lat3.shift (n := n3 L Nt) 2 (mk3 L Nt x.1 x.2 t) = mk3 L Nt x.1 x.2 (t + 1) := by
  funext i
  fin_cases i
  all_goals simp [Lat3.shift, Lat3.ee, mk3]
  all_goals first | exact add_zero _ | rfl

theorem hol_time (L Nt : ℕ) (U : Lat3.Conf (n3 L Nt) G) (x : Sites L) (t : ZMod Nt) (μ : Fin 2) :
    Lat3.hol U (mk3 L Nt x.1 x.2 t) (timePlane μ) =
      spat U t (x, μ) *
        ((spat U t (x, μ))⁻¹ * gact (temp U t) (spat U (t + 1)) (x, μ))⁻¹ * (spat U t (x, μ))⁻¹ := by
  have hpl : Lat3.planeDirs (timePlane μ) = (μ.castSucc, 2) := by
    fin_cases μ <;> rfl
  unfold Lat3.hol
  simp only [hpl]
  rw [shift_space, shift_time]
  simp only [spat, temp, gact]
  have e : (x.1, x.2) = x := rfl
  simp only [mul_inv_rev, inv_inv, mul_assoc]
  group


/-- The kernel argument and the time plaquette: `p_τ(X) = p_τ(hol)` (`p_τ` is a symmetric class function). -/
theorem p_time_plaq (D : Gauge G) (hK : KernelFacts D) (τ : ℝ) (L Nt : ℕ) (U : Lat3.Conf (n3 L Nt) G)
    (x : Sites L) (t : ZMod Nt) (μ : Fin 2) :
    D.p τ ((spat U t (x, μ))⁻¹ * gact (temp U t) (spat U (t + 1)) (x, μ)) =
      D.p τ (Lat3.hol U (mk3 L Nt x.1 x.2 t) (timePlane μ)) := by
  rw [hol_time]
  have := hK.conj τ (((spat U t (x, μ))⁻¹ * gact (temp U t) (spat U (t + 1)) (x, μ))⁻¹) (spat U t (x, μ))
  rw [this, hK.symm]

end
end Chain
end UVLean

#print axioms UVLean.Chain.hol_time
#print axioms UVLean.Chain.p_time_plaq
