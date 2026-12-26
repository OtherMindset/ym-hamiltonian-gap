/- Theorem UV, module 4: the 3-torus, configurations, plaquette holonomy,
   chart, good fields, decimation, cells, standard paths.

   STATUS: no `sorry`. Every theorem in this file is proved; see `AxiomsCheck.lean` for the axioms. -/
import Mathlib.MeasureTheory.Measure.Haar.Unique
import LongTable.Statement

open MeasureTheory MeasureTheory.Measure TopologicalSpace Set Filter Topology

namespace UVLean
namespace Lat3
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Tori, sites, links, plaquettes -/

/-- The side lengths `n = (n₁, n₂, n₃)`; direction `2` (the third) is time. -/
abbrev Tor := Fin 3 → ℕ

/-- Sites `ZMod n₁ × ZMod n₂ × ZMod n₃`, as a dependent function type. -/
abbrev Site (n : Tor) := ∀ i : Fin 3, ZMod (n i)

/-- A link is a site and a direction `μ ∈ Fin 3`. -/
abbrev Link (n : Tor) := Site n × Fin 3

/-- A configuration is a function on the links. -/
abbrev Conf (n : Tor) (G : Type) := Link n → G

/-- The unit step in direction `μ`. -/
def ee (n : Tor) (μ : Fin 3) : Site n := Pi.single μ 1

/-- `z + e_μ`. -/
def shift {n : Tor} (μ : Fin 3) (z : Site n) : Site n := z + ee n μ

/-- A displacement `d ∈ ℤ³` read in the torus. -/
def dsp (n : Tor) (d : Fin 3 → ℤ) : Site n := fun i => (d i : ZMod (n i))

/-- The three plane types `12, 13, 23` (indices `0, 1, 2`), each with its orientation `μ < ν`. -/
def planeDirs : Fin 3 → Fin 3 × Fin 3
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (1, 2)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The product Haar probability `η_n` on configurations. -/
noncomputable def eta (n : Tor) [∀ i, NeZero (n i)] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G] :
    Measure (Conf n G) :=
  Measure.pi fun _ : Link n => haarP G

/-- Gauge action `U^h(z, μ) = h_z U(z, μ) h_{z+μ}⁻¹`. -/
def gact {n : Tor} (h : Site n → G) (U : Conf n G) : Conf n G :=
  fun l => h l.1 * U l * (h (shift l.2 l.1))⁻¹

/-- Holonomy of the plaquette `(z, I)`: `U(z,μ) U(z+μ,ν) U(z+ν,μ)⁻¹ U(z,ν)⁻¹`. -/
def hol {n : Tor} (U : Conf n G) (z : Site n) (I : Fin 3) : G :=
  let μ := (planeDirs I).1
  let ν := (planeDirs I).2
  U (z, μ) * U (shift μ z, ν) * (U (shift ν z, μ))⁻¹ * (U (z, ν))⁻¹

/-! ## Lie data and the chart -/

/-- What the chart needs from the group: its Lie algebra `𝔤` with an inner product and the adjoint
action, a function `dist1 g` standing for `‖g - 1‖` (for `U(1) ⊂ ℂ` and `SU(2) ⊂ ℍ`), and a
logarithm that is only constrained on `dist1 g < 1/4`, normalised by `ρ` and an exponential map
(these rule out degenerate models such as `𝔤 = 0`). All later theorems are stated for the
two instances `lieU1`, `lieSU2` (files `LieU1`, `LieSU2`); the general `Lg` is for lemmas only. -/
structure LieData (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] where
  𝔤 : Type
  [nag : NormedAddCommGroup 𝔤]
  [ip : InnerProductSpace ℝ 𝔤]
  [fd : FiniteDimensional ℝ 𝔤]
  [ms : MeasurableSpace 𝔤]
  [bs : BorelSpace 𝔤]
  Ad : G →* (𝔤 ≃ₗᵢ[ℝ] 𝔤)
  dist1 : G → ℝ
  dist1_cont : Continuous dist1
  dist1_nonneg : ∀ g, 0 ≤ dist1 g
  dist1_one : dist1 1 = 0
  dist1_conj : ∀ g h, dist1 (h * g * h⁻¹) = dist1 g
  dist1_inv : ∀ g, dist1 g⁻¹ = dist1 g
  Log : G → 𝔤
  Log_meas : Measurable Log
  Log_one : Log 1 = 0
  Log_conj : ∀ g h, dist1 g < 1 / 4 → Log (h * g * h⁻¹) = Ad h (Log g)
  Log_inv : ∀ g, dist1 g < 1 / 4 → Log g⁻¹ = - Log g
  /-- the normalisation of the Lie algebra: `ρ = 1` for `U(1)`, `ρ = 2` for `SU(2)` in the basis
  `-iσ_a/2` -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  /-- `‖g - 1‖ = 2 sin(‖Log g‖ / 2ρ)` near `1`, and `‖Log g‖ ≤ ρπ` -/
  norm_Log : ∀ g, dist1 g < 1 / 4 → dist1 g = 2 * Real.sin (‖Log g‖ / (2 * ρ))
  Log_le : ∀ g, dist1 g < 1 / 4 → ‖Log g‖ ≤ ρ * Real.pi
  /-- the exponential map -/
  expo : 𝔤 → G
  expo_cont : Continuous expo
  expo_zero : expo 0 = 1
  expo_Log : ∀ g, dist1 g < 1 / 4 → expo (Log g) = g
  expo_Ad : ∀ h y, expo (Ad h y) = h * expo y * h⁻¹

attribute [instance] LieData.nag LieData.ip LieData.fd LieData.ms LieData.bs

variable (Lg : LieData G)

/-- The chart on a group element: `Log h` if `‖h - 1‖ < 1/4`, else `0`. -/
noncomputable def Fhol (h : G) : Lg.𝔤 := by
  classical
  exact if Lg.dist1 h < 1 / 4 then Lg.Log h else 0

/-- The chart `F U P = Log(hol)` if `‖hol - 1‖ < 1/4`, else `0`. -/
noncomputable def Fch {n : Tor} (U : Conf n G) (z : Site n) (I : Fin 3) : Lg.𝔤 :=
  Fhol Lg (hol U z I)

/-- Good fields `D n q g = {U | ∀ P, ‖hol_P - 1‖ < 1/4 ∧ |F U P| ≤ q g}`. -/
def Dgood (n : Tor) (q g : ℝ) : Set (Conf n G) :=
  {U | ∀ z I, Lg.dist1 (hol U z I) < 1 / 4 ∧ ‖Fch Lg U z I‖ ≤ q * g}

/-! ## Decimation -/

/-- The embedding `z ↦ N·z` of the sites of `n` into the sites of `n'` (with `n' = N n`). -/
def embSite (N : ℕ) {n : Tor} (n' : Tor) (z : Site n) : Site n' :=
  fun i => ((N * (z i).val : ℕ) : ZMod (n' i))

/-- `dec N h : Conf n' → Conf n` for `n' = N·n`: the ordered product of
`U(Nz + iμ, μ)`, `i = 0, …, N-1`. The hypothesis `h` is not used in the definition; it is there so
that statements about `dec` carry the relation between the two tori without casts. -/
def dec {n n' : Tor} (N : ℕ) (h : ∀ i, n' i = N * n i) (U : Conf n' G) : Conf n G :=
  fun l => ((List.range N).map fun i : ℕ =>
    U (embSite N n' l.1 + i • ee n' l.2, l.2)).prod

theorem prod_tele (a b : ℕ → G) (N : ℕ) :
    ((List.range N).map fun j => a j * b j * (a (j + 1))⁻¹).prod =
      a 0 * ((List.range N).map b).prod * (a N)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    group

section decimation
variable {n n' n'' : Tor} [∀ i, NeZero (n i)] [∀ i, NeZero (n' i)] [∀ i, NeZero (n'' i)]
  [T2Space G] [SecondCountableTopology G]

theorem dec_continuous (N : ℕ) (h : ∀ i, n' i = N * n i) :
    Continuous (dec (G := G) N h) := by
  refine continuous_pi fun l => ?_
  unfold dec
  exact continuous_list_prod _ fun i _ => continuous_apply _

theorem embSite_shift (N : ℕ) (h : ∀ i, n' i = N * n i) (μ : Fin 3) (z : Site n) :
    embSite N n' (shift μ z) = embSite N n' z + N • ee n' μ := by
  funext i
  have hi := h i
  simp only [embSite, shift, ee, Pi.add_apply]
  by_cases hμ : i = μ
  · subst hμ
    simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', hi, ZMod.val_add, ZMod.val_one_eq_one_mod,
      ]
    have e : N * (z i).val + N = N * ((z i).val + 1) := by ring
    rw [e, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod, Nat.add_mod_mod]
  · simp [hμ]

theorem dec_gauge_aux (N : ℕ) (h : ∀ i, n' i = N * n i) (hh : Site n' → G) (U : Conf n' G)
    (l : Link n) :
    dec N h (gact hh U) l =
      hh (embSite N n' l.1) * dec N h U l * (hh (embSite N n' (shift l.2 l.1)))⁻¹ := by
  unfold dec
  have e : ∀ i : ℕ, gact hh U (embSite N n' l.1 + i • ee n' l.2, l.2) =
      hh (embSite N n' l.1 + i • ee n' l.2) * U (embSite N n' l.1 + i • ee n' l.2, l.2) *
        (hh (embSite N n' l.1 + (i + 1) • ee n' l.2))⁻¹ := by
    intro i
    unfold gact
    simp only [shift]
    rw [add_assoc, ← succ_nsmul]
  simp only [e]
  rw [prod_tele (fun i : ℕ => hh (embSite N n' l.1 + i • ee n' l.2))
    (fun i : ℕ => U (embSite N n' l.1 + i • ee n' l.2, l.2))]
  simp only [zero_smul, add_zero]
  rw [embSite_shift N h]

/-- `dec(U^h) = dec(U)^{h ∘ (N·)}`. -/
theorem dec_gauge (N : ℕ) (h : ∀ i, n' i = N * n i) (hh : Site n' → G) (U : Conf n' G) :
    dec N h (gact hh U) = gact (fun z => hh (embSite N n' z)) (dec N h U) := by
  funext l
  exact dec_gauge_aux N h hh U l

theorem site_coord {n n' : Tor} (K : ℕ) (j : ℕ) (μ : Fin 3) (z : Site n) (i : Fin 3) :
    (embSite K n' z + j • ee n' μ) i =
      (((K * (z i).val + (if i = μ then j else 0) : ℕ)) : ZMod (n' i)) := by
  simp only [embSite, Pi.add_apply, ee, nsmul_eq_mul]
  by_cases hμ : i = μ
  · subst hμ; simp
  · simp [hμ]

theorem emb_eq (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (w w' : Site n) (μ : Fin 3)
    (i : ℕ) (hi : i < N) (he : embSite N n' w + i • ee n' μ = embSite N n' w') :
    i = 0 ∧ w = w' := by
  have coord : ∀ c : Fin 3, (if c = μ then i else 0) = 0 ∧ (w c).val = (w' c).val := by
    intro c
    have hc := congrFun he c
    rw [site_coord (n' := n') N i μ w c] at hc
    simp only [embSite] at hc
    rw [ZMod.natCast_eq_natCast_iff', h c] at hc
    have hw := ZMod.val_lt (w c)
    have hw' := ZMod.val_lt (w' c)
    have hδ : (if c = μ then i else 0) < N := by split_ifs <;> omega
    have hl : N * (w c).val + (if c = μ then i else 0) < N * n c := by
      have : N * ((w c).val + 1) ≤ N * n c := Nat.mul_le_mul_left _ hw
      nlinarith
    have hr : N * (w' c).val < N * n c := Nat.mul_lt_mul_of_pos_left hw' hN
    rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] at hc
    have hm := congrArg (· % N) hc
    simp only [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mul_mod_right] at hm
    have h0 : (if c = μ then i else 0) = 0 := by
      rw [Nat.mod_eq_of_lt hδ] at hm; exact hm
    refine ⟨h0, ?_⟩
    rw [h0, add_zero] at hc
    exact Nat.eq_of_mul_eq_mul_left hN hc
  refine ⟨by simpa using (coord μ).1, ?_⟩
  funext c
  exact ZMod.val_injective _ (coord c).2

open Classical in
/-- The configuration of the fine torus that carries `g` on the base links of the blocks. -/
noncomputable def ghat (N : ℕ) (n' : Tor) {n : Tor} (g : Conf n G) : Conf n' G :=
  fun l => if hx : ∃ w : Site n, embSite N n' w = l.1 then g (Classical.choose hx, l.2) else 1

theorem ghat_dec (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) (g : Conf n G) (U : Conf n' G) :
    dec N h (ghat N n' g * U) = g * dec N h U := by
  funext l
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  unfold dec
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.prod_cons, List.map_map, Pi.mul_apply]
  have h0 : ghat (N' + 1) n' g (embSite (N' + 1) n' l.1 + (0 : ℕ) • ee n' l.2, l.2) = g l := by
    unfold ghat
    have hx : ∃ w : Site n, embSite (N' + 1) n' w = embSite (N' + 1) n' l.1 + (0 : ℕ) • ee n' l.2 :=
      ⟨l.1, by simp⟩
    simp only [hx, ↓reduceDIte]
    have := emb_eq (N' + 1) hN h (Classical.choose hx) l.1 l.2 0 hN (by
      have := Classical.choose_spec hx; simpa using this)
    rw [this.2]
  have h1 : ∀ i : ℕ, i < N' → ghat (N' + 1) n' g
      (embSite (N' + 1) n' l.1 + (i + 1) • ee n' l.2, l.2) = 1 := by
    intro i hi
    unfold ghat
    have hn : ¬ ∃ w : Site n, embSite (N' + 1) n' w =
        embSite (N' + 1) n' l.1 + (i + 1) • ee n' l.2 := by
      rintro ⟨w, hw⟩
      have := emb_eq (N' + 1) hN h l.1 w l.2 (i + 1) (by omega) hw.symm
      omega
    simp only [hn, ↓reduceDIte]
  rw [h0, mul_assoc]
  congr 3
  refine List.map_congr_left fun i hi => ?_
  have := h1 i (List.mem_range.1 hi)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, this, one_mul]

/-- **`map (dec N) η = η`.** (`N ≥ 1`.) -/
theorem map_dec (N : ℕ) (hN : 0 < N) (h : ∀ i, n' i = N * n i) :
    Measure.map (dec (G := G) N h) (eta n' G) = eta n G := by
  have : IsProbabilityMeasure (eta n' G) := by unfold eta; infer_instance
  have : IsProbabilityMeasure (eta n G) := by unfold eta; infer_instance
  have : (eta n G).IsHaarMeasure := by unfold eta; infer_instance
  have hm : Measurable (dec (G := G) N h) := (dec_continuous N h).measurable
  have : IsProbabilityMeasure (Measure.map (dec (G := G) N h) (eta n' G)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  have : IsMulLeftInvariant (Measure.map (dec (G := G) N h) (eta n' G)) := by
    refine ⟨fun g => ?_⟩
    have hg : Measurable (fun x : Conf n G => g * x) := measurable_const_mul g
    have hg' : Measurable (fun U : Conf n' G => ghat N n' g * U) := measurable_const_mul _
    have hI : IsMulLeftInvariant (eta n' G) := by unfold eta; infer_instance
    have e : ((fun x : Conf n G => g * x) ∘ dec (G := G) N h) =
        dec (G := G) N h ∘ (fun U : Conf n' G => ghat N n' g * U) :=
      funext fun U => (ghat_dec N hN h g U).symm
    rw [Measure.map_map hg hm, e, ← Measure.map_map hm hg', map_mul_left_eq_self]
  have hs := isMulInvariant_eq_smul_of_compactSpace
    (Measure.map (dec (G := G) N h) (eta n' G)) (eta n G)
  have h2 : haarScalarFactor (Measure.map (dec (G := G) N h) (eta n' G)) (eta n G) = 1 := by
    have := congrArg (fun m : Measure (Conf n G) => m Set.univ) hs
    simp only [Measure.smul_apply, measure_univ] at this
    simpa using this.symm
  rw [hs, h2, one_smul]

theorem prod_range_mul (f : ℕ → G) (N M : ℕ) :
    ((List.range (N * M)).map f).prod =
      ((List.range M).map fun j => ((List.range N).map fun i => f (N * j + i)).prod).prod := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, List.range_add, List.map_append, List.prod_append, ih, List.range_succ,
      List.map_append, List.prod_append]
    simp only [List.map_map, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Function.comp_def]

theorem embSite_comp {N M : ℕ} (h₁ : ∀ i, n'' i = N * n' i) (h₂ : ∀ i, n' i = M * n i)
    (h₃ : ∀ i, n'' i = (N * M) * n i) (μ : Fin 3) (j : ℕ) (z : Site n) :
    embSite N n'' (embSite M n' z + j • ee n' μ) =
      embSite (N * M) n'' z + (N * j) • ee n'' μ := by
  funext i
  have e1 := h₁ i
  rw [site_coord (n' := n'') (N * M) (N * j) μ z i]
  have key : ((embSite M n' z + j • ee n' μ) i).val =
      (M * (z i).val + (if i = μ then j else 0)) % n' i := by
    rw [site_coord (n' := n') M j μ z i, ZMod.val_natCast]
  simp only [embSite]
  show (((N * ((embSite M n' z + j • ee n' μ) i).val : ℕ)) : ZMod (n'' i)) = _
  rw [key, ZMod.natCast_eq_natCast_iff', e1, ← Nat.mul_mod_mul_left, Nat.mod_mod]
  congr 1
  split_ifs <;> ring

/-- **`dec M ∘ dec N = dec (N M)`**, for `n'' = N n'` and `n' = M n`, with no casts between tori. -/
theorem dec_comp {N M : ℕ} (h₁ : ∀ i, n'' i = N * n' i) (h₂ : ∀ i, n' i = M * n i)
    (h₃ : ∀ i, n'' i = (N * M) * n i) (U : Conf n'' G) :
    dec M h₂ (dec N h₁ U) = dec (N * M) h₃ U := by
  funext l
  unfold dec
  rw [prod_range_mul]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [embSite_comp h₁ h₂ h₃, add_assoc, ← add_nsmul]

end decimation

/-! ## Cells -/

/-- Sites of the coarse torus for a tiling of side `s` (`s ∣ nᵢ`). -/
abbrev CSite (s : ℕ) (n : Tor) := ∀ i : Fin 3, ZMod (n i / s)

/-- `z` lies in the closed cell `c`: all coordinates in `[s cᵢ, s cᵢ + s]`. -/
def inClosedCell {n : Tor} (s : ℕ) (c : CSite s n) (z : Site n) : Prop :=
  ∀ i, ∃ k : ℕ, k ≤ s ∧ z i = ((s * (c i).val + k : ℕ) : ZMod (n i))

/-- The link `(z, μ)` lies in the closed cell `c`. -/
def linkInClosedCell {n : Tor} (s : ℕ) (c : CSite s n) (l : Link n) : Prop :=
  ∃ k : Fin 3 → ℕ, (∀ i, k i + (if i = l.2 then 1 else 0) ≤ s) ∧
    ∀ i, l.1 i = ((s * (c i).val + k i : ℕ) : ZMod (n i))

/-- The plaquette `(z, I)` lies in the closed cell `c`. -/
def plaqInClosedCell {n : Tor} (s : ℕ) (c : CSite s n) (z : Site n) (I : Fin 3) : Prop :=
  ∃ k : Fin 3 → ℕ,
    (∀ i, k i + (if i = (planeDirs I).1 ∨ i = (planeDirs I).2 then 1 else 0) ≤ s) ∧
    ∀ i, z i = ((s * (c i).val + k i : ℕ) : ZMod (n i))

/-- Sup norm of a relative position in `ℤ³`. -/
def supNorm (d : Fin 3 → ℤ) : ℕ := Finset.univ.sup fun i => (d i).natAbs

/-- `d` is lexicographically positive: the first nonzero coordinate is positive. -/
def lexPos (d : Fin 3 → ℤ) : Prop := ∃ i, (∀ j < i, d j = 0) ∧ 0 < d i

/-- Lexicographic order on `ℤ³`. -/
def lexLT (d e : Fin 3 → ℤ) : Prop := lexPos (e - d)

/-- The order on relative positions of cells: sup norm first, then lexicographic. -/
def relLT (d e : Fin 3 → ℤ) : Prop := supNorm d < supNorm e ∨ (supNorm d = supNorm e ∧ lexLT d e)

/-- Auxiliary: `shift μ` of a cell-coordinate site. -/
theorem shift_cast {n : Tor} (s : ℕ) (c : CSite s n) (k : Fin 3 → ℕ) (μ : Fin 3) :
    shift μ (fun i => ((s * (c i).val + k i : ℕ) : ZMod (n i))) =
      fun i => ((s * (c i).val + (k i + if i = μ then 1 else 0) : ℕ) : ZMod (n i)) := by
  funext i
  simp only [shift, ee, Pi.add_apply]
  by_cases h : i = μ
  · subst h; simp; ring
  · simp [h]

theorem planeDirs_ne (I : Fin 3) : (planeDirs I).1 ≠ (planeDirs I).2 := by
  fin_cases I <;> decide

theorem bound_shift (s : ℕ) (k : Fin 3 → ℕ) (μ ν : Fin 3) (hne : μ ≠ ν)
    (hk : ∀ i, k i + (if i = μ ∨ i = ν then 1 else 0) ≤ s) :
    (∀ i, k i + (if i = ν then 1 else 0) ≤ s) ∧
    (∀ i, k i + (if i = μ then 1 else 0) ≤ s) ∧
    (∀ i, (k i + if i = μ then 1 else 0) + (if i = ν then 1 else 0) ≤ s) ∧
    (∀ i, (k i + if i = ν then 1 else 0) + (if i = μ then 1 else 0) ≤ s) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> have := hk i <;>
    by_cases h1 : i = μ <;> by_cases h2 : i = ν <;> simp_all <;> omega

/-- A region is a finite set of cells; its closed cells form a subcomplex: a link or plaquette lying
in a closed cell of the region has all its sites (resp. links) in the union of the closed cells. -/
theorem region_subcomplex {n : Tor} (s : ℕ) (Y : Finset (CSite s n)) :
    (∀ l, (∃ c ∈ Y, linkInClosedCell s c l) → ∀ w, (w = l.1 ∨ w = shift l.2 l.1) →
        ∃ c ∈ Y, inClosedCell s c w) ∧
    (∀ z I, (∃ c ∈ Y, plaqInClosedCell s c z I) →
      ∀ l : Link n, (l = (z, (planeDirs I).1) ∨ l = (shift (planeDirs I).1 z, (planeDirs I).2) ∨
        l = (shift (planeDirs I).2 z, (planeDirs I).1) ∨ l = (z, (planeDirs I).2)) →
        ∃ c ∈ Y, linkInClosedCell s c l) := by
  constructor
  · rintro ⟨z, μ⟩ ⟨c, hc, k, hk, hz⟩ w hw
    refine ⟨c, hc, ?_⟩
    rcases hw with rfl | rfl
    · exact fun i => ⟨k i, by have := hk i; omega, hz i⟩
    · have hz' : z = fun i => ((s * (c i).val + k i : ℕ) : ZMod (n i)) := funext hz
      intro i
      refine ⟨k i + if i = μ then 1 else 0, by have := hk i; simpa using this, ?_⟩
      show (shift μ z) i = _
      rw [hz', shift_cast]
  · rintro z I ⟨c, hc, k, hk, hz⟩ l hl
    refine ⟨c, hc, ?_⟩
    have hz' : z = fun i => ((s * (c i).val + k i : ℕ) : ZMod (n i)) := funext hz
    obtain ⟨b1, b2, b3, b4⟩ := bound_shift s k _ _ (planeDirs_ne I) hk
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨k, b2, hz⟩
    · refine ⟨fun i => k i + if i = (planeDirs I).1 then 1 else 0, b3, fun i => ?_⟩
      show (shift _ z) i = _
      rw [hz', shift_cast]
    · refine ⟨fun i => k i + if i = (planeDirs I).2 then 1 else 0, b4, fun i => ?_⟩
      show (shift _ z) i = _
      rw [hz', shift_cast]
    · exact ⟨k, b1, hz⟩

/-! ## Standard paths -/

section paths
variable {n : Tor}

/-- `k` steps from `w` in direction `μ`: forward along links if `k ≥ 0`, backward (inverted links)
if `k < 0`. -/
def seg (U : Conf n G) (w : Site n) (μ : Fin 3) (k : ℤ) : G :=
  if 0 ≤ k then ((List.range k.toNat).map fun j : ℕ => U (w + j • ee n μ, μ)).prod
  else ((List.range (-k).toNat).map fun j : ℕ => (U (w - (j + 1) • ee n μ, μ))⁻¹).prod

/-- The raw path: `|d₁|` steps in direction 1, then `|d₂|` in direction 2, then `|d₃|` in 3. -/
def rawPath (U : Conf n G) (z : Site n) (d : Fin 3 → ℤ) : G :=
  seg U z 0 (d 0) * seg U (z + (d 0) • ee n 0) 1 (d 1) *
    seg U (z + (d 0) • ee n 0 + (d 1) • ee n 1) 2 (d 2)

/-- The standard path `T_st(U, z, d)` from `z` to `z + d`: the raw path if `d` is lexicographically
positive, otherwise the inverse of the raw path of `-d` from `z + d` (for `d = 0`: `1`). -/
noncomputable def Tst (U : Conf n G) (z : Site n) (d : Fin 3 → ℤ) : G := by
  classical
  exact if lexPos d then rawPath U z d else (rawPath U (z + dsp n d) (-d))⁻¹

theorem seg_zero (U : Conf n G) (w : Site n) (μ : Fin 3) : seg U w μ 0 = 1 := by
  simp [seg]

theorem rawPath_zero (U : Conf n G) (z : Site n) : rawPath U z 0 = 1 := by
  simp [rawPath, seg_zero]

theorem dsp_zero : dsp n 0 = 0 := by
  funext i; simp [dsp]

theorem Tst_zero (U : Conf n G) (z : Site n) : Tst U z 0 = 1 := by
  have h : ¬ lexPos (0 : Fin 3 → ℤ) := by
    rintro ⟨i, _, hi⟩; simp at hi
  unfold Tst
  simp only [h, ↓reduceIte, dsp_zero, add_zero, neg_zero, rawPath_zero, inv_one]

theorem dsp_eq [∀ i, NeZero (n i)] (d : Fin 3 → ℤ) :
    dsp n d = (d 0) • ee n 0 + (d 1) • ee n 1 + (d 2) • ee n 2 := by
  funext i
  fin_cases i <;> simp [dsp, ee]

theorem dsp_neg (d : Fin 3 → ℤ) : dsp n (-d) = - dsp n d := by
  funext i; simp [dsp]

theorem seg_gauge (hh : Site n → G) (U : Conf n G) (w : Site n) (μ : Fin 3) (k : ℤ) :
    seg (gact hh U) w μ k = hh w * seg U w μ k * (hh (w + k • ee n μ))⁻¹ := by
  unfold seg
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    have e : ∀ j : ℕ, gact hh U (w + j • ee n μ, μ) =
        hh (w + j • ee n μ) * U (w + j • ee n μ, μ) * (hh (w + (j + 1) • ee n μ))⁻¹ := by
      intro j
      unfold gact
      simp only [shift]
      rw [add_assoc, ← succ_nsmul]
    simp only [e]
    rw [prod_tele (fun j : ℕ => hh (w + j • ee n μ)) (fun j : ℕ => U (w + j • ee n μ, μ))]
    simp only [zero_smul, add_zero]
    have hN : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk
    have : (k.toNat) • ee n μ = k • ee n μ := by
      calc (k.toNat) • ee n μ = ((k.toNat : ℤ)) • ee n μ := (natCast_zsmul _ _).symm
        _ = k • ee n μ := by rw [hN]
    rw [this]
  · simp only [hk, ↓reduceIte]
    have e : ∀ j : ℕ, (gact hh U (w - (j + 1) • ee n μ, μ))⁻¹ =
        hh (w - j • ee n μ) * (U (w - (j + 1) • ee n μ, μ))⁻¹ *
          (hh (w - (j + 1) • ee n μ))⁻¹ := by
      intro j
      unfold gact
      simp only [shift]
      have h1 : w - (j + 1) • ee n μ + ee n μ = w - j • ee n μ := by
        rw [succ_nsmul]; abel
      rw [h1]
      group
    simp only [e]
    rw [prod_tele (fun j : ℕ => hh (w - j • ee n μ)) (fun j : ℕ => (U (w - (j + 1) • ee n μ, μ))⁻¹)]
    simp only [zero_smul, sub_zero]
    have hN : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have : w - ((-k).toNat) • ee n μ = w + k • ee n μ := by
      have : ((-k).toNat) • ee n μ = (-k) • ee n μ := by
        calc ((-k).toNat) • ee n μ = ((((-k).toNat : ℕ) : ℤ)) • ee n μ := (natCast_zsmul _ _).symm
          _ = (-k) • ee n μ := by rw [hN]
      rw [this, neg_smul, sub_neg_eq_add]
    rw [this]

theorem rawPath_gauge [∀ i, NeZero (n i)] (hh : Site n → G) (U : Conf n G) (z : Site n)
    (d : Fin 3 → ℤ) :
    rawPath (gact hh U) z d = hh z * rawPath U z d * (hh (z + dsp n d))⁻¹ := by
  unfold rawPath
  rw [seg_gauge, seg_gauge, seg_gauge, dsp_eq]
  have e : z + d 0 • ee n 0 + d 1 • ee n 1 + d 2 • ee n 2 =
      z + (d 0 • ee n 0 + d 1 • ee n 1 + d 2 • ee n 2) := by abel
  rw [e]
  group

theorem lexPos_not_neg {d : Fin 3 → ℤ} (h : lexPos d) : ¬ lexPos (-d) := by
  rintro ⟨j, hj, hjp⟩
  obtain ⟨i, hi, hip⟩ := h
  rcases lt_trichotomy i j with h1 | h1 | h1
  · have := hj i h1; simp at this; omega
  · subst h1; simp at hjp; omega
  · have := hi j h1; simp [this] at hjp

theorem lexPos_or_neg {d : Fin 3 → ℤ} (h : d ≠ 0) : lexPos d ∨ lexPos (-d) := by
  classical
  have hne : (Finset.univ.filter fun i : Fin 3 => d i ≠ 0).Nonempty := by
    by_contra hc
    apply h
    funext i
    by_contra hi
    exact hc ⟨i, by simpa using hi⟩
  set i := (Finset.univ.filter fun i : Fin 3 => d i ≠ 0).min' hne with hi
  have hmem : d i ≠ 0 := by
    have := Finset.min'_mem _ hne
    simpa [hi] using this
  have hbelow : ∀ j < i, d j = 0 := by
    intro j hj
    by_contra hjn
    have : i ≤ j := Finset.min'_le _ _ (by simpa using hjn)
    exact absurd hj (not_lt.2 this)
  rcases lt_or_gt_of_ne hmem with hneg | hpos
  · right; exact ⟨i, fun j hj => by simp [hbelow j hj], by simp; omega⟩
  · left; exact ⟨i, hbelow, hpos⟩

theorem Tst_inv [∀ i, NeZero (n i)] (U : Conf n G) (z : Site n) (d : Fin 3 → ℤ) :
    Tst U (z + dsp n d) (-d) = (Tst U z d)⁻¹ := by
  classical
  by_cases hd : d = 0
  · subst hd
    simp [Tst_zero]
  · rcases lexPos_or_neg hd with h | h
    · have h' := lexPos_not_neg h
      unfold Tst
      simp only [h, h', ↓reduceIte, dsp_neg, neg_neg]
      rw [show z + dsp n d + - dsp n d = z by abel]
    · have h' : ¬ lexPos d := fun hp => lexPos_not_neg hp h
      unfold Tst
      simp only [h, h', ↓reduceIte, inv_inv]

/-- `T_st(U^h, z, d) = h_z T_st(U, z, d) h_{z+d}⁻¹`. -/
theorem Tst_gauge [∀ i, NeZero (n i)] (hh : Site n → G) (U : Conf n G) (z : Site n)
    (d : Fin 3 → ℤ) :
    Tst (gact hh U) z d = hh z * Tst U z d * (hh (z + dsp n d))⁻¹ := by
  classical
  unfold Tst
  by_cases h : lexPos d
  · simp only [h, ↓reduceIte]
    exact rawPath_gauge hh U z d
  · simp only [h, ↓reduceIte]
    rw [rawPath_gauge, dsp_neg, show z + dsp n d + - dsp n d = z by abel]
    group

end paths

/-! ## Tests that the definitions are not empty -/

theorem hol_one {n : Tor} (z : Site n) (I : Fin 3) : hol (1 : Conf n G) z I = 1 := by
  simp [hol]

theorem Fhol_one : Fhol Lg (1 : G) = 0 := by
  have h : Lg.dist1 (1 : G) < 1 / 4 := by rw [Lg.dist1_one]; norm_num
  simp [Fhol, Lg.Log_one, Lg.dist1_one]

/-- `U = 1` lies in every `D n q g` with `q g ≥ 0`. -/
theorem one_mem_Dgood (n : Tor) {q g : ℝ} (h : 0 ≤ q * g) : (1 : Conf n G) ∈ Dgood Lg n q g := by
  intro z I
  refine ⟨by rw [hol_one, Lg.dist1_one]; norm_num, ?_⟩
  simp only [Fch, hol_one, Fhol_one, norm_zero]
  exact h

/-! ## Translations -/

/-- Translate a configuration: `(τ_a U)(z, μ) = U(z + a, μ)`. -/
def transl {n : Tor} (a : Site n) (U : Conf n G) : Conf n G := fun l => U (l.1 + a, l.2)

theorem shift_add {n : Tor} (μ : Fin 3) (z a : Site n) : shift μ (z + a) = shift μ z + a := by
  unfold shift; abel

theorem hol_transl {n : Tor} (a : Site n) (U : Conf n G) (z : Site n) (I : Fin 3) :
    hol (transl a U) z I = hol U (z + a) I := by
  unfold hol transl
  simp only [shift_add]

section
variable {n : Tor}

theorem seg_transl (a : Site n) (U : Conf n G) (w : Site n) (μ : Fin 3) (k : ℤ) :
    seg (transl a U) w μ k = seg U (w + a) μ k := by
  unfold seg transl
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [show w + j • ee n μ + a = w + a + j • ee n μ by abel]
  · simp only [hk, ↓reduceIte]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [show w - (j + 1) • ee n μ + a = w + a - (j + 1) • ee n μ by abel]

theorem rawPath_transl (a : Site n) (U : Conf n G) (z : Site n) (d : Fin 3 → ℤ) :
    rawPath (transl a U) z d = rawPath U (z + a) d := by
  unfold rawPath
  rw [seg_transl, seg_transl, seg_transl]
  have e1 : z + a + d 0 • ee n 0 = z + d 0 • ee n 0 + a := by abel
  have e2 : z + a + d 0 • ee n 0 + d 1 • ee n 1 = z + d 0 • ee n 0 + d 1 • ee n 1 + a := by abel
  rw [e1]
  have e3 : z + d 0 • ee n 0 + a + d 1 • ee n 1 = z + d 0 • ee n 0 + d 1 • ee n 1 + a := by abel
  rw [e3]

theorem Tst_transl (a : Site n) (U : Conf n G) (z : Site n) (d : Fin 3 → ℤ) :
    Tst (transl a U) z d = Tst U (z + a) d := by
  classical
  unfold Tst
  by_cases h : lexPos d
  · simp only [h, ↓reduceIte]; exact rawPath_transl a U z d
  · simp only [h, ↓reduceIte]
    rw [rawPath_transl, show z + dsp n d + a = z + a + dsp n d by abel]
end

/-! ## Gauge covariance of the chart -/

theorem shift_comm {n : Tor} (μ ν : Fin 3) (z : Site n) : shift μ (shift ν z) = shift ν (shift μ z) := by
  unfold shift; abel

theorem hol_gauge {n : Tor} (hh : Site n → G) (U : Conf n G) (z : Site n) (I : Fin 3) :
    hol (gact hh U) z I = hh z * hol U z I * (hh z)⁻¹ := by
  unfold hol gact
  simp only
  rw [shift_comm (planeDirs I).2 (planeDirs I).1 z]
  group

/-- `F(U^h)(z,I) = Ad(h_z) F(U)(z,I)`. -/
theorem Fch_gauge {n : Tor} (hh : Site n → G) (U : Conf n G) (z : Site n) (I : Fin 3) :
    Fch Lg (gact hh U) z I = Lg.Ad (hh z) (Fch Lg U z I) := by
  unfold Fch Fhol
  rw [hol_gauge, Lg.dist1_conj]
  by_cases h : Lg.dist1 (hol U z I) < 1 / 4
  · simp only [h, ↓reduceIte]
    exact Lg.Log_conj _ _ h
  · simp only [h, ↓reduceIte, map_zero]

/-- `U^h ∈ D ⟺ U ∈ D`. -/
theorem Dgood_gauge (n : Tor) (q g : ℝ) (hh : Site n → G) (U : Conf n G) :
    gact hh U ∈ Dgood Lg n q g ↔ U ∈ Dgood Lg n q g := by
  unfold Dgood
  simp only [Set.mem_ofPred_eq, hol_gauge, Lg.dist1_conj, Fch_gauge, LinearIsometryEquiv.norm_map]

theorem Fch_transl {n : Tor} (a : Site n) (U : Conf n G) (z : Site n) (I : Fin 3) :
    Fch Lg (transl a U) z I = Fch Lg U (z + a) I := by
  unfold Fch; rw [hol_transl]

end Lat3
end UVLean
