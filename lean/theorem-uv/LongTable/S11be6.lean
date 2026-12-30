/- Reply 29, B3 geometry 6: the inclusions needed by `B3_stage1` for the sets of `S11be5`. No `sorry`. -/
import LongTable.S11be5

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

open Cube

variable {n' : Tor} [∀ i, NeZero (n' i)] {N : ℕ} [∀ i, NeZero (n' i / N)]

theorem G_BsBd (c0 : CS n' N) (r : ℕ) (b : Link (cn n' N)) (hb : b ∈ cbS N c0 (r + 5)) :
    b ∈ boxLinks N c0 (r + 8) := by
  have := (Finset.mem_filter.1 hb).2
  exact mem_boxLinks N c0 (r + 8) b (by omega)

theorem G_Gg (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h2 : ∀ i, 2 ≤ n' i / N) (R : ℕ) (hRN : R + 1 ≤ N)
    (c0 : CS n' N) (r : ℕ) (l : Link n') (hl : l ∈ flS N c0 (r + 5)) (e : Cube7.ZP) (he : e ∈ Cube7.Bx (R + 1)) (ν : Fin 3) :
    cl N (l.1 + dsp n' e, ν) ∈ boxLinks N c0 (r + 8) := by
  have hl' := (Finset.mem_filter.1 hl).2
  have hb := (Cube7.mem_Bx (R + 1) e).1 he
  have h1 := cdc_csS_dsp N hN hd h2 l.1 e (fun i => by
    have := hb i; rw [abs_le]; constructor <;> omega)
  have h3 := Cube.cdc_tri (csS (n := cn n' N) N (l.1 + dsp n' e)) (csS (n := cn n' N) N l.1) c0
  exact mem_boxLinks N c0 (r + 8) _ (by show Cube.cdc (csS (n := cn n' N) N (l.1 + dsp n' e)) c0 + 1 ≤ r + 8; omega)

theorem G_Ga (c0 : CS n' N) (r : ℕ) (l : Link n') (hb : cl N l ∈ cbS N c0 (r + 5)) : l ∈ flS N c0 (r + 5) := by
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hb).2⟩

theorem G_Zs (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h2 : ∀ i, 2 ≤ n' i / N) (R : ℕ) (hRN : R + 1 ≤ N)
    (c0 : CS n' N) (r : ℕ) (l : Link n') (hl : l ∈ flS N c0 r) (δ : Cube7.ZP) (hδ : δ ∈ Cube7.Bx (R + 1)) :
    l.1 + dsp n' δ ∈ fsS N c0 (r + 1) := by
  have hl' := (Finset.mem_filter.1 hl).2
  have hb := (Cube7.mem_Bx (R + 1) δ).1 hδ
  have h1 := cdc_csS_dsp N hN hd h2 l.1 δ (fun i => by
    have := hb i; rw [abs_le]; constructor <;> omega)
  have h3 := Cube.cdc_tri (csS (n := cn n' N) N (l.1 + dsp n' δ)) (csS (n := cn n' N) N l.1) c0
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩

theorem G_sup0 {E : Type*} [Zero E] (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (c0 : CS n' N) (r : ℕ)
    (y : Link n' → E) (hy : ∀ c, c ∉ Ball N r c0 → ∀ l, linkInClosedCell N c l → y l = 0)
    (l : Link n') (hl : l ∉ flS N c0 r) : y l = 0 := by
  refine hy (csS (n := cn n' N) N l.1) ?_ l (own_link N hN hd l)
  intro hm
  exact hl (Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_Ball N r _ _).1 hm⟩)

theorem G_YZs (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (c0 : CS n' N) (r : ℕ) (hr : 1 ≤ r)
    (u : Site n' × Fin 3) (hu : u ∈ plaqsY N (Ball N 1 c0)) : u.1 ∈ fsS N c0 (r + 1) := by
  obtain ⟨c, hc, hu⟩ := mem_plaqsY.1 hu
  have hc' := (mem_Ball N 1 _ _).1 hc
  unfold plaqsOf at hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
  have hpv := mem_Vf.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
  have h1 : Cube.cdc (csS (n := cn n' N) N (iota N c p.1)) c ≤ 1 := csS_iota N hN hd h4 c (fun i => p.1 i) (fun i => hpv i)
  have h3 := Cube.cdc_tri (csS (n := cn n' N) N (iota N c p.1)) c c0
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    show Cube.cdc (csS (n := cn n' N) N (iota N c p.1)) c0 ≤ r + 1
    omega⟩

theorem G_Gz (h2 : ∀ i, 2 ≤ n' i / N) (c0 : CS n' N) (r : ℕ) (z : Site n') (hz : z ∈ fsS N c0 (r + 1)) (I : Fin 3) :
    (csS (n := cn n' N) N z, (planeDirs I).1) ∈ cbS N c0 (r + 5) ∧
    (shift (planeDirs I).1 (csS (n := cn n' N) N z), (planeDirs I).2) ∈ cbS N c0 (r + 5) ∧
    (shift (planeDirs I).2 (csS (n := cn n' N) N z), (planeDirs I).1) ∈ cbS N c0 (r + 5) ∧
    (csS (n := cn n' N) N z, (planeDirs I).2) ∈ cbS N c0 (r + 5) := by
  have hz' := (Finset.mem_filter.1 hz).2
  have s1 := cdc_shift_coarse (N := N) h2 (csS (n := cn n' N) N z) (planeDirs I).1
  have s2 := cdc_shift_coarse (N := N) h2 (csS (n := cn n' N) N z) (planeDirs I).2
  have t1 := Cube.cdc_tri (shift (n := cn n' N) (planeDirs I).1 (csS (n := cn n' N) N z)) (csS (n := cn n' N) N z) c0
  have t2 := Cube.cdc_tri (shift (n := cn n' N) (planeDirs I).2 (csS (n := cn n' N) N z)) (csS (n := cn n' N) N z) c0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩ <;> simp only <;> omega

theorem G_P1 (hN : 0 < N) (hd : ∀ i, N ∣ n' i) (h4 : ∀ i, 4 ≤ n' i / N) (c0 q : CS n' N) (r : ℕ)
    (hq : Cube.cdc q c0 ≤ r + 3) (u : Site n' × Fin 3) (hu : u ∈ plaqsOf N q) :
    (csS (n := cn n' N) N u.1, u.2) ∈ cpS N c0 (r + 4) := by
  unfold plaqsOf at hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
  have hpv := mem_Vf.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
  have h1 : Cube.cdc (csS (n := cn n' N) N (iota N q p.1)) q ≤ 1 := csS_iota N hN hd h4 q (fun i => p.1 i) (fun i => hpv i)
  have h3 := Cube.cdc_tri (csS (n := cn n' N) N (iota N q p.1)) q c0
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    show Cube.cdc (csS (n := cn n' N) N (iota N q p.1)) c0 ≤ r + 4
    omega⟩

theorem G_P2 (h2 : ∀ i, 2 ≤ n' i / N) (c0 q : CS n' N) (r : ℕ) (hq : Cube.cdc q c0 ≤ r + 3) (y : Fin 3 × Bool) :
    gf (q, y) ∈ cpS N c0 (r + 4) := by
  have h1 := cdc_gf (N := N) h2 q y
  have h3 := Cube.cdc_tri (gf (q, y)).1 q c0
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩

theorem G_P3 (h2 : ∀ i, 2 ≤ n' i / N) (c0 : CS n' N) (r : ℕ) (p : CS n' N × Fin 3) (hp : p ∈ cpS N c0 (r + 4)) :
    (p.1, (planeDirs p.2).1) ∈ cbS N c0 (r + 5) ∧
    (shift (planeDirs p.2).1 p.1, (planeDirs p.2).2) ∈ cbS N c0 (r + 5) ∧
    (shift (planeDirs p.2).2 p.1, (planeDirs p.2).1) ∈ cbS N c0 (r + 5) ∧
    (p.1, (planeDirs p.2).2) ∈ cbS N c0 (r + 5) := by
  have hp' := (Finset.mem_filter.1 hp).2
  have s1 := cdc_shift_coarse (N := N) h2 p.1 (planeDirs p.2).1
  have s2 := cdc_shift_coarse (N := N) h2 p.1 (planeDirs p.2).2
  have t1 := Cube.cdc_tri (shift (n := cn n' N) (planeDirs p.2).1 p.1) p.1 c0
  have t2 := Cube.cdc_tri (shift (n := cn n' N) (planeDirs p.2).2 p.1) p.1 c0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩ <;> simp only <;> omega

end Blk
end Lat3
end UVLean
