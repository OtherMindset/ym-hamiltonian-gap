/- Corollaries of Theorem 8a for U(1) and SU(2): `PartH'` and then Theorem UV, conditional on `Hyp8aS`. -/
import LongTable.Thm8b
import LongTable.KernelU1
import LongTable.SU2Pos
import LongTable.LieU1
import LongTable.LieSU2
import LongTable.SLModule8

namespace UVLean
namespace Stmt2

/-- `PartH'` for U(1) follows from the unproved statements `Hyp8aS` (`S`, `Sc`, `Lev1`, `Tgood`, `EnvOK`, positivity of `s`). -/
theorem partH'_U1 (K : ℕ) (hK6 : 6 ≤ K)
    (h : Hyp8aS Lat3.lieU1 U1 U1k.kernelFacts_U1 U1_plaq K) : PartH' (Zfun U1) :=
  partH'_of_8a Lat3.lieU1 U1 U1k.kernelFacts_U1 U1_plaq U1_plaqConj K hK6 (SL_module8_U1 K) h

theorem partH'_SU2 (K : ℕ) (hK6 : 6 ≤ K)
    (h : Hyp8aS Lat3.lieSU2 SU2 SU2k.kernelFacts_SU2 SU2_plaq K) : PartH' (Zfun SU2) :=
  partH'_of_8a Lat3.lieSU2 SU2 SU2k.kernelFacts_SU2 SU2_plaq SU2_plaqConj K hK6 (SL_module8_SU2 K) h

/-- Conditional only on `Hyp8aS`: not an unconditional theorem. -/
theorem UV_U1_of_8a (K : ℕ) (hK6 : 6 ≤ K)
    (h : Hyp8aS Lat3.lieU1 U1 U1k.kernelFacts_U1 U1_plaq K) : TheoremUV (Zfun U1) :=
  TheoremUV_U1' (partH'_U1 K hK6 h)

theorem UV_SU2_of_8a (K : ℕ) (hK6 : 6 ≤ K)
    (h : Hyp8aS Lat3.lieSU2 SU2 SU2k.kernelFacts_SU2 SU2_plaq K) : TheoremUV (Zfun SU2) :=
  TheoremUV_SU2'' (partH'_SU2 K hK6 h)

/-- With Theorem 8b: `PartH'` for U(1) and SU(2) from the statements `Hyp8bS`, which are not proved. -/
theorem partH'_U1_of_8b (K : ℕ) (hK6 : 6 ≤ K)
    (h : Hyp8bS Lat3.lieU1 U1 U1k.kernelFacts_U1 U1_plaq K) : PartH' (Zfun U1) :=
  partH'_of_8b Lat3.lieU1 U1 U1k.kernelFacts_U1 U1_plaq U1_plaqConj K hK6 (SL_module8_U1 K) h

theorem partH'_SU2_of_8b (K : ℕ) (hK6 : 6 ≤ K)
    (h : Hyp8bS Lat3.lieSU2 SU2 SU2k.kernelFacts_SU2 SU2_plaq K) : PartH' (Zfun SU2) :=
  partH'_of_8b Lat3.lieSU2 SU2 SU2k.kernelFacts_SU2 SU2_plaq SU2_plaqConj K hK6 (SL_module8_SU2 K) h

theorem UV_U1_of_8b (K : ℕ) (hK6 : 6 ≤ K)
    (h : Hyp8bS Lat3.lieU1 U1 U1k.kernelFacts_U1 U1_plaq K) : TheoremUV (Zfun U1) :=
  TheoremUV_U1' (partH'_U1_of_8b K hK6 h)

theorem UV_SU2_of_8b (K : ℕ) (hK6 : 6 ≤ K)
    (h : Hyp8bS Lat3.lieSU2 SU2 SU2k.kernelFacts_SU2 SU2_plaq K) : TheoremUV (Zfun SU2) :=
  TheoremUV_SU2'' (partH'_SU2_of_8b K hK6 h)

end Stmt2
end UVLean
