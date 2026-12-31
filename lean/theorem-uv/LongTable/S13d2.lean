/- `Ucfg N h 1` does not depend on the torus of the trivial coarse configuration (types of `K1_translate` and `K1_alg`).
No `sorry`. -/
import LongTable.S13c9

open scoped Classical

namespace UVLean
namespace Lat3
namespace Blk

variable {n₁ n₂ n' : Tor} {G : Type} [Group G]

theorem Ucfg_one_conf (N : ℕ) (h : Link n' → G) :
    Ucfg (n := n₁) N h (1 : Conf n₁ G) = Ucfg (n := n₂) N h (1 : Conf n₂ G) := by
  funext l
  unfold Ucfg
  simp [Pi.one_apply]

end Blk
end Lat3
end UVLean
