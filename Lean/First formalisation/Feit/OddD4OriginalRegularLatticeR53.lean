import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order

/-! The two literal integral matrices in the original odd-characteristic
D4 regular embedding, and the rank-one sign argument for its central
torus. The algebraic root-datum and torus dictionaries are separate cited
inputs; this module neither assumes nor constructs the final relation. -/
set_option Elab.async false
namespace Feit.OddD4OriginalRegularLatticeR53

abbrev Pair := Int × Int
def triality (x : Pair) : Pair := (-x.2, x.1 - x.2)
def graphSwap (x : Pair) : Pair := (x.2, x.1)

theorem integral_diagram_relations (x : Pair) :
    triality (triality (triality x)) = x ∧
    graphSwap (graphSwap x) = x ∧
    graphSwap (triality (graphSwap x)) = triality (triality x) := by
  rcases x with ⟨u,v⟩
  constructor
  · apply Prod.ext <;> dsimp [triality] <;> omega
  constructor
  · rfl
  · apply Prod.ext <;> dsimp [triality,graphSwap] <;> omega

/-- These are the same classes as omega3 -> omega4 and omega4 ->
omega1 = omega3+omega4 in the actual D4 weight/root quotient. -/
theorem central_class_compatibility (x : Pair) :
    (triality x).1 % 2 = x.2 % 2 ∧
    (triality x).2 % 2 = (x.1 + x.2) % 2 ∧
    (graphSwap x).1 % 2 = x.2 % 2 ∧
    (graphSwap x).2 % 2 = x.1 % 2 := by
  dsimp [triality,graphSwap]
  omega

/-- An actual automorphism of a rank-one cocharacter lattice has sign
plus or minus one. If its cube fixes the lattice, the sign is plus one. -/
theorem rank_one_cube_trivial (s : Int) (hs : s=1 ∨ s = -1)
    (hcube : s*s*s=1) : s=1 := by
  rcases hs with rfl | rfl
  · rfl
  · norm_num at hcube

end Feit.OddD4OriginalRegularLatticeR53
