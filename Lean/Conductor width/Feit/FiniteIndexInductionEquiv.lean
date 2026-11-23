import Mathlib.RepresentationTheory.FiniteIndex

/-!
# The actual finite-index induction/coinduction equivalence

This is the representation-level form of mathlib's `Rep.indCoindIso`, using
its proved maps and inverse identities without bundled-category universe bounds.
-/

noncomputable section
namespace Feit.FiniteIndexInductionEquiv

open Representation

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (H : Subgroup G) [H.FiniteIndex] (X : Representation K H V)

set_option backward.isDefEq.respectTransparency.types false in
/-- The explicit finite-index equivalence, valid for independent carrier universes. -/
def equiv : Equiv (ind H.subtype X) (coind H.subtype X) := by
  classical
  exact Representation.Equiv.mk (LinearEquiv.ofLinearMap
    (Rep.indToCoind (Rep.of X)) (Rep.coindToInd (Rep.of X))
    (Rep.coindToInd_indToCoind (Rep.of X)) (Rep.indToCoind_coindToInd (Rep.of X)))
    (fun g => by
      ext x v y
      simpa using Rep.indToCoindAux_fst_mul_inv (A := Rep.of X) x g y v)

end Feit.FiniteIndexInductionEquiv
