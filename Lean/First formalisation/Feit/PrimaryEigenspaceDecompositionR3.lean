import Feit.GeneralizedEigenNilpotentR3
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Finite support and dimension exhaustion by actual primary spaces.
The decomposition requires an algebraically closed coefficient field.
No Jordan-basis input or conjugacy classification is involved. -/

noncomputable section
namespace Feit.PrimaryEigenspaceDecompositionR3
open GeneralizedEigenNilpotentR3
open scoped BigOperators DirectSum

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem space_ne_bot_iff (f : Module.End K V) (a : K) :
    space f a ≠ ⊥ ↔ f.HasEigenvalue a := by
  change f.HasUnifEigenvalue a ⊤ ↔ f.HasEigenvalue a
  exact Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (by simp)

variable [FiniteDimensional K V]

theorem finite_primary_support (f : Module.End K V) : Set.Finite {a | space f a ≠ ⊥} := by
  simpa only [space_ne_bot_iff] using f.finite_hasEigenvalue

abbrev Support (f : Module.End K V) := {a : K // space f a ≠ ⊥}

instance supportFintype (f : Module.End K V) : Fintype (Support f) :=
  (finite_primary_support f).fintype

section AlgebraicallyClosed
variable [IsAlgClosed K]
local instance : DecidableEq K := Classical.decEq K

theorem spaces_internal (f : Module.End K V) : DirectSum.IsInternal (space f) := by
  classical
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.independent_maxGenEigenspace f.iSup_maxGenEigenspace_eq_top

theorem support_spaces_internal (f : Module.End K V) :
    DirectSum.IsInternal (fun a : Support f => space f a.val) :=
  DirectSum.isInternal_ne_bot_iff.mpr (spaces_internal f)

def decomposition (f : Module.End K V) : (⨁ a : Support f, space f a.val) ≃ₗ[K] V :=
  (support_spaces_internal f).submodule_iSupIndep.linearEquiv
    (support_spaces_internal f).submodule_iSup_eq_top

theorem sum_primary_dimensions (f : Module.End K V) :
    (∑ a : Support f, Module.finrank K (space f a.val)) = Module.finrank K V := by
  rw [← Module.finrank_directSum]
  exact (decomposition f).finrank_eq

end AlgebraicallyClosed
end Feit.PrimaryEigenspaceDecompositionR3

