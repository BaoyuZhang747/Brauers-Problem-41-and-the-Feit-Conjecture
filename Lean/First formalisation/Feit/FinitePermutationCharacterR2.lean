import Feit.OrdinaryVirtualExpansionR2
import Feit.HomogeneousQuotient
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Genuine finite permutation representations, their rational integral
characters, and supportwise representation kernels. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.FinitePermutationCharacterR2

variable {G Ω : Type} [Group G] [Fintype Ω] (a : G →* Equiv.Perm Ω)

def representation : Representation ℂ G (Ω → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (Matrix.permMatrixHom.comp a)

theorem character_matrix (g : G) : (representation a).character g =
    Matrix.trace ((a g)⁻¹.permMatrix ℂ) := Matrix.trace_toLin'_eq _

theorem character_fixed_points (g : G) : (representation a).character g =
    ((Function.fixedPoints (a g)).ncard : ℂ) := by
  rw [character_matrix, Matrix.trace_permutation]
  congr 1
  congr 1
  ext x
  change (a g).symm x = x ↔ a g x = x
  constructor
  · intro hx
    have he := congrArg (a g) hx
    simpa only [Equiv.apply_symm_apply] using he.symm
  · intro hx
    have he := congrArg (a g).symm hx
    simpa only [Equiv.symm_apply_apply] using he.symm

theorem character_sum (g : G) : (representation a).character g =
    ∑ x : Ω, if a g x = x then (1 : ℂ) else 0 := by
  rw [character_fixed_points]
  simp only [Finset.sum_boole]
  rw [← Set.ncard_coe_finset]
  congr 1
  congr 1
  ext x
  simp [Function.fixedPoints, Function.IsFixedPt]

theorem representation_eq_one (g : G) (hg : a g = 1) : representation a g = 1 := by
  change Matrix.toLin' (Matrix.permMatrixHom (a g)) = 1
  rw [hg, map_one, Matrix.toLin'_one]
  rfl

variable [Finite G]

def virtualCharacter : VirtualCharacter G :=
  OrdinaryVirtualExpansionR2.character (representation a)

@[simp] theorem virtualCharacter_values (g : G) :
    VirtualCharacter.character (virtualCharacter a) g = (representation a).character g :=
  congrFun (OrdinaryVirtualExpansionR2.character_values _) g

theorem rational_values (g : G) : ∃ t : ℚ,
    VirtualCharacter.character (virtualCharacter a) g = t := by
  refine ⟨(Function.fixedPoints (a g)).ncard, ?_⟩
  rw [virtualCharacter_values, character_fixed_points]
  simp only [Rat.cast_natCast]

/-- The actual permutation kernel is contained in the kernel of every
supported irreducible, not just in the value-kernel of the character sum. -/
theorem supported_kernel (η : Irr G) (hη : η ∈ (virtualCharacter a).support) :
    a.ker ≤ η.realization.representation.ker := by
  let : Representation.IsIrreducible η.realization.representation := η.realization.irreducible
  have hc := Finsupp.mem_support_iff.mp hη
  change OrdinaryVirtualExpansionR2.character (representation a) η ≠ 0 at hc
  rw [OrdinaryVirtualExpansionR2.coefficient_eq_hom_finrank] at hc
  have hp : 0 < Module.finrank ℂ
      (Representation.IntertwiningMap η.realization.representation (representation a)) :=
    Nat.pos_of_ne_zero (fun hz => hc (by rw [hz]; rfl))
  obtain ⟨f, hf⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hp
  intro g hg
  apply kernel_le_of_nonzero_intertwiner η.realization.representation (representation a) f hf
  exact representation_eq_one a g hg

end Feit.FinitePermutationCharacterR2
