import Feit.CharacterEquivalence
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Concrete scalar endomorphisms of irreducible complex representations

Schur's lemma is stated here for actual commuting linear maps and coordinate
matrices. Irreducibility includes nontriviality of the representation. No
finiteness assumption on the acting monoid is required.
-/

noncomputable section

namespace Feit

section LinearMaps

variable {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- Every equivariant endomorphism of an irreducible complex representation
is a unique scalar multiple of its identity intertwiner. -/
theorem scalar_intertwining_unique (ρ : Representation ℂ G V)
    [Representation.IsIrreducible ρ] (f : Representation.IntertwiningMap ρ ρ) :
    ∃! a : ℂ, f = a • 1 := by
  have hbij :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)
  obtain ⟨a, ha⟩ := hbij.2 f
  refine ⟨a, ha.symm, ?_⟩
  intro b hb
  apply hbij.1
  exact hb.symm.trans ha.symm

/-- A linear endomorphism commuting with an irreducible complex representation
is scalar. -/
theorem scalar_linearMap_of_commutes (ρ : Representation ℂ G V)
    [Representation.IsIrreducible ρ] (A : Module.End ℂ V)
    (hcomm : ∀ g, A.comp (ρ g) = (ρ g).comp A) :
    ∃ a : ℂ, A = a • (1 : Module.End ℂ V) := by
  let f : Representation.IntertwiningMap ρ ρ := ⟨A, hcomm⟩
  obtain ⟨a, ha, _⟩ := scalar_intertwining_unique ρ f
  refine ⟨a, ?_⟩
  exact congrArg Representation.IntertwiningMap.toLinearMap ha

end LinearMaps

section Matrices

variable {G ι : Type*} [Monoid G] [Fintype ι] [DecidableEq ι]

/-- A coordinate matrix commuting with every matrix of an irreducible complex
representation is a scalar matrix. -/
theorem scalar_matrix_of_commutes (ρ : Representation ℂ G (ι → ℂ))
    [Representation.IsIrreducible ρ] (A : Matrix ι ι ℂ)
    (hcomm : ∀ g, A * LinearMap.toMatrixAlgEquiv' (ρ g) =
      LinearMap.toMatrixAlgEquiv' (ρ g) * A) :
    ∃ a : ℂ, A = a • (1 : Matrix ι ι ℂ) := by
  let e : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ) := Matrix.toLinAlgEquiv'
  have hlin : ∀ g, (e A).comp (ρ g) = (ρ g).comp (e A) := by
    intro g
    have h := congrArg e (hcomm g)
    simpa only [map_mul, e, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv',
      Module.End.mul_eq_comp] using h
  obtain ⟨a, ha⟩ := scalar_linearMap_of_commutes ρ (e A) hlin
  refine ⟨a, e.injective ?_⟩
  simpa only [map_smul, map_one] using ha

end Matrices
end Feit
