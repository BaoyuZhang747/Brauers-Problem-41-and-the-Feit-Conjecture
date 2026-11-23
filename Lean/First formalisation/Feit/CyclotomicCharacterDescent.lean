import Feit.BrauerRealisation
import Feit.CharacterHom
import Feit.ComponentQuotientDescent

/-!
# Ordinary descent from actual cyclotomic coefficient matrices

The supplied coefficient representation affords the given irreducible ordinary
character. Character orthogonality gives an actual complex representation
equivalence. It follows that their kernels agree, so actual surjective descent
produces an ordinary character afforded by the descended coefficient matrices.
No faithfulness criterion or desired kernel containment is assumed.
-/

noncomputable section
namespace Feit

section Kernels

variable {K G V U : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

/-- An actual intertwining equivalence transports the representation kernel. -/
theorem representationEquiv_kernel_le {R : Representation K G V}
    {S : Representation K G U} (e : Representation.Equiv R S) : R.ker ≤ S.ker := by
  intro g hg
  change S g = 1
  rw [← e.conj_apply_self g, show R g = 1 from hg]
  ext v
  simp [LinearEquiv.conj_apply_apply]
  exact e.toLinearEquiv.apply_symm_apply v

/-- Equivalent actual representations have the same group kernel. -/
theorem representationEquiv_kernel_eq {R : Representation K G V}
    {S : Representation K G U} (e : Representation.Equiv R S) : R.ker = S.ker :=
  le_antisymm (representationEquiv_kernel_le e) (representationEquiv_kernel_le e.symm)

end Kernels

section ScalarExtensionKernel

variable {K L G ι : Type*} [Field K] [Field L] [Group G]
  [Fintype ι] [DecidableEq ι]

/-- Entrywise extension along a field homomorphism preserves the exact kernel. -/
theorem coordinateScalarExtension_kernel (φ : K →+* L)
    (R : Representation K G (ι → K)) : (coordinateScalarExtension φ R).ker = R.ker := by
  ext g
  change coordinateScalarExtension φ R g = 1 ↔ R g = 1
  constructor
  · intro hg
    have hm := congrArg LinearMap.toMatrix' hg
    rw [toMatrix_coordinateScalarExtension, LinearMap.toMatrix'_one] at hm
    apply LinearMap.toMatrix'.injective
    rw [LinearMap.toMatrix'_one]
    apply Matrix.map_injective φ.injective
    change (LinearMap.toMatrix' (R g)).map φ = (1 : Matrix ι ι K).map φ
    rw [Matrix.map_one φ (map_zero φ) (map_one φ)]
    exact hm
  · intro hg
    apply LinearMap.toMatrix'.injective
    rw [toMatrix_coordinateScalarExtension, hg, LinearMap.toMatrix'_one,
      LinearMap.toMatrix'_one, Matrix.map_one φ (map_zero φ) (map_one φ)]

end ScalarExtensionKernel

namespace CyclotomicCharacterDescent

variable {A B : Type*} [Group A] [Finite A] [Group B] {r : ℕ}

/-- Equality of the actual trace characters gives a genuine complex equivalence;
irreducibility of the coefficient representation is a consequence, not an input. -/
def affordingEquiv (χ : OrdinaryIrreducibleCharacter A)
    (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a, (R.character a : ℂ) = χ.character a) :
    Representation.Equiv χ.representation
      (coordinateScalarExtension cyclotomicClosure.subtype R) := by
  letI : Representation.IsIrreducible χ.representation := χ.irreducible
  apply Classical.choice
  apply nonempty_representationEquiv_of_character_eq_of_irreducible_left
  funext a
  rw [coordinateScalarExtension_character]
  exact (hR a).symm

/-- Supplied coefficient matrices and the ordinary representation have exactly
the same kernel, proved through complex scalar extension and an actual equivalence. -/
theorem kernel_eq (χ : OrdinaryIrreducibleCharacter A)
    (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a, (R.character a : ℂ) = χ.character a) : R.ker = χ.representation.ker := by
  have h : χ.representation.ker =
      (coordinateScalarExtension cyclotomicClosure.subtype R).ker :=
    representationEquiv_kernel_eq (affordingEquiv χ R hR)
  rw [coordinateScalarExtension_kernel] at h
  exact h.symm

/-- The kernel condition for ordinary descent is derived from the supplied
coefficient representation; it is not a new ordinary-character premise. -/
theorem kernel_le (f : A →* B) (χ : OrdinaryIrreducibleCharacter A)
    (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a, (R.character a : ℂ) = χ.character a)
    (hker : f.ker ≤ R.ker) : f.ker ≤ χ.representation.ker := by
  rw [← kernel_eq χ R hR]
  exact hker

/-- The actual downstairs ordinary irreducible, constructed by the existing
surjective descent API with its kernel condition now proved. -/
def descend (f : A →* B) (hf : Function.Surjective f)
    (χ : OrdinaryIrreducibleCharacter A)
    (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a, (R.character a : ℂ) = χ.character a) (hker : f.ker ≤ R.ker) :
    OrdinaryIrreducibleCharacter B :=
  χ.descend f hf (kernel_le f χ R hR hker)

/-- The descended coefficient matrices afford the constructed ordinary character. -/
theorem descend_affords (f : A →* B) (hf : Function.Surjective f)
    (χ : OrdinaryIrreducibleCharacter A)
    (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a, (R.character a : ℂ) = χ.character a) (hker : f.ker ≤ R.ker) (b : B) :
    ((RepresentationSurjectiveDescent.descend f hf R hker).character b : ℂ) =
      (descend f hf χ R hR hker).character b := by
  obtain ⟨a, rfl⟩ := hf b
  change (LinearMap.trace cyclotomicClosure _
    (RepresentationSurjectiveDescent.descend f hf R hker (f a)) : ℂ) = _
  rw [RepresentationSurjectiveDescent.descend_apply]
  exact (hR a).trans (χ.descend_character_apply f hf (kernel_le f χ R hR hker) a).symm

/-- Descent preserves the ordinary degree. -/
theorem descend_degree (f : A →* B) (hf : Function.Surjective f)
    (χ : OrdinaryIrreducibleCharacter A)
    (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a, (R.character a : ℂ) = χ.character a) (hker : f.ker ≤ R.ker) :
    (descend f hf χ R hR hker).degree = χ.degree := rfl

/-- Surjective descent preserves the actual character value field. -/
theorem descend_field (f : A →* B) (hf : Function.Surjective f)
    (χ : OrdinaryIrreducibleCharacter A)
    (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a, (R.character a : ℂ) = χ.character a) (hker : f.ker ≤ R.ker) :
    (descend f hf χ R hR hker).field = χ.field :=
  χ.descend_field f hf (kernel_le f χ R hR hker)

/-- Surjective descent preserves the actual conductor. -/
theorem descend_conductor (f : A →* B) (hf : Function.Surjective f)
    (χ : OrdinaryIrreducibleCharacter A)
    (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a, (R.character a : ℂ) = χ.character a) (hker : f.ker ≤ R.ker) :
    characterConductor (descend f hf χ R hR hker).character = characterConductor χ.character :=
  χ.descend_conductor f hf (kernel_le f χ R hR hker)

/-- The downstairs affording assertion also yields an actual complex equivalence. -/
def descendedEquiv [Finite B] (f : A →* B) (hf : Function.Surjective f)
    (χ : OrdinaryIrreducibleCharacter A)
    (R : Representation cyclotomicClosure A (Fin r → cyclotomicClosure))
    (hR : ∀ a, (R.character a : ℂ) = χ.character a) (hker : f.ker ≤ R.ker) :
    Representation.Equiv (descend f hf χ R hR hker).representation
      (coordinateScalarExtension cyclotomicClosure.subtype
        (RepresentationSurjectiveDescent.descend f hf R hker)) :=
  affordingEquiv (descend f hf χ R hR hker)
    (RepresentationSurjectiveDescent.descend f hf R hker)
    (descend_affords f hf χ R hR hker)

end CyclotomicCharacterDescent
end Feit
