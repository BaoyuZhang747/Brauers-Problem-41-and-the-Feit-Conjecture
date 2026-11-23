import Feit.BKNTOrdinaryInertiaR51
import Feit.MatchedTensorNormal
import Feit.CoefficientNormalIntertwinersR2

/-! The actual normal representation of an original BKNT associated system.
Its character and absolute irreducibility are derived from normal_left and
affords. No extra normal representation, character equality or irreducibility
is an input to the original common-return descent. -/
noncomputable section
set_option Elab.async false
namespace Feit.BKNTOriginalNormalRepresentationR51
open BKNT ProjectiveMatrixDuality

variable {G : Type*} [Group G] [Finite G]
  {N : Subgroup G} [N.Normal] {θ : OrdinaryIrreducibleCharacter N}

def normalMatrices (P : AssociatedProjective N θ) :
    N →* (Matrix (Fin P.degree) (Fin P.degree) cyclotomicClosure)ˣ where
  toFun n := P.matrix n.val
  map_one' := P.one
  map_mul' n m := P.normal_left m.val
    ((BKNTOrdinaryInertiaR51.mem_inertia_iff N θ m.val).mp
      (BKNTOrdinaryInertiaR51.normal_le_inertia N θ m.property)) n

def normalRepresentation (P : AssociatedProjective N θ) :
    Representation cyclotomicClosure N (Fin P.degree → cyclotomicClosure) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((Units.coeHom _).comp (normalMatrices P))

theorem normalRepresentation_matrix (P : AssociatedProjective N θ) (n : N) :
    representationMatrixOver (normalRepresentation P) n = P.matrix n.val := by
  apply Units.ext
  exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _

theorem normalRepresentation_character (P : AssociatedProjective N θ) (n : N) :
    (normalRepresentation P).character n = θ.closureCharacter n := by
  change LinearMap.trace cyclotomicClosure _
    (Matrix.toLin' (P.matrix n.val : Matrix (Fin P.degree) (Fin P.degree)
      cyclotomicClosure)) = _
  rw [Matrix.trace_toLin'_eq]
  exact P.affords n

theorem normalRepresentation_complex_character (P : AssociatedProjective N θ) :
    (coordinateScalarExtension cyclotomicClosure.subtype
      (normalRepresentation P)).character = θ.character := by
  funext n
  rw [coordinateScalarExtension_character, normalRepresentation_character]
  exact θ.closureCharacter_coe n

theorem normalRepresentation_complex_irreducible (P : AssociatedProjective N θ) :
    Representation.IsIrreducible
      (coordinateScalarExtension cyclotomicClosure.subtype (normalRepresentation P)) := by
  have transfer (R : Representation ℂ N (Fin P.degree → ℂ))
      (hR : R.character = θ.character) : Representation.IsIrreducible R := by
    let := θ.irreducible
    exact MatchedTensorNormal.isIrreducible_of_character_eq θ.representation R hR.symm
  exact transfer _ (normalRepresentation_complex_character P)

theorem normalRepresentation_embedding_irreducible (P : AssociatedProjective N θ)
    (φ : cyclotomicClosure →+* ℂ) :
    Representation.IsIrreducible (coordinateScalarExtension φ (normalRepresentation P)) := by
  letI := normalRepresentation_complex_irreducible P
  exact coordinateScalarExtension_irreducible_of_embedding
    cyclotomicClosure.subtype φ (normalRepresentation P)

theorem normalRepresentation_twisted_matrix (P : AssociatedProjective N θ)
    (σ : cyclotomicClosure ≃+* cyclotomicClosure) (a : MulAut N) (n : N) :
    representationMatrixOver
      ((coordinateScalarExtension σ.toRingHom (normalRepresentation P)).comp a.toMonoidHom) n =
        coefficient σ (P.matrix (a n).val) := by
  rw [representationMatrixOver_comp, representationMatrixOver_coefficient,
    normalRepresentation_matrix]
  rfl

theorem normalRepresentation_twisted_irreducible (P : AssociatedProjective N θ)
    (σ : cyclotomicClosure ≃+* cyclotomicClosure) (a : MulAut N)
    (φ : cyclotomicClosure →+* ℂ) :
    Representation.IsIrreducible (coordinateScalarExtension φ
      ((coordinateScalarExtension σ.toRingHom (normalRepresentation P)).comp a.toMonoidHom)) := by
  rw [coordinateScalarExtension_domain_comp]
  apply (isIrreducible_comp_iff_of_surjective _ a.toMonoidHom a.surjective).mpr
  letI := normalRepresentation_embedding_irreducible P φ
  exact coordinateScalarExtension_irreducible_twice φ σ.toRingHom (normalRepresentation P)

end Feit.BKNTOriginalNormalRepresentationR51
