import Feit.FiniteCyclotomicFamily
import Feit.CoefficientCharacterEquivalence
import Feit.CharacterTransport

/-! Actual automorphism covariance of ordinary characters constructs the
fraction-field equivalences between their common cyclotomic realizations.
No equivariance of a decomposition matrix is assumed here. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteCyclotomicFamily

variable {G I : Type*} [Group G] [Finite G] [Fintype I]
  {χ : I → Irr G} (R : FiniteCyclotomicFamily χ)

omit [Finite G] [Fintype I] in
theorem complex_irreducible (i : I) : Representation.IsIrreducible
    (coordinateScalarExtension R.field.subtype (R.representation i)) := by
  let : Representation.IsIrreducible (χ i).realization.representation :=
    (χ i).realization.irreducible
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  let E := LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule (χ i).realization.representation
      (coordinateScalarExtension R.field.subtype (R.representation i))
      (R.equivalence i).toIntertwiningMap) (R.equivalence i).bijective
  exact IsSimpleModule.congr E.symm

theorem nonempty_pull_equiv (a : MulAut G) (i j : I)
    (hχ : ∀ g, χ i (a.symm g) = χ j g) :
    Nonempty (Representation.Equiv
      ((R.representation i).comp a.symm.toMonoidHom) (R.representation j)) := by
  let : Representation.IsIrreducible
      (coordinateScalarExtension R.field.subtype (R.representation i)) := R.complex_irreducible i
  have he : coordinateScalarExtension R.field.subtype
      ((R.representation i).comp a.symm.toMonoidHom) =
        (coordinateScalarExtension R.field.subtype (R.representation i)).comp a.symm.toMonoidHom := rfl
  let : Representation.IsIrreducible (coordinateScalarExtension R.field.subtype
      ((R.representation i).comp a.symm.toMonoidHom)) := by
    rw [he]
    exact (isIrreducible_comp_iff_of_surjective _ a.symm.toMonoidHom a.symm.surjective).mpr
      inferInstance
  apply coefficientEquiv_of_complex_character_eq R.field.subtype
    ((R.representation i).comp a.symm.toMonoidHom) (R.representation j)
  funext g
  rw [he]
  change (coordinateScalarExtension R.field.subtype (R.representation i)).character (a.symm g) = _
  rw [coordinateScalarExtension_character, coordinateScalarExtension_character]
  exact (R.affords i (a.symm g)).trans ((hχ g).trans (R.affords j g).symm)

def pullEquiv (a : MulAut G) (i j : I)
    (hχ : ∀ g, χ i (a.symm g) = χ j g) : Representation.Equiv
      ((R.representation i).comp a.symm.toMonoidHom) (R.representation j) :=
  Classical.choice (R.nonempty_pull_equiv a i j hχ)

end Feit.FiniteCyclotomicFamily
