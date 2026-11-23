import Feit.FullEndOppositeMultiplicityOneR30
import Feit.G2OriginalScalarMatchedPairR28

/-! The literal normal module and the SAME irreducible constituent are used in
the full endomorphism algebra. The general GM simple-Hom and dimension
correspondence yield multiplicity one; the central projector then constructs
a rational-valued extension. This is an internal composition lemma: the
original caller supplies the actual induced representation and full algebra.
Rational character values do not assert a rational form of the module. -/
noncomputable section
namespace Feit.FullEndSelectedRationalExtensionR31
open CyclicAutomorphismAmbient

variable {A V : Type} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

abbrev normalModule (N : Subgroup A) (rho : Representation ℂ A V) :=
  Representation.asModule (rho.comp N.subtype)

abbrev characterModule (N : Subgroup A) (chi : Irr N) :=
  chi.realization.representation.asModule

abbrev homSpace (N : Subgroup A) (chi : Irr N) (rho : Representation ℂ A V) :=
  normalModule N rho →ₗ[MonoidAlgebra ℂ N] characterModule N chi

local instance precomposition (N : Subgroup A) (chi : Irr N)
    (rho : Representation ℂ A V) :
    Module (Module.End (MonoidAlgebra ℂ N) (normalModule N rho))ᵐᵒᵖ
      (homSpace N chi rho) :=
  FullEndOppositeMultiplicityOneR30.precompositionModule
    (MonoidAlgebra ℂ N) (normalModule N rho) (characterModule N chi)

theorem hom_finite (N : Subgroup A) (chi : Irr N) (rho : Representation ℂ A V) :
    FiniteDimensional ℂ (homSpace N chi rho) :=
  Module.Finite.of_injective
    (LinearMap.restrictScalarsₗ ℂ (MonoidAlgebra ℂ N)
      (normalModule N rho) (characterModule N chi) ℂ)
    (LinearMap.restrictScalars_injective ℂ)

theorem multiplicity_one (N : Subgroup A) (chi : Irr N)
    (rho : Representation ℂ A V) (W : Type) [CommGroup W]
    (fullAlgebra : (Module.End (MonoidAlgebra ℂ N) (normalModule N rho))ᵐᵒᵖ
      ≃ₐ[ℂ] MonoidAlgebra ℂ W)
    (hsimple : IsSimpleModule
      (Module.End (MonoidAlgebra ℂ N) (normalModule N rho))ᵐᵒᵖ
      (homSpace N chi rho))
    (dimension_dictionary : (Module.finrank ℂ (homSpace N chi rho) : ℂ) =
      characterInnerProduct (chi : N → ℂ) (rho.character ∘ N.subtype)) :
    characterInnerProduct (chi : N → ℂ) (rho.character ∘ N.subtype) = 1 := by
  letI := hom_finite N chi rho
  have hd := FullEndOppositeMultiplicityOneR30.hom_finrank_one
    (MonoidAlgebra ℂ N) (normalModule N rho) (characterModule N chi)
    W fullAlgebra hsimple
  rw [← dimension_dictionary, hd, Nat.cast_one]

theorem exists_rational_extension (N : Subgroup A) [N.Normal] (chi : Irr N)
    (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (rho : Representation ℂ A V) (W : Type) [CommGroup W]
    (fullAlgebra : (Module.End (MonoidAlgebra ℂ N) (normalModule N rho))ᵐᵒᵖ
      ≃ₐ[ℂ] MonoidAlgebra ℂ W)
    (hsimple : IsSimpleModule
      (Module.End (MonoidAlgebra ℂ N) (normalModule N rho))ᵐᵒᵖ
      (homSpace N chi rho))
    (dimension_dictionary : (Module.finrank ℂ (homSpace N chi rho) : ℂ) =
      characterInnerProduct (chi : N → ℂ) (rho.character ∘ N.subtype))
    (hchi : ∀ n : N, ∃ c : ℚ, chi n = (c : ℂ))
    (hrho : ∀ a : A, ∃ c : ℚ, rho.character a = (c : ℂ)) :
    ∃ U : Irr A, (∀ n : N, U n = chi n) ∧
      (∀ a : A, ∃ c : ℚ, U a = (c : ℂ)) := by
  have hm := multiplicity_one N chi rho W fullAlgebra hsimple dimension_dictionary
  let Z := MultiplicityOneSelectionR6.selected N chi hinv rho hm
  refine ⟨Irr.ofOrdinary Z, ?_, ?_⟩
  · intro n
    exact MultiplicityOneSelectionR6.selected_extends N chi hinv rho hm n
  · intro a
    exact RationalMultiplicityOneExtensionR30.selected_rational
      N chi hinv rho hm hchi hrho a

theorem realization {T : Type} [Group T] [Finite T]
    (psi : MulAut T) (chi : Irr T)
    (hinv : ∀ g : T, chi (psi g) = chi g)
    (rho : Representation ℂ (Ambient psi) V) (W : Type) [CommGroup W]
    (fullAlgebra :
      (Module.End (MonoidAlgebra ℂ (normal psi)) (normalModule (normal psi) rho))ᵐᵒᵖ
        ≃ₐ[ℂ] MonoidAlgebra ℂ W)
    (hsimple : IsSimpleModule
      (Module.End (MonoidAlgebra ℂ (normal psi)) (normalModule (normal psi) rho))ᵐᵒᵖ
      (homSpace (normal psi) (normalCharacter psi chi) rho))
    (dimension_dictionary :
      (Module.finrank ℂ (homSpace (normal psi) (normalCharacter psi chi) rho) : ℂ) =
        characterInnerProduct (normalCharacter psi chi : normal psi → ℂ)
          (rho.character ∘ (normal psi).subtype))
    (hchi : ∀ g : T, ∃ c : ℚ, chi g = (c : ℂ))
    (hrho : ∀ a : Ambient psi, ∃ c : ℚ, rho.character a = (c : ℂ))
    (geo : MatchedPairGeometry (normal psi) (G2OriginalScalarComplementR28.outer psi))
    (hc : Subgroup.centralizer (normal psi : Set (Ambient psi)) = ⊥)
    (hBA : BrauerRealisationInput (Ambient psi))
    (hBH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer psi))
    (C : Subgroup (MulAut T))
    (hImage : (conjugationImage (normal psi)).map
      (MulAut.congr (normalEquiv psi).symm).toMonoidHom = C) :
    Nonempty (CyclotomicMatchedPairRealization T chi.realization C) := by
  obtain ⟨U, hu, hrat⟩ := exists_rational_extension (normal psi)
    (normalCharacter psi chi) (normalCharacter_invariant psi chi hinv) rho W
    fullAlgebra hsimple dimension_dictionary
    (fun n => by simpa only [normalCharacter_apply] using hchi ((normalEquiv psi).symm n)) hrho
  refine ⟨G2OriginalScalarMatchedPairR28.realization psi chi U ?_ hrat
    geo hc hBA hBH C hImage⟩
  intro g
  simpa only [normalEquiv_val, normalCharacter_apply, MulEquiv.symm_apply_apply] using hu (normalEquiv psi g)

end Feit.FullEndSelectedRationalExtensionR31
