import Feit.E7A1D6ConstructedNonlinearSourceR55
import Feit.E7A1D6OriginalRationalModelR57
import Feit.E7A1D6OriginalDualLineR57

/-! Same-character applications of central duality and unipotent pullback.
The uniform central-twist input is the consequence of GM2.5.20/21 and
Definition2.6.1 on an ACTUAL reductive group with its central dual elements.
The pullback input is GM2.3.15 for the ACTUAL central algebraic quotient.
The torus dictionary uses the SAME restricted duality character. These
inputs have no asserted inhabitant for arbitrary abstract groups. Only the
literal traces of the already constructed representations are joined here. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalCentralSeriesR57
open Representation
open E7A1D6PrincipalFixedUpperR54 (complexLine)

/-- Uniform published transport from the unipotent series at1 by the
canonical character of an actual central dual element. -/
def CentralTwistInput {L Z : Type*} [Group L] [Group Z]
    (duality : Z →* (L →* ℂˣ)) (series : Z → Set (L → ℂ)) : Prop :=
  ∀ (z : Z) (u : L → ℂ), u ∈ series 1 →
    (fun l => (duality z l : ℂ) * u l) ∈ series z

/-- The same rational-model pullback and scalar twist lie in the series
of the SAME central dual parameter; no represented-character membership
is supplied as a premise. -/
theorem original_nonlinear_member
    {L A Z V : Type*} [Group L] [Group A] [Group Z]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (R : Representation ℚ A V) (pi : L →* A)
    (duality : Z →* (L →* ℂˣ)) (series : Z → Set (L → ℂ))
    (twist : CentralTwistInput duality series)
    (unipotent : Set (A → ℂ))
    (pullback : ∀ u ∈ unipotent, (fun l => u (pi l)) ∈ series 1)
    (psi : A → ℂ) (hpsi : psi ∈ unipotent)
    (htrace : (fun g => algebraMap ℚ ℂ (R.character g)) = psi) (z : Z) :
    (E7A1D6ConstructedNonlinearSourceR55.original_representation
      (E7A1D6OriginalRationalModelR57.coordinates R) pi (duality z)).character ∈
        series z := by
  have hsource := E7A1D6OriginalRationalModelR57.original_source_affords R psi htrace
  have hchar :
      (E7A1D6ConstructedNonlinearSourceR55.original_representation
        (E7A1D6OriginalRationalModelR57.coordinates R) pi (duality z)).character =
          fun l => (duality z l : ℂ) * psi (pi l) := by
    funext l
    rw [E7A1D6ConstructedNonlinearSourceR55.original_trace, hsource]
  rw [hchar]
  exact twist z _ (pullback psi hpsi)

/-- The rational lift used by the principal branch has exactly the
character specified by the original torus duality dictionary. -/
theorem original_principal_member
    {T L Z : Type*} [Group T] [Group L] [Group Z]
    (i : T →* L) (duality : Z →* (L →* ℂˣ))
    (series : Z → Set (T → ℂ))
    (torusDictionary : ∀ z, series z = {fun t => (duality z (i t) : ℂ)})
    (z : Z) (hsquare : ∀ l, duality z l ^ 2 = 1) :
    (linearCharacterRepresentation (complexLine
      ((E7A1D6OriginalDualLineR57.rationalSource (duality z) hsquare).comp i))).character ∈
        series z := by
  rw [torusDictionary z]
  change _ = (fun t => (duality z (i t) : ℂ))
  have hcomplex : complexLine
      ((E7A1D6OriginalDualLineR57.rationalSource (duality z) hsquare).comp i) =
        (duality z).comp i := by
    change (complexLine (E7A1D6OriginalDualLineR57.rationalSource
      (duality z) hsquare)).comp i = (duality z).comp i
    rw [E7A1D6OriginalDualLineR57.rationalSource_complex]
  funext t
  calc
    _ = (complexLine
        ((E7A1D6OriginalDualLineR57.rationalSource (duality z) hsquare).comp i) t : ℂ) :=
      OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ t
    _ = (((duality z).comp i) t : ℂ) := congrArg (fun eta : T →* ℂˣ => (eta t : ℂ)) hcomplex
    _ = (duality z (i t) : ℂ) := rfl

end Feit.E7A1D6OriginalCentralSeriesR57
