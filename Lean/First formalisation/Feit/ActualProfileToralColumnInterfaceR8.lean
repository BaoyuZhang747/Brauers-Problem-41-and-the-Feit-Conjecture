import Feit.GeometricSourceIntrinsicCharactersR8
import Feit.GeometricSourceStandardRationalR8
import Feit.GeometricSourceProfileFourierValuesR8

/-! PROPOSED, UNAPPROVED old actual-profile toral column formulas.
Definition only; no inhabitant or consumer.

The GL full-class formula is the DM character formula with the classical
Green-polynomial/Macdonald normalized Hall--Littlewood identification.
The GU formula is independently Thiem--Vinroot Theorem4.2. Both retain
the external (-1)^(rank-number of cycles), in addition to the local
Fourier signs already present in the raw expression. Restriction to the
literal determinant-one torus/group uses DM11.3.10 and adds no sign.

The torus, its original character and the ambient finite-group map are
independently constructed. The original character has no PublishedSource
or toral-duality-evaluation parameter. Equality with the dual character
of the constructed parameter is a separate derived theorem. No Green
irreducible, selected chi/beta, rational-series membership or desired
manuscript conclusion is an assumption or output of this interface.
-/
noncomputable section
namespace Feit.ActualProfileToralColumnInterfaceR8
open Matrix ClassicalBlockRationalDLInterfaceR7
open FiniteTorusDualLabelsR3 GeometricSourceTorusTermsR6
open FiniteTorusCharacterFourierR3 CenteredStandardSpecialUnitaryR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

/-- Universal full-class linear toral formula on the actual original SL. -/
def LinearColumnInput : Prop :=
  ∀ (_hclosed : IsAlgClosed L) (_hprime : p.Prime) (_hchar : CharP L p)
    (n : ℕ) (hn : 0 < n) (mu : LinearLabels F L n)
    (g : SpecialLinearGroup (Fin n) F),
    (U.toralColumn (GeometricSourceLinearTorusPairR7.datum F L n hn) false
      (GeometricSourceLinearTorusPairR7.torusPair F L n hn mu)
      (GeometricSourceIntrinsicCharactersR8.Linear.originalCharacter F L n hn mu)
      (GeometricSourceStandardRationalR8.linearEquiv F L n hn g) : ℂ) =
      (-1 : ℂ) ^ (n - Nat.card
        (Cycle (scalarFrobenius F L) (commonLevel n) n mu)) *
        GeometricSourceProfileFourierValuesR8.linearValueN h hb F L hJordan n mu
          (SpecialLinearGroup.toGL g)

variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)

/-- Universal full-class unitary toral formula on the actual original SU. -/
def UnitaryColumnInput : Prop :=
  ∀ (_hclosed : IsAlgClosed L) (_hprime : p.Prime) (_hchar : CharP L p)
    (n : ℕ) (hn : 0 < n) (mu : UnitaryLabels F L n)
    (g : standardSU F K hquad n),
    (U.toralColumn (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false
      (GeometricSourceUnitaryTorusPairR8.torusPair F L K hquad e hGrove n hn mu)
      (GeometricSourceIntrinsicCharactersR8.Unitary.originalCharacter
        F L K hquad e hGrove n hn mu)
      (GeometricSourceStandardRationalR8.unitaryEquiv F L n hn K hquad e g) : ℂ) =
      (-1 : ℂ) ^ (n - Nat.card
        (Cycle (inverseFrobenius F L) (commonLevel n) n mu)) *
        GeometricSourceProfileFourierValuesR8.unitaryValue h hb F K L hquad e
          hJordan n mu (toGU F K hquad n g)

end Feit.ActualProfileToralColumnInterfaceR8
