import Feit.GreenCharacterFormulaInputR3
import Feit.PartitionLinearInducedFamilyR3
import Feit.PartitionUnitaryInducedFamilyR3
import Feit.PartitionStatisticPaddingR3

/-! Universal published all-partition multiplicity input. No axiom or inhabitant is declared. Exact source applicability is recorded in resume3-all-partition-kawanaka-applicability-input-review.json; independent acceptance of the frozen final type is separate from this declaration.

The exact all-partition multiplicity comparison is a composite consequence
of Kawanaka (1985), Theorem3.2.11(ii)/Eq3.2.14, printed194/PDF20; Macdonald
(1995), III.6 and III.7 (7.6),(7.6 prime),(7.8)-(7.11), printed239,247-248;
and the actual Green/Thiem--Vinroot character formula and unitary centralizer
sign. The same-data identification with the literal finite induced family is
part of the separately reviewed universal structural specialization.

This candidate has NO arbitrary Gamma, character labelling, Kostka matrix,
dense-orbit premise, multiplicity-one premise, rationality premise, or
nontrivial-theta restriction. All positive ranks and all partitions are
included, notably repeated rows and the all-ones partition. The source
staircase is not mentioned. htri is absent: triangularity is only needed to
deduce a later diagonal special case from this general comparison. -/

noncomputable section
namespace Feit.AllPartitionKostkaMultiplicityInputR3
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open HallLittlewoodIntegralBasisInputR3 HallLittlewoodSchurTriangularityR3
open GreenCharacterFormulaInputR3 FiniteGreenMatrixValuesR3
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

/-- Universal GL multiplicity of the actual same-data induced family.
The right side is literal integral evaluation of Schur-to-HL basis.repr. -/
def LinearMultiplicityInput : Prop :=
  ∀ (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (n : ℕ), 0 < n → ∀ lam mu : PartitionOf n,
      ∀ χ : Irr ((Matrix (Fin n) (Fin n) F)ˣ),
        (∀ g, χ g = (linearValueN h hb F L hJordan n lam g : ℂ)) →
        PartitionLinearInducedFamilyR3.family F n mu p χ =
          evaluatedCoefficient h hb (Nat.card F : ℤ)
            ((partitionEquiv n).symm (partitionTranspose lam))
            ((partitionEquiv n).symm mu)

/-- Universal GU multiplicity, including the exact Ennola sign.
`signedTransposeCoefficient` is already a proved literal integral-polynomial
expression on arbitrary partitions; its name does not restrict this input to
staircases. -/
def UnitaryMultiplicityInput : Prop :=
  ∀ (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (n : ℕ), 0 < n → ∀ lam mu : PartitionOf n,
      ∀ χ : Irr (standardGU F K hquad n),
        (∀ g, χ g = (unitaryValue h hb F K L hquad e hJordan n lam g : ℂ)) →
        PartitionUnitaryInducedFamilyR3.family F K hquad n mu p χ =
          StaircaseSchurCoefficientR3.signedTransposeCoefficient h hb
            (Nat.card F : ℤ) lam mu

end Feit.AllPartitionKostkaMultiplicityInputR3
