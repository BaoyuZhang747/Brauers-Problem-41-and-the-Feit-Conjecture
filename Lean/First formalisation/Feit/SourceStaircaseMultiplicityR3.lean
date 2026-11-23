import Feit.AllPartitionKostkaMultiplicityInputR3
import Feit.StaircaseInductionRestrictionR3

/-! Derive the actual staircase restriction multiplicity from
the universal all-partition published comparison and the proved diagonal.
No multiplicity-one or rationality premise is supplied. -/

noncomputable section
namespace Feit.SourceStaircaseMultiplicityR3
open HallLittlewoodIntegralBasisInputR3 HallLittlewoodSchurTriangularityR3
open AllPartitionKostkaMultiplicityInputR3 GreenCharacterFormulaInputR3
open FiniteGreenMatrixValuesR3 PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open NilpotentJordanBasisInputR3 CenteredStandardUnitaryGroupR3
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open StaircaseInductionRestrictionR3

local instance (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (n : ℕ) :
    Finite (CenteredStandardSpecialUnitaryR3.standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0}) (ht : SchurTriangularityInput h)

include ht

theorem linear_self_transpose_coefficient_one
    (hm : LinearMultiplicityInput h hb hJordan)
    (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (n : ℕ) (hn : 0 < n) (mu : PartitionOf n) (hmu : mu.val.transpose = mu.val)
    (rho : Irr ((Matrix (Fin n) (Fin n) F)ˣ))
    (hrho : ∀ g, rho g = (linearValueN h hb F L hJordan n mu g : ℂ)) :
    PartitionLinearInducedFamilyR3.family F n mu p rho = 1 := by
  rw [hm F L p n hn mu mu rho hrho,
    show partitionTranspose mu = mu from Subtype.ext hmu]
  exact evaluatedCoefficient_self h hb ht _ _

theorem unitary_self_transpose_coefficient_one
    (hm : UnitaryMultiplicityInput h hb hJordan)
    (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (n : ℕ) (hn : 0 < n) (mu : PartitionOf n) (hmu : mu.val.transpose = mu.val)
    (rho : Irr (standardGU F K hquad n))
    (hrho : ∀ g, rho g = (unitaryValue h hb F K L hquad e hJordan n mu g : ℂ)) :
    PartitionUnitaryInducedFamilyR3.family F K hquad n mu p rho = 1 := by
  rw [hm F K L hquad e p n hn mu mu rho hrho]
  exact StaircaseSchurCoefficientR3.self_transpose_signed_diagonal h hb ht _ mu hmu

theorem linear_original_multiplicity
    (hm : LinearMultiplicityInput h hb hJordan)
    (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (a : ℕ) (ha : 0 < dimension a)
    (rho : Irr ((Matrix (Fin (dimension a)) (Fin (dimension a)) F)ˣ))
    (hrho : ∀ g, rho g = (linearValueN h hb F L hJordan _ (partition a) g : ℂ))
    (chi : Irr (Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) F))
    (hchi : ∀ g, chi g = rho (StandardLinearRestrictionPairingR3.specialInclusion F
      (uniformLengths 1 a) (dimension a) rfl g)) :
    characterInnerProduct (CenteredLinearEmbeddedPairR3.embeddedEta F (uniformLengths 1 a) p)
      ((chi : Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) F → ℂ) ∘
        (CenteredLinearEmbeddedPairR3.embeddedUpper F (uniformLengths 1 a)).subtype) = 1 := by
  rw [← linear_coefficient a F p rho chi hchi]
  rw [linear_self_transpose_coefficient_one h hb hJordan ht hm F L p _ ha
    (partition a) (StaircaseYoungDiagramsR2.staircase_transpose a) rho hrho]
  simp

theorem unitary_original_multiplicity
    (hm : UnitaryMultiplicityInput h hb hJordan)
    (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
    (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (a : ℕ) (ha : 0 < dimension a)
    (rho : Irr (standardGU F K hquad (dimension a)))
    (hrho : ∀ g, rho g = (unitaryValue h hb F K L hquad e hJordan _ (partition a) g : ℂ))
    (chi : Irr (CenteredStandardSpecialUnitaryR3.standardSU F K hquad (dimension a)))
    (hchi : ∀ g, chi g = rho (CenteredStandardSpecialUnitaryR3.toGU F K hquad _ g)) :
    characterInnerProduct
      (CenteredStandardSpecialUnitaryR3.upperEta F K hquad (uniformLengths 1 a) p)
      ((chi : CenteredStandardSpecialUnitaryR3.standardSU F K hquad (dimension a) → ℂ) ∘
        (CenteredStandardSpecialUnitaryR3.upperImage F K hquad (uniformLengths 1 a)).subtype) = 1 := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  rw [← unitary_coefficient F K hquad a p rho chi hchi]
  rw [unitary_self_transpose_coefficient_one h hb hJordan ht hm F K L hquad e p _ ha
    (partition a) (StaircaseYoungDiagramsR2.staircase_transpose a) rho hrho]
  simp

end Feit.SourceStaircaseMultiplicityR3
