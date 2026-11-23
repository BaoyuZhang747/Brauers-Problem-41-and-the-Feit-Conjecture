import Feit.SourceSingletonConstituentsR6
import Feit.SourceUnipotentStaircaseConclusionsR6
import Feit.OrdinaryUniformSelectorCoordinatesR6

/-! The original singleton source constituent is exactly the old staircase
character in the actual centered/standard selector coordinates. The rank,
partition and group coordinate comparisons are proved, retaining the same
source psi and scalar. No geometric parameter identification is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceSingletonStaircaseCoordinatesR6
open StaircaseInductionRestrictionR3 CenteredUnipotentCharacterValuesR2
open OrdinaryUniformTorusLabelR6 SourceSingletonIdentityLabelR6
open GreenFormulaRestrictionsR3 PartitionJordanStringsR3
open ActualSourceScalarLabelsR5 OrdinaryUniformRootCosetR6
open CenteredStandardSpecialUnitaryR3 CenteredStandardUnitaryGroupR3

theorem rank_one (a : ℕ) : rank 1 a=dimension a := by
  rw [rank,one_mul,staircase_card]

def linearEquiv (K : Type) [Field K] [Finite K] (a : ℕ) :
    SourceLinearStaircaseIsotypicR3.Ambient K (uniformLengths 1 a) ≃*
      Matrix.SpecialLinearGroup (Fin (rank 1 a)) K :=
  OrdinaryUniformSelectorCoordinatesR6.linearEquiv K 1 a

def unitaryRankEquiv (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) {d n : ℕ} (he : d=n) :
    standardSU F K hquad d ≃* standardSU F K hquad n := by
  subst n
  exact MulEquiv.refl _

def unitaryEquiv (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (a : ℕ) :
    StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a) ≃*
      standardSU F K hquad (rank 1 a) :=
  unitaryRankEquiv F K hquad (rank_one a).symm

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

section Linear
variable (hUnip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hres : GreenUnipotentRestrictionInputR3.LinearUnipotentRestrictionInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (a : ℕ) (ha : 2≤a)

private theorem linear_rank_value (n : ℕ) (he : dimension a=n)
    (mu : PartitionOf n) (hmu : mu.val=StaircaseYoungDiagramsR2.staircase a)
    (g : SourceLinearStaircaseIsotypicR3.Ambient F (uniformLengths 1 a)) :
    SourceLinearStaircaseCharacterR3.character h hb hJordan hUnip hres F L a ha g=
      linearRestriction h hb hJordan hUnip hres F L n
        (by have := StaircaseDimensionR3.dimension_pos (by omega : 0<a);omega) mu
        (StandardLinearCharacterCoordinatesR3.specialEquiv F (uniformLengths 1 a) n he g) := by
  subst n
  have hp : mu=partition a := Subtype.ext hmu
  subst mu
  exact StandardLinearCharacterCoordinatesR3.pullbackCharacter_apply F (uniformLengths 1 a)
    (dimension a) rfl _ g

theorem linear_unipotent_value (g : SourceLinearStaircaseIsotypicR3.Ambient F (uniformLengths 1 a)) :
    SourceLinearStaircaseCharacterR3.character h hb hJordan hUnip hres F L a ha g=
      linearRestriction h hb hJordan hUnip hres F L (rank 1 a) (rank_pos (by omega))
        (staircasePartition a) (linearEquiv F a g) :=
  linear_rank_value h hb hJordan hUnip hres F L a ha (rank 1 a) (rank_one a).symm
    (staircasePartition a) rfl g

variable (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (lam : Lˣ)
  (hstable : Stable (FiniteMatrixPrimaryOrbitsR3.scalarFrobenius F L) 1 lam)
local notation "rho" => FullGreenFormulaCharactersR4.linearCharacter h hb hJordan hGL F L
  (rank 1 a) (rank_pos (by omega))
  (OrdinaryUniformActualLabelsR6.linearDualLabel F L p psi 1 (by simp) lam a (by omega) hstable)

theorem linear_constituent_value
    (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank 1 a)) F))
    (hchi : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi rho)
    (g : SourceLinearStaircaseIsotypicR3.Ambient F (uniformLengths 1 a)) :
    SourceLinearStaircaseCharacterR3.character h hb hJordan hUnip hres F L a ha g=
      chi (linearEquiv F a g) := by
  rw [SourceSingletonConstituentsR6.linear_constituent h hb hJordan hGL hUnip hres
    F L p psi lam a (by omega) hstable chi hchi]
  exact linear_unipotent_value h hb hJordan hUnip hres F L a ha g
end Linear

section Unitary
variable (hUnip : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hres : GreenUnipotentRestrictionInputR3.UnitaryUnipotentRestrictionInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [IsAlgClosed L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L) (a : ℕ) (ha : 2≤a)

local instance finiteSpecial (r : ℕ) : Finite (standardSU F K hquad r) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

private theorem unitary_rank_value (n : ℕ) (he : dimension a=n)
    (mu : PartitionOf n) (hmu : mu.val=StaircaseYoungDiagramsR2.staircase a)
    (g : StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a)) :
    SourceUnitaryUnipotentStaircaseR3.character h hb hJordan hUnip hres F K L hquad e a ha g=
      unitaryRestriction h hb hJordan hUnip hres F K L hquad e n
        (by have := StaircaseDimensionR3.dimension_pos (by omega : 0<a);omega) mu
        (unitaryRankEquiv F K hquad he g) := by
  subst n
  have hp : mu=partition a := Subtype.ext hmu
  subst mu
  rfl

theorem unitary_unipotent_value
    (g : StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a)) :
    SourceUnitaryUnipotentStaircaseR3.character h hb hJordan hUnip hres F K L hquad e a ha g=
      unitaryRestriction h hb hJordan hUnip hres F K L hquad e (rank 1 a) (rank_pos (by omega))
        (staircasePartition a) (unitaryEquiv F K hquad a g) :=
  unitary_rank_value h hb hJordan hUnip hres F K L hquad e a ha (rank 1 a) (rank_one a).symm
    (staircasePartition a) rfl g

variable (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (lam : Lˣ)
  (hstable : Stable (FiniteUnitaryEigenKernelProfilesR3.inverseFrobenius F L) 1 lam)
local notation "rho" => FullGreenFormulaCharactersR4.unitaryCharacter h hb hJordan hGU F K L hquad e
  (rank 1 a) (rank_pos (by omega))
  (OrdinaryUniformActualLabelsR6.unitaryDualLabel F L p psi 1 (by simp) lam a (by omega) hstable)

theorem unitary_constituent_value (chi : Irr (standardSU F K hquad (rank 1 a)))
    (hchi : Irr.LiesAbove (toGU F K hquad (rank 1 a)) chi rho)
    (g : StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths 1 a)) :
    SourceUnitaryUnipotentStaircaseR3.character h hb hJordan hUnip hres F K L hquad e a ha g=
      chi (unitaryEquiv F K hquad a g) := by
  rw [SourceSingletonConstituentsR6.unitary_constituent h hb hJordan hGU hUnip hres
    F K L hquad e p psi lam a (by omega) hstable chi hchi]
  exact unitary_unipotent_value h hb hJordan hUnip hres F K L hquad e a ha g
end Unitary
end Feit.SourceSingletonStaircaseCoordinatesR6
