import Feit.OrdinaryUnitaryDatumInertiaR6
import Feit.OrdinaryUnitaryDatumCoordinatesR6
import Feit.OrdinaryInertiaKernelCorrectionR6
import Feit.OrdinaryConstituentCountTransportR6
import Feit.OrdinarySourceGradedImagesR6
import Feit.CenteredUnitaryDeterminantSurjectiveR6
import Feit.OrdinaryUniformSelectorCoordinatesR6
import Feit.FiniteSourceUniformCountR6
import Feit.SourceUnequalRestrictionCountR6

/-! Actual determinant-kernel correction for the selected constituent in
both source GU families. The same canonical rho is pulled back through the
fixed signed-Hermitian coordinate equivalence. Its actual constituent count
is proved from the existing same-psi source count, not supplied. The actual
graded-data stabilizer preserves the original eta; total multiplicity one
then puts it inside the selected character inertia. Equal computed indices
construct g=n*s for EVERY actual inertia element. Only the original source
total eta multiplicity one remains OPEN; the selected constituent is named
by literal LiesAbove relations. No count, image equality or correction is
assumed. Source: unequal_staircases.tex167--201,203--219; uniform127--139. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.OrdinarySourceUnitaryInertiaR6
open CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3
open CenteredUnitaryUnipotentGenerationR3 CenteredUnitaryAmbientDeterminantR3
open CenteredUnitaryDatumCorrectionR3 OrdinaryUnitaryDatumPairR6
open CenteredStandardSpecialUnitaryR3 CenteredStandardUnitaryGroupR3
open CenteredUnipotentCharacterValuesR2 FullGreenCharacterFormulaInputR4
open FullGreenFormulaClassificationInputR5 OrdinaryUniformRootCosetR6
open FiniteUnitaryEigenKernelProfilesR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : UnitaryCharacterFormulaInput h hbasis hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

local instance {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) :
    Finite (unitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) :
    Finite (specialUnitarySubgroup F K hquad lengths) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance (n : ℕ) : Finite (standardGU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

section Uniform
open OrdinaryUniformTorusLabelR6 OrdinaryUniformActualLabelsR6
variable (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (inverseFrobenius F L) k lam)

def uniformRho : Irr (unitarySubgroup F K hquad (uniformLengths k a)) :=
  VirtualFiberProduct.pullbackIrr
    (SourceSingleStringFullGreenR6.unitaryAmbientEquiv F K hquad (uniformLengths k a)
      (rank k a) (OrdinaryUniformSelectorCoordinatesR6.sum_lengths_rank k a))
    (SourcePacketCriterionR6.unitaryRho h hbasis hJordan hGU F K L hquad e
      (rank k a) (rank_pos ha) p ψ (unitaryScalarLabel F L p ψ k hkp lam a ha hstable))

variable (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)

include hsep in
theorem uniform_constituents_card :
    Nat.card {theta : Irr (specialUnitarySubgroup F K hquad (uniformLengths k a)) //
      Irr.LiesAbove (specialUnitaryInclusion F K hquad (uniformLengths k a)) theta
        (uniformRho h hbasis hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable)} =
      Nat.gcd k (Nat.card F + 1) := by
  rw [uniformRho, OrdinaryConstituentCountTransportR6.constituents_card_of_square
    (OrdinaryUnitaryDatumCoordinatesR6.specialEquiv F K hquad (uniformLengths k a)
      (rank k a) (OrdinaryUniformSelectorCoordinatesR6.sum_lengths_rank k a))
    _ _ _ (OrdinaryUnitaryDatumCoordinatesR6.ambient_square F K hquad (uniformLengths k a)
      (rank k a) (OrdinaryUniformSelectorCoordinatesR6.sum_lengths_rank k a))]
  exact FiniteSourceUniformCountR6.unitary_constituents_card
    h hbasis hJordan hGU hsep F K L hquad e p ψ k hkp lam a ha hstable

variable (theta : Irr (specialUnitarySubgroup F K hquad (uniformLengths k a)))

include hsep in
theorem uniform_inertia_correction
    (htotal : characterInnerProduct
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p :
        SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a) → ℂ)
      ((uniformRho h hbasis hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable) ∘
        specialUnitaryInclusion F K hquad (uniformLengths k a) ∘
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a)).subtype) = 1)
    (htheta : Irr.LiesAbove (specialUnitaryInclusion F K hquad (uniformLengths k a)) theta
      (uniformRho h hbasis hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable))
    (heta : Irr.LiesAbove (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a)).subtype
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p) theta)
    (g : unitarySubgroup F K hquad (uniformLengths k a))
    (hg : g ∈ DeterminantRestrictionCountsR4.inertia (ambientDet F K hquad (uniformLengths k a))
      (specialUnitaryInclusion F K hquad (uniformLengths k a))
      (inclusion_injective F K hquad (uniformLengths k a))
      (determinant_ker F K hquad (uniformLengths k a)) theta) :
    ∃ (n : (ambientDet F K hquad (uniformLengths k a)).ker)
      (s : MulAction.stabilizer (unitarySubgroup F K hquad (uniformLengths k a))
        (sourceDatum K (uniformLengths k a))), g = n.val * s.val := by
  have hsize : 0 < ∑ i, uniformLengths k a i := by
    rw [OrdinaryUniformSelectorCoordinatesR6.sum_lengths_rank]
    exact rank_pos ha
  apply OrdinaryInertiaKernelCorrectionR6.exists_kernel_mul_of_constituent_count
    (ambientDet F K hquad (uniformLengths k a))
    (specialUnitaryInclusion F K hquad (uniformLengths k a))
    (inclusion_injective F K hquad (uniformLengths k a))
    (determinant_ker F K hquad (uniformLengths k a))
    (CenteredUnitaryDeterminantSurjectiveR6.ambientDet_surjective F K hquad _ hsize)
    _ theta htheta _
    (OrdinaryUnitaryDatumInertiaR6.datum_stabilizer_le_inertia F K hquad _ p
      (CenteredCentralizerIndexR3.staircase_injective k a (NeZero.pos k))
      (CenteredCentralizerIndexR3.staircase_positive k a (NeZero.pos k))
      _ theta htotal htheta heta) _ g hg
  exact (uniform_constituents_card h hbasis hJordan hGU F K L hquad e p ψ
    k hkp lam a ha hstable hsep).trans
      (OrdinarySourceGradedImagesR6.unitary_uniform_index F K hquad k a (NeZero.pos k) ha).symm
end Uniform

section Unequal
open FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6
variable (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (inverseFrobenius F L) k lam)

def unequalRho : Irr (unitarySubgroup F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)) :=
  VirtualFiberProduct.pullbackIrr
    (SourceSingleStringFullGreenR6.unitaryAmbientEquiv F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)
      (rank k a b) (OrdinaryUnequalLengthsR6.sum_lengths_rank k a b hab.le))
    (SourcePacketCriterionR6.unitaryRho h hbasis hJordan hGU F K L hquad e
      (rank k a b) (rank_pos ha hb) p ψ (unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable))

variable (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)

include hsep in
theorem unequal_constituents_card :
    Nat.card {theta : Irr (specialUnitarySubgroup F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)) //
      Irr.LiesAbove (specialUnitaryInclusion F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)) theta
        (unequalRho h hbasis hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hb hab hstable)} =
      Nat.gcd k (Nat.card F + 1) := by
  rw [unequalRho, OrdinaryConstituentCountTransportR6.constituents_card_of_square
    (OrdinaryUnitaryDatumCoordinatesR6.specialEquiv F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)
      (rank k a b) (OrdinaryUnequalLengthsR6.sum_lengths_rank k a b hab.le))
    _ _ _ (OrdinaryUnitaryDatumCoordinatesR6.ambient_square F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)
      (rank k a b) (OrdinaryUnequalLengthsR6.sum_lengths_rank k a b hab.le))]
  exact (SourceUnequalRestrictionCountR6.unitary_restriction_card_and_multiplicity
    h hbasis hJordan hGU hsep F K L hquad e p ψ k h2kp lam a b ha hb (Ne.symm hab.ne) hstable).1

variable (theta : Irr (specialUnitarySubgroup F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)))

include hsep in
theorem unequal_inertia_correction
    (htotal : characterInnerProduct
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) p :
        SourceUnitaryStaircaseIsotypicR3.upper F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) → ℂ)
      ((unequalRho h hbasis hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hb hab hstable) ∘
        specialUnitaryInclusion F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) ∘
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)).subtype) = 1)
    (htheta : Irr.LiesAbove (specialUnitaryInclusion F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)) theta
      (unequalRho h hbasis hJordan hGU F K L hquad e p ψ k h2kp lam a b ha hb hab hstable))
    (heta : Irr.LiesAbove
      (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)).subtype
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) p) theta)
    (g : unitarySubgroup F K hquad (OrdinaryUnequalLengthsR6.lengths k a b))
    (hg : g ∈ DeterminantRestrictionCountsR4.inertia
      (ambientDet F K hquad (OrdinaryUnequalLengthsR6.lengths k a b))
      (specialUnitaryInclusion F K hquad (OrdinaryUnequalLengthsR6.lengths k a b))
      (inclusion_injective F K hquad (OrdinaryUnequalLengthsR6.lengths k a b))
      (determinant_ker F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)) theta) :
    ∃ (n : (ambientDet F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)).ker)
      (s : MulAction.stabilizer (unitarySubgroup F K hquad (OrdinaryUnequalLengthsR6.lengths k a b))
        (sourceDatum K (OrdinaryUnequalLengthsR6.lengths k a b))), g = n.val * s.val := by
  have hsize : 0 < ∑ i, OrdinaryUnequalLengthsR6.lengths k a b i := by
    rw [OrdinaryUnequalLengthsR6.sum_lengths_rank k a b hab.le]
    exact rank_pos ha hb
  apply OrdinaryInertiaKernelCorrectionR6.exists_kernel_mul_of_constituent_count
    (ambientDet F K hquad (OrdinaryUnequalLengthsR6.lengths k a b))
    (specialUnitaryInclusion F K hquad (OrdinaryUnequalLengthsR6.lengths k a b))
    (inclusion_injective F K hquad (OrdinaryUnequalLengthsR6.lengths k a b))
    (determinant_ker F K hquad (OrdinaryUnequalLengthsR6.lengths k a b))
    (CenteredUnitaryDeterminantSurjectiveR6.ambientDet_surjective F K hquad _ hsize)
    _ theta htheta _
    (OrdinaryUnitaryDatumInertiaR6.datum_stabilizer_le_inertia F K hquad _ p
      (OrdinaryUnequalLengthsR6.lengths_injective k a b (NeZero.pos k))
      (OrdinaryUnequalLengthsR6.lengths_pos k a b (NeZero.pos k))
      _ theta htotal htheta heta) _ g hg
  exact (unequal_constituents_card h hbasis hJordan hGU F K L hquad e p ψ
    k h2kp lam a b ha hb hab hstable hsep).trans
      (OrdinarySourceGradedImagesR6.unitary_unequal_index F K hquad k a b (NeZero.pos k) hab).symm
end Unequal
end Feit.OrdinarySourceUnitaryInertiaR6
