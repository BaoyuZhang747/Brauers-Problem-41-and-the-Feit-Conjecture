import Feit.OrdinarySourceUnitaryInertiaR6
import Feit.OrdinaryUnitarySelectedSupplementR6

/-! The actual full automorphism stabilizer of a selected constituent has
the inner-SU times original-pair-and-character stabilizer supplement for
both source families. The same original canonical rho, lambda, psi and e
are retained. The literal constituent count and datum determinant-image
index are proved to agree; neither count nor correction nor InnerProduct
is supplied. Total eta multiplicity one remains OPEN. Full automorphism
generation uses only the previously approved universal KL input, under
its exact perfectness/simple whole-center quotient/rank hypotheses.
Source: unequal_staircases.tex203--219 and uniform_staircases.tex127--139. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.OrdinarySourceUnitarySupplementR6
open OrdinarySourceUnitaryInertiaR6
open SelectorStabilizerGeometryR2 SelectorAutomorphismGeometryR2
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

variable (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)

variable (theta : Irr (specialUnitarySubgroup F K hquad (uniformLengths k a)))

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (∑ s, (uniformLengths k a) s))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient
    F K hquad (∑ s, (uniformLengths k a) s))]
  (hn : 3 ≤ ∑ s, (uniformLengths k a) s)

include hsep hKL hn in
theorem uniform_character_innerProduct
    (htotal : characterInnerProduct
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p :
        SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a) → ℂ)
      ((uniformRho h hbasis hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable) ∘
        specialUnitaryInclusion F K hquad (uniformLengths k a) ∘
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a)).subtype) = 1)
    (htheta : Irr.LiesAbove (specialUnitaryInclusion F K hquad (uniformLengths k a)) theta
      (uniformRho h hbasis hJordan hGU F K L hquad e p ψ k hkp lam a ha hstable))
    (heta : Irr.LiesAbove (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a)).subtype
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p) theta) :
    InnerProduct (automorphisms theta) (lowerAutomorphisms theta
      (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a))
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p)) := by
  apply OrdinaryUnitarySelectedSupplementR6.character_innerProduct F K hquad (uniformLengths k a) p
    (CenteredCentralizerIndexR3.staircase_injective k a (NeZero.pos k)) (CenteredCentralizerIndexR3.staircase_positive k a (NeZero.pos k)) _ theta htotal htheta heta _ hKL hn
  exact (uniform_constituents_card h hbasis hJordan hGU F K L hquad e p ψ
    k hkp lam a ha hstable hsep).trans
      (OrdinarySourceGradedImagesR6.unitary_uniform_index F K hquad k a (NeZero.pos k) ha).symm
end Uniform

section Unequal
open FiniteSourceTwoColourTorusR6 SourcePacketTwoColourR6
variable (k : ℕ) [NeZero k] (h2kp : (2 * k).Coprime p) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : b < a)
  (hstable : Stable (inverseFrobenius F L) k lam)

variable (hsep : UnitaryFormulaInjectivityInput h hbasis hJordan)

variable (theta : Irr (specialUnitarySubgroup F K hquad (OrdinaryUnequalLengthsR6.lengths k a b)))

variable (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [Group.IsPerfect (standardSU F K hquad (∑ s, (OrdinaryUnequalLengthsR6.lengths k a b) s))]
  [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient
    F K hquad (∑ s, (OrdinaryUnequalLengthsR6.lengths k a b) s))]
  (hn : 3 ≤ ∑ s, (OrdinaryUnequalLengthsR6.lengths k a b) s)

include hsep hKL hn in
theorem unequal_character_innerProduct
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
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) p) theta) :
    InnerProduct (automorphisms theta) (lowerAutomorphisms theta
      (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (OrdinaryUnequalLengthsR6.lengths k a b))
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) p)) := by
  apply OrdinaryUnitarySelectedSupplementR6.character_innerProduct F K hquad (OrdinaryUnequalLengthsR6.lengths k a b) p
    (OrdinaryUnequalLengthsR6.lengths_injective k a b (NeZero.pos k)) (OrdinaryUnequalLengthsR6.lengths_pos k a b (NeZero.pos k)) _ theta htotal htheta heta _ hKL hn
  exact (unequal_constituents_card h hbasis hJordan hGU F K L hquad e p ψ
    k h2kp lam a b ha hb hab hstable hsep).trans
      (OrdinarySourceGradedImagesR6.unitary_unequal_index F K hquad k a b (NeZero.pos k) hab).symm
end Unequal

end Feit.OrdinarySourceUnitarySupplementR6
