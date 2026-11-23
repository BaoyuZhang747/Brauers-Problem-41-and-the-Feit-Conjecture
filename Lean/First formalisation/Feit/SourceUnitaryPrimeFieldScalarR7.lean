import Feit.SourceUnitaryPublishedActionRepresentativesR7
import Feit.UnitaryPrimeWordEmbeddingR7
import Feit.SourceConjugateSpecialCorrectionR7
import Feit.MatrixGraphFrobeniusRootsR6

/-! The original published GU character and its fixed SU constituent give
scalar stabilization for the literal prime coefficient root on the SAME
source point. An explicit source-centralizing diagonal corrects determinant.
No scalar law, weight premise or rationality of the SL(L) correction is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryPrimeFieldScalarR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NormalizedUnitarySourceCharacterInterfaceR6 ScalarLabelWeightedSupportR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open StandardUnitaryMatrixActionsR7 FiniteFieldFixedMatricesR3
open MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open SourceConjugateCentralizerLangR7.Unitary
local instance specialFinite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) K]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n)) (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) (commonLevel n)) := Fintype.ofFinite _
local notation "H" => SourceUnitaryLangDescentR6.solution F L (commonLevel n) n alpha hn hLang
local notation "HE" => SourceUnitaryLangDescentR6.solution_equation F L (commonLevel n) n alpha hn hLang
local notation "S" => ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) (commonLevel n) n alpha
local notation "SP" => SourceUnitaryLangDescentR6.sourcePoint F L (commonLevel n) n alpha hn hLang K hquad e

include hE2 hrho hchi hsep hGU in
theorem prime_word (k : ℕ) (g : standardGU F K hquad n)
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*
      StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n
          (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k)) chi=chi) :
    ∃ z : fixedTorus (inverseFrobenius F L) 1,
    ∃ y : SpecialLinearGroup (Fin n) L,
      (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k)
        (coordinate F L (commonLevel n) n alpha H S)=
          GeneralLinearGroup.scalar _ z.val⁻¹*coordinate F L (commonLevel n) n alpha H S := by
  obtain ⟨sigma,hs,z,hz⟩ := SourceUnitaryConstituentWeightsR6.coefficients_weight
    h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi
    g (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k) hfix
  have hp := SourceUnitaryLangActionsR6.field_sourcePoint
    F L (commonLevel n) n alpha K hquad e H HE sigma z hz
  change SourceUnitaryRationalGraphSubgroupR6.fieldAction F L (commonLevel n) n alpha hn hLang K hquad e sigma z hz SP=
    SourceUnitaryLangActionsR6.scalarPoint F L (commonLevel n) n alpha K hquad e H HE z⁻¹*SP at hp
  rw [SourceUnitaryPreferredActionsR7.field_recognition
    F L (commonLevel n) n alpha hn hLang K hquad e sigma z hz
      (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k) hs] at hp
  have he := UnitaryPrimeWordEmbeddingR7.scalar_stabilization F K hquad p L e n k false SP
    (SourceUnitaryPreferredActionsR7.fieldInner F L (commonLevel n) n alpha hn hLang K hquad e sigma z hz)
    (SourceUnitaryLangActionsR6.scalarPoint F L (commonLevel n) n alpha K hquad e H HE z⁻¹) z.val⁻¹
    (SourceUnitaryLangActionsR6.scalarPoint_embedding F L (commonLevel n) n alpha K hquad e H HE z⁻¹) hp
  have hcoord : unitEmbedding e.toRingHom (SP).val=coordinate F L (commonLevel n) n alpha H S :=
    SourceUnitaryLangDescentR6.sourcePoint_embedding F L (commonLevel n) n alpha hn hLang K hquad e
  rw [hcoord] at he
  obtain ⟨i₀,y,hy,hpoint⟩ := SourceConjugateSpecialCorrectionR7.Unitary.special_correction
    F L (commonLevel n) n alpha hn H (matrixAction L (I:=Fin n) (iterateFrobeniusEquiv L p k) false)
    (unitEmbedding e.toRingHom
      (SourceUnitaryPreferredActionsR7.fieldInner F L (commonLevel n) n alpha hn hLang K hquad e sigma z hz).val)
    z.val⁻¹ he
  exact ⟨z,y,hpoint⟩
end Feit.SourceUnitaryPrimeFieldScalarR7
